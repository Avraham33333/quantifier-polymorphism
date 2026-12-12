import Paper.PrintTable
import Paper.Bridge

namespace ClassicalTM
open BitModel Fast
set_option autoImplicit false

/- Add one Boolean variable per possible certificate length. The variables
of the simulated machine have a distinct leading bit. -/
def tagged (u : Lit) : Lit := (true::u.1,u.2)
theorem Spec.tag {X : Type} [SizeOf X] [Physical.Wire X] {R : X → Coloring → Prop}
    (h : Spec R) : Spec (fun x v => R x (fun b => v (true::b))) := by
  obtain ⟨f,a,e⟩ := h
  have g : Fast tagged := ((const true).push input.fst).pair input.snd
  refine ⟨_,a.liftMap (input.liftMap g),fun x v => ?_⟩
  dsimp only
  rw [←e]
  simp [models,satC,tagged]

def chooseKey (n : Nat) := false::BitModel.Tape.unary n
theorem chooseKey_fast : Fast chooseKey := (const false).push BitModel.Tape.unary_fast
theorem chooseKey_eq (n i : Nat) : chooseKey n=chooseKey i ↔ n=i := by
  simp [chooseKey,BitModel.Tape.unary_inj]

theorem Spec.request {k : Bits → Nat} (h : Fast k) :
    Spec (fun x v => ∃ i, i≤k x ∧ v (chooseKey i)=true) := by
  have key : Fast (fun i => (chooseKey i,true)) := chooseKey_fast.pair (const _)
  refine ⟨_,((h.plus (const 1)).upto.liftMap key).one,fun x v => ?_⟩
  simp [satC]

theorem Spec.bounded {R : Bits → Nat → Coloring → Prop} {k : Bits → Nat} (h : Fast k)
    (s : Spec (fun z : Bits × Nat => R z.1 z.2)) :
    Uniform (fun x => ∃ i, i≤k x ∧ ∃ v, R x i v) := by
  have a : Spec (fun x v => ∀ i, i<k x+1 →
      v (chooseKey i)=true → R x i (fun b => v (true::b))) :=
    Spec.times (h.plus (const 1)) (Spec.given (chooseKey_fast.comp input.snd) s.tag)
  obtain ⟨f,g,e⟩ := (Spec.request h).andS a
  refine ⟨f,g,fun x => ?_⟩
  constructor
  · rintro ⟨i,j,v,r⟩
    let w : Coloring := fun l => match l with
      | [] => false
      | true::b => v b
      | false::b => decide (b=BitModel.Tape.unary i)
    refine ⟨w,(e _ _).mpr ⟨⟨i,j,by simp [w,chooseKey]⟩,?_⟩⟩
    intro n _ eq
    have k1 : n=i := (chooseKey_eq n i).mp (by simpa [chooseKey,w] using eq)
    subst n;exact r
  · rintro ⟨v,t⟩
    obtain ⟨⟨i,j,p⟩,l⟩ := (e _ _).mp t
    exact ⟨i,j,_,l i (by omega) p⟩

theorem clauses_of_exact {L : Lang} (h : Exact L) : Uniform L := by
  obtain ⟨M,p,q,b,d,_,e⟩ := h
  obtain ⟨f,r,w⟩ := M.printRules b d
  refine ⟨f,r,fun x => ?_⟩
  rw [e,←Machine.tableau_iff]
  exact exists_congr (fun v => (w x v).symm)

theorem clauses_of_NP {L : Lang} (h : NP L) : Uniform L := by
  obtain ⟨M,p,q,b,d,_,e⟩ := h
  have H : Fast (fun z : Bits × Nat => p z.1.length) :=
    (BitModel.Tape.bound_fast b).comp input.fst.len
  have s : Spec (fun z : Bits × Nat => M.rules z.1 (p z.1.length) z.2) := by
    unfold Machine.rules
    apply Spec.andS (M.startFast input.fst H input.snd)
    apply Spec.times (H.plus (const 1))
    exact M.rowFast (H.comp input.fst) input.snd
  have K : Fast (fun x : Bits => q x.length) := (BitModel.Tape.bound_fast d).comp input.len
  have m := Spec.bounded (R:=fun x n => M.rules x (p x.length) n) K s
  have l : L=(fun x => ∃ i, i≤q x.length ∧ ∃ v, M.rules x (p x.length) i v) := by
    funext x;apply propext;rw [e]
    constructor
    · rintro ⟨y,u,g⟩
      exact ⟨y.length,u,(M.tableau_iff _ _ _).mpr ⟨y,rfl,g⟩⟩
    · rintro ⟨i,u,g⟩
      obtain ⟨y,rfl,t⟩ := (M.tableau_iff _ _ _).mp g
      exact ⟨y,u,t⟩
  rw [l];exact m

theorem verifier_equivalence (L : Lang) : NP L ↔ Uniform L :=
  ⟨clauses_of_NP,fun a => member (to_certificates a)⟩
theorem lengths_equivalent (L : Lang) : NP L ↔ Exact L :=
  ⟨fun a => exact_member (to_certificates (clauses_of_NP a)),
    fun a => member (to_certificates (clauses_of_exact a))⟩
theorem certificate_equivalence (L : Lang) : NP L ↔ Certificates L :=
  ⟨fun a => to_certificates (clauses_of_NP a),member⟩

theorem splitting_complete : NP splitLang ∧ ∀ L, NP L → ClassicalTM.Karp L splitLang :=
  ⟨(verifier_equivalence _).mpr split_upper,
    fun L h => many (split_complete.2 L (clauses_of_NP h))⟩

theorem universal {R : Lang} (h : HardFor R) : hard R := by
  intro L p
  obtain ⟨f,k,g⟩ := h.2 (negate L) (clauses_of_NP p)
  exact ⟨f,Physical.compute k,fun x => by simpa [negate] using g x⟩

/-- Every step of both conversions is performed by polynomially bounded
finite-control multitape machines. -/
theorem representations (w : QP.Word) (n : w≠[]) :
    Computes (Graph.toGraph w) ∧ Computes (Graph.toTree w) ∧
    (∀ s, checked w s=true → (accepts w s ↔
      Verification.validity w (Graph.Vertex (Graph.readRows (Graph.toGraph w s))))) ∧
    (∀ z, accepts w (Graph.toTree w (Graph.serialize z)) ↔
      QP.Valid (Graph.rel z.1) w z.2) :=
  ⟨Physical.compute (Graph.conversions w).2,Physical.compute (Graph.conversions w).1,
    Graph.tree_to_structure _ n,Graph.forward _⟩

open QP.Role
/-- Theorem 11. All complexity predicates in this statement refer solely
to ordinary deterministic multitape machines, including the verifiers
quantified over in the hardness clause. -/
theorem theorem11 :
    (∀ w : QP.Word, w ≠ [] →
      (Verification.tests w → complete (accepts w)) ∧
      (¬Verification.tests w → P (accepts w))) ∧
    (∀ w, Verification.tests w → 4 ≤ w.length) ∧
    Verification.tests [E,U,E,C] ∧
    (∀ R : Lang, (∀ s, oneEnd s → (R s ↔ accepts [E,U,E,C] s)) → hard R) := by
  obtain ⟨h,l,e,k⟩ := binary_theorem
  exact ⟨fun w n => ⟨fun b => ⟨member ((h w n).1 b).1,universal ((h w n).1 b).2.2⟩,
    fun b => Physical.decide ((h w n).2 b)⟩,l,e,fun R a => universal (k R a)⟩

theorem tape_source {L : Lang} (h : BitModel.Tape.Recognizes L) : NP L :=
  (verifier_equivalence _).mpr (from_machine _ h)

theorem tape_reduction (w : QP.Word) (h : Verification.tests w)
    (m : BitModel.Tape.Machine) {p : Nat → Nat} (b : Bound p) :
    ClassicalTM.Karp (fun x => ¬∃ a, BitModel.Tape.Run m x (p x.length+1) a) (accepts w) :=
  many ((transfer_binary (split_reduce w ((Verification.matchTests _).mp h))).1
    _ ⟨m,p,b,fun _ => Iff.rfl⟩)

open QP QP.Gadget
/-- Each hard word has a genuine positive and negative binary instance. -/
theorem outcomes (w : Word) (h : Verification.tests w) :
    (∃ x, checked w x=true ∧ accepts w x) ∧
    (∃ x, checked w x=true ∧ ¬accepts w x) := by
  obtain ⟨k,p,f⟩ := hard_tree w ((Verification.matchTests _).mp h)
  obtain ⟨a,_,g⟩ := f BitModel.Bits [[[],[true]]] (by simp [Well])
  obtain ⟨b,_,l⟩ := f BitModel.Bits [[[]]] (by simp [Well])
  have ha := rename_ok _ _ a
  have hb := rename_ok _ _ b
  refine ⟨⟨_,(parse_ok _ _).mpr ⟨_,hb,rfl⟩,?_⟩,_,(parse_ok _ _).mpr ⟨_,ha,rfl⟩,?_⟩
  · rw [written hb,rename_bad]; apply (not_congr l).mpr
    simp [Splits]
  · rw [written ha,rename_bad,not_not]; apply g.mpr
    exact ⟨fun z => !z.isEmpty,by simp [Splits]⟩

theorem promised_both :
    (∃ x, oneEnd x ∧ accepts [E,U,E,C] x) ∧
    (∃ x, oneEnd x ∧ ¬accepts [E,U,E,C] x) := by
  let w := base .first
  have go (f : Family) (u : Well f) :
      ∃ x, oneEnd x ∧ (accepts w x ↔ ¬∃ p, Splits f p) := by
    have j := rename_ok w _ (Gadget.proper .first _ u)
    refine ⟨_,⟨(parse_ok _ _).mpr ⟨_,j,rfl⟩,?_⟩,?_⟩
    · rw [roundtrip j,rename_dead];exact one_dead _ u
    · rw [written j,rename_bad]; exact not_congr (base_split .first _)
  obtain ⟨x,a,b⟩ := go [[[]]] (by simp [Well])
  obtain ⟨y,c,d⟩ := go [[[],[true]]] (by simp [Well])
  exact ⟨⟨x,a,b.mpr (by simp [Splits])⟩,y,c,fun e =>
    d.mp e ⟨fun z => !z.isEmpty,by simp [Splits]⟩⟩
end ClassicalTM
