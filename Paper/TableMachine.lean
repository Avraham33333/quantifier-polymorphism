import Paper.Constraints

/- A tableau for the very same multitape machines used by the compiler.
Only the certificate bits vary in the initial configuration. Tape cells
are indexed relative to the leftmost reachable cell, with offset T. -/
namespace ClassicalTM
open BitModel
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Machine
variable (M : Machine)
abbrev Tag := M.Readout ⊕ M.I ⊕ (M.I × M.Γ) ⊕ Unit
def label (a : M.Tag) : Nat := (Fintype.equivFin M.Tag a).val
def letter (a : M.Tag) (t j : Nat) := BitModel.Tape.key true (M.label a) t j
theorem key_inj {a b : M.Tag} {s t i j : Nat}
    (e : M.letter a s i=M.letter b t j) : a=b ∧ s=t ∧ i=j := by
  have h := (BitModel.Tape.keys _ _ _ _ _ _ _ _).mp e
  exact ⟨(Fintype.equivFin M.Tag).injective (Fin.ext h.2.1),h.2.2⟩
def atQ (u : M.Readout) (t : Nat) := M.letter (.inl u) t 0
def atH (i : M.I) (t j : Nat) := M.letter (.inr (.inl i)) t j
def atS (i : M.I) (a : M.Γ) (t j : Nat) := M.letter (.inr (.inr (.inl (i,a)))) t j
def proofBit (j : Nat) := M.letter (.inr (.inr (.inr ()))) 0 j

def initSymbol (x : Bits) (T q : Nat) (i : M.I) (j : Nat) (b : Bool) : M.Γ :=
  if j<T then M.symbols none else
  if i=M.main then
    if j-T < x.length then M.symbols (some (x.getD (j-T) false)) else M.symbols none
  else if i=M.aux then
    if j-T<q then M.symbols (some b) else M.symbols none
  else M.symbols none

def shift (j : Nat) (d : Move) : Nat :=
  match d with
  | .left => j-1
  | .stay => j
  | .right => j+1
def position (j T : Nat) : Int := (j : Int) - T

def initRules (x : Bits) (T q : Nat) (v : Coloring) : Prop :=
  (∀ u, v (M.atQ u 0)=true → u.1=M.beginQ) ∧
  ∀ i, v (M.atH i 0 T)=true ∧
    ∀ j, j < 2*T+1 → ∀ b : Bool, v (M.proofBit (j-T))=b →
      v (M.atS i (M.initSymbol x T q i j b) 0 j)=true

def localRules (T t : Nat) (u : M.Readout) (i : M.I) (j : Nat) (v : Coloring) :=
  (∀ a, v (M.atS i a t j)=true → a=u.2 i) ∧
  (t<T →
    v (M.atH i (t+1) (shift j ((M.action u).2.2 i)))=true ∧
    v (M.atS i ((M.action u).2.1 i) (t+1) j)=true ∧
    ∀ k, k<2*T+1 → k≠j → ∀ a,
      v (M.atS i a t k)=true → v (M.atS i a (t+1) k)=true)
def rowRules (T t : Nat) (v : Coloring) :=
  (∃ u, v (M.atQ u t)=true) ∧
  ∀ u, v (M.atQ u t)=true →
    (t=T → M.halt u.1=true ∧ M.accepts u.1 u.2=true) ∧
    (t<T → ∀ r, v (M.atQ r (t+1))=true → r.1=(M.action u).1) ∧
    ∀ i j, j<2*T+1 → v (M.atH i t j)=true → M.localRules T t u i j v
def rules (x : Bits) (T q : Nat) (v : Coloring) :=
  M.initRules x T q v ∧ ∀ t, t<T+1 → M.rowRules T t v

def cert (v : Coloring) (q : Nat) :=
  (List.range q).map (fun j => v (M.proofBit j))
theorem cert_len (v : Coloring) (q : Nat) : (M.cert v q).length=q := by simp [cert]
theorem symbol_eq (x y : Bits) (T j : Nat) (i : M.I) (b : Bool)
    (h : b=y.getD (j-T) false) :
    M.initSymbol x T y.length i j b = M.inputAt x y i (position j T) := by
  subst b
  have k : (position j T).toNat = j-T := by unfold position; omega
  have g : position j T < 0 ↔ j<T := by unfold position; omega
  have E (l : Bits) : (if j-T < l.length then M.symbols (some (l.getD (j-T) false))
      else M.symbols none)=M.symbols l[j-T]? := by
    by_cases e : j-T<l.length
    · simp [List.getD,e]
    · simp [e]
  unfold initSymbol inputAt
  by_cases h : j<T
  · have l (x : Bits) : value x (position j T)=none := by simp [value,g,h]
    simp [h,l]
  · have l (x : Bits) : value x (position j T)=x[j-T]? := by simp [value,g,h,k]
    simp only [h,ite_false,l]
    split <;> first | exact E _ | split <;> first | exact E _ | rfl

theorem within (T t j : Nat) (r : j≤2*T) (d : Move)
    (b : T≤j+t ∧ j≤T+t) (e : t<T) :
    position (shift j d) T = position j T + d.toInt ∧ shift j d ≤ 2*T ∧
      T ≤ shift j d + (t+1) ∧ shift j d ≤ T+(t+1) := by
  cases d <;> simp only [shift,position,Move.toInt] <;> omega

/-- Ground truth at time t. A selected observation is forced to have the
actual state. The read symbols are checked by the current row. -/
def describes (v : Coloring) (T t : Nat) (c : M.Config) :=
  (∀ u, v (M.atQ u t)=true → u.1=c.1) ∧
  (∀ i, ∃ j, j ≤ 2*T ∧ T ≤ j+t ∧ j ≤ T+t ∧ v (M.atH i t j)=true ∧
              position j T=(c.2 i).pos) ∧
  ∀ i j, j<2*T+1 → v (M.atS i ((c.2 i).atCell (position j T)) t j)=true

theorem origin {x : Bits} {T q : Nat} {v : Coloring} (h : M.initRules x T q v) :
    M.describes v T 0 (M.initial x (M.cert v q)) := by
  refine ⟨h.1,fun i => ⟨T,by omega,by omega,by omega,(h.2 i).1,by simp [position,initial]⟩,?_⟩
  intro i j hj
  change v (M.atS i (M.inputAt x (M.cert v q) i (position j T)) 0 j)=true
  by_cases e : j-T<q
  · have z : v (M.proofBit (j-T))=(M.cert v q).getD (j-T) false := by simp [cert,List.getD,e]
    rw [←M.symbol_eq _ _ _ _ _ _ z,cert_len]
    exact (h.2 i).2 j hj _ rfl
  · have r := (h.2 i).2 j hj _ rfl
    rw [←M.symbol_eq _ _ _ _ _ _ rfl,cert_len]
    unfold initSymbol at *
    simpa only [e,ite_false] using r

theorem matching {v : Coloring} {T t : Nat} {c : M.Config}
    (h : M.describes v T t c) (z : M.rowRules T t v)
    {u : M.Readout} (s : v (M.atQ u t)=true) : u=(c.1,M.observe c.2) := by
  refine Prod.ext (h.1 u s) (funext fun i => ?_)
  obtain ⟨j,e,_,_,a,b⟩ := h.2.1 i
  have w := ((z.2 u s).2.2 i j (by omega) a).1 _ (h.2.2 i j (by omega))
  rw [b] at w
  exact w.symm

theorem propagate {v : Coloring} {T t : Nat} {c : M.Config}
    (h : M.describes v T t c) (z : M.rowRules T t v) (lt : t<T) :
    M.describes v T (t+1) (M.step c) := by
  obtain ⟨u,s⟩ := z.1
  obtain rfl := M.matching h z s
  let op := M.action (c.1,M.observe c.2)
  have a := (z.2 _ s).2
  refine ⟨a.1 lt,?_,?_⟩
  · intro i
    obtain ⟨j,e,l,r,d,w⟩ := h.2.1 i
    obtain ⟨p,g,b,f⟩ := within T t j e (op.2.2 i) ⟨l,r⟩ lt
    refine ⟨_,g,b,f,((a.2 i j (by omega) d).2 lt).1,?_⟩
    rw [p,w];rfl
  · intro i k hk
    obtain ⟨j,e,_,_,d,w⟩ := h.2.1 i
    have b := ((a.2 i j (by omega) d).2 lt).2
    change v (M.atS i (if position k T=(c.2 i).pos then op.2.1 i else
      (c.2 i).atCell (position k T)) (t+1) k)=true
    by_cases g : k=j
    · subst k; rw [ite_eq_left w];exact b.1
    · have a : position k T ≠ (c.2 i).pos := by unfold position at *;omega
      rw [ite_eq_right a]; exact b.2 k hk g _ (h.2.2 _ _ hk)

theorem decode {x : Bits} {T q : Nat} {v : Coloring} (h : M.rules x T q v) :
    ∃ y : Bits, y.length=q ∧ M.yes (M.run (M.initial x y) T) := by
  let c := M.initial x (M.cert v q)
  have r (t) (e : t≤T) : M.describes v T t (M.run c t) := by
    induction t with
    | zero => exact M.origin h.1
    | succ t ih => exact M.propagate (ih (by omega)) (h.2 t (by omega)) e
  have z := h.2 T (by omega)
  obtain ⟨u,i⟩ := z.1
  obtain rfl := M.matching (r T (by omega)) z i
  exact ⟨_,M.cert_len v q,(z.2 _ i).1 rfl⟩

def valuation (s : M.Tag → Nat → Nat → Prop) : Coloring :=
  fun key => decide (∃ a t j, M.letter a t j=key ∧ s a t j)
theorem value_correct (s : M.Tag → Nat → Nat → Prop) (a t j) :
    M.valuation s (M.letter a t j)=true ↔ s a t j := by
  simp only [valuation,decide_eq_true_eq]
  constructor
  · rintro ⟨b,u,k,e,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := M.key_inj e
    exact h
  · intro h;exact ⟨_,_,_,rfl,h⟩

def facts (c : Nat → M.Config) (T : Nat) (y : Bits) : M.Tag → Nat → Nat → Prop
  | .inl o, t, _ => o=((c t).1,M.observe (c t).2)
  | .inr (.inl i), t, j => position j T=((c t).2 i).pos
  | .inr (.inr (.inl (i,a))), t, j => a=((c t).2 i).atCell (position j T)
  | .inr (.inr (.inr ())), _, j => y.getD j false=true

theorem reach (x y : Bits) (t : Nat) (i : M.I) :
    let d := ((M.run (M.initial x y) t).2 i).pos;
    -(t : Int) ≤ d ∧ d ≤ (t : Int) := by
  induction t with
  | zero => simp [run,initial]
  | succ t ih =>
    dsimp only
    rw [run]
    let c := M.run (M.initial x y) t
    let d := (M.action (c.1,M.observe c.2)).2.2 i
    change -((t+1 : Nat) : Int) ≤ (c.2 i).pos+d.toInt ∧
      (c.2 i).pos+d.toInt ≤ ((t+1 : Nat) : Int)
    change -(t : Int) ≤ (c.2 i).pos ∧ (c.2 i).pos ≤ (t : Int) at ih
    cases d <;> simp only [Move.toInt] <;>omega

theorem encode (x y : Bits) (T : Nat) (h : M.yes (M.run (M.initial x y) T)) :
    ∃ v, M.rules x T y.length v := by
  let c := M.run (M.initial x y)
  let v := M.valuation (M.facts c T y)
  have states (u t) : v (M.atQ u t)=true ↔ u=((c t).1,M.observe (c t).2) :=
    M.value_correct _ _ _ _
  have heads (i t j) : v (M.atH i t j)=true ↔ position j T=((c t).2 i).pos :=
    M.value_correct _ _ _ _
  have cells (i a t j) : v (M.atS i a t j)=true ↔ a=((c t).2 i).atCell (position j T) :=
    M.value_correct _ _ _ _
  have bits (j) : v (M.proofBit j)=y.getD j false := Bool.eq_iff_iff.mpr (M.value_correct _ _ _ _)
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · intro u e; rw [(states _ _).mp e];rfl
  · intro i
    refine ⟨(heads _ _ _).mpr (by simp [c,position,run,initial]),?_⟩
    intro j _ b e
    exact (cells _ _ _ _).mpr (M.symbol_eq _ _ _ _ _ _ (e.symm.trans (bits _)))
  · intro t _
    refine ⟨⟨_,(states _ _).mpr rfl⟩,?_⟩
    intro u a
    obtain rfl := (states _ _).mp a
    refine ⟨fun z => by subst t;exact h,fun _ r e => ?_,?_⟩
    · rw [(states _ _).mp e]; rfl
    intro i j hj s
    have b := (heads _ _ _).mp s
    let op := M.action ((c t).1,M.observe (c t).2)
    refine ⟨fun a e => ?_,?_⟩
    · rw [(cells _ _ _ _).mp e,b]; rfl
    intro lt
    have k := M.reach x y t i
    change -(t : Int) ≤ ((c t).2 i).pos ∧ ((c t).2 i).pos ≤ (t : Int) at k
    have l : T≤j+t ∧ j≤T+t := by unfold position at b;omega
    have j1 := (within T t j (by omega) (op.2.2 i) l lt).1
    refine ⟨(heads _ _ _).mpr ?_,(cells _ _ _ _).mpr ?_,?_⟩
    · rw [j1,b]; rfl
    · change op.2.1 i=(if position j T=((c t).2 i).pos then op.2.1 i else
        ((c t).2 i).atCell (position j T))
      rw [ite_eq_left b]
    · intro r _ ne a e
      apply (cells _ _ _ _).mpr
      change a=(if position r T=((c t).2 i).pos then op.2.1 i else
        ((c t).2 i).atCell (position r T))
      have z : position r T≠((c t).2 i).pos := by unfold position at *; omega
      rw [ite_eq_right z]; exact (cells _ _ _ _).mp e

theorem tableau_iff (x : Bits) (T q : Nat) :
    (∃ v, M.rules x T q v) ↔ ∃ y : Bits, y.length=q ∧ M.yes (M.run (M.initial x y) T) := by
  constructor
  · rintro ⟨v,h⟩;exact M.decode h
  · rintro ⟨y,rfl,e⟩;exact M.encode x y T e
end Machine
end
end ClassicalTM
