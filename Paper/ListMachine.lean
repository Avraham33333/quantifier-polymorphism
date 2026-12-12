import Paper.Wires
namespace Physical
open BitModel
set_option autoImplicit false
variable {X A B : Type} [Wire A] [Wire B]
namespace Poly
variable {u v : X → Bits}
theorem toBits (h : Poly u (fun x => wire (v x))) : Poly u v := by
  have s : Poly u (fun x => elems (fun b => [b]) (v x)) := h
  refine (s.traverse (fun _ b => [b]) (rest (v:=fun z : X × Bool => u z.1) input)).replace ?_
  intro x;induction v x <;> simp_all
theorem fromBits (h : Poly u v) : Poly u (fun x => wire (v x)) := by
  refine (h.flat (fun a => [true,a,false])).replace ?_
  intro x; induction v x with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons,ih];rfl
theorem addWire (h : Poly u (fun x => wire (v x))) : Poly u (fun x => quoteBits (v x)) :=
  h.toBits.quote
theorem packList {l : X → List Bits} (h : Poly u (fun x => wire (l x))) :
    Poly u (fun x => pack (l x)) := by
  have s : Poly u (fun x => elems wire (l x)) := h
  exact s.traverse (fun _ b => quoteBits b)
    (addWire (v:=Prod.snd) (rest (v:=fun z : X × Bits => u z.1) input))
theorem emitFields (h : Poly u v) : Poly u (fun x => wire (fields (v x))) := by
  have d : Poly u (fun x => elems id (fields (v x))) := by
    simpa only [elems,List.map_id_fun,id_eq] using h.canon
  refine (d.traverse (fun _ b => quoteBits (wire b))
    (quote (fromBits (v:=Prod.snd) (rest (v:=fun z : X × Bits => u z.1) input)))).replace ?_
  intro x; change _ = pack (List.map wire _)
  simp [pack,List.flatMap_map]

theorem via (l : X → List A) {f : X → Bits} {z : List A → Bits}
    (s : Poly (@wire (List A) _) z) (h : Poly f (fun x => wire (l x))) : Poly f (fun x => z (l x)) :=
  h.thenP (s.re l)

theorem stepList : Poly (@wire (List A) _) (fun l => wire l.tail) := by
  apply branch (b:=fun l => decide (wire l=[])) (input.eq (const []))
  · apply (const []).replace
    rintro ⟨l,h⟩; have e : l=[] := inject.mp (of_decide_eq_true h)
    subst l; rfl
  · have r : Poly (fun p : A × List A => wire (p.1::p.2)) (fun p => wire p.2) :=
      Real.snd
    apply r.mapOut
    rintro ⟨_|⟨x,t⟩,h⟩
    · contradiction
    · exact ⟨(x,t),rfl,rfl⟩

theorem headD (d : X → A) (l : X → List A) (s : Poly u (fun x => wire (l x)))
    (h : Poly u (fun x => wire (d x))) : Poly u (fun x => wire ((l x).headD (d x))) := by
  apply (s.eq (const [])).branch
  · exact (h.re Subtype.val).replace (by
      intro x
      have e : l x=[] := inject.mp (of_decide_eq_true x.property)
      simp [e])
  · have r : Poly (fun p : A × List A => wire (p.1::p.2)) (fun p => wire p.1) := Real.fst
    apply (s.re Subtype.val).thenP
    apply r.mapOut
    intro x
    have e:=x.property
    simp only [Function.comp_apply]
    cases k : l x with
    | nil => simp [k] at e
    | cons y t => exact ⟨(y,t),rfl,rfl⟩

omit [Wire A] in
theorem repBound (u : A → Bits) (step : A → A)
    (s : Poly u (u ∘ step)) (len : ∀ a, (u (step a)).length ≤ (u a).length)
    (res : Nat → A → Bits) (base : Poly u (res 0))
    (e : ∀ n a, res (n+1) a=res n (step a)) :
    Poly (fun p : Nat × A => frame (unary p.1) (u p.2)) (fun p => res p.1 p.2) := by
  refine scan (fun k => k.getD false) (fun p : Nat × A => (p.1+1,p.2))
    (fun p => (p.1,step p.2)) (fun _ => []) ?_ ?_ (fun p => e _ _) ?_ ?_ ?_
  · rintro ⟨_|n,a⟩ h
    · contradiction
    · exact ⟨(n,a),rfl⟩
  · rintro ⟨n,a⟩;simp only [frame_len,un_len];have := len a;omega
  · exact const []
  · have q : Poly (fun p : Nat × A => frame (unary (p.1+1)) (u p.2))
        (fun p => frame (false::unary p.1) (u p.2)) := by
      apply input.replace; intro x;simp [unary,List.replicate_succ]
    exact q.first.tail.pair (q.rest.thenP (s.re Prod.snd))
  · let D := {p : Nat × A // live (fun k => k.getD false) (frame (unary p.1) (u p.2)) = false}
    apply (input.rest (v:=fun x : D => unary x.val.1) (w:=fun x : D => u x.val.2)).thenP
    apply base.mapOut
    rintro ⟨⟨_|n,a⟩,h⟩
    · exact ⟨a,rfl,rfl⟩
    · have : live (fun k => k.getD false) (frame (unary (n+1)) (u a))=true := by
        simp [unary,List.replicate_succ,frame,live,quoteBits]
      contradiction
end Poly
namespace Real
theorem encode : Real pack :=
  Poly.fromBits (Poly.packList (l:=id) .input)
theorem splitBits : Real fields :=
  Poly.emitFields (v:=id) (Poly.toBits .input)
theorem tail : Real (@List.tail A) := Poly.stepList
theorem get : Real (fun p : List A × Nat × A => p.1.getD p.2.1 p.2.2) := by
  have step (a : List A) : (wire a.tail).length ≤ (wire a).length := by
    cases a <;>simp [wire_cons] <;>omega
  have h := Poly.repBound wire List.tail Poly.stepList step (fun n l => wire (l.drop n))
    (Poly.input.replace (by simp)) (by intro n a; cases a <;> simp)
  have i : Poly wire (fun p : List A × Nat × A => frame (unary p.2.1) (wire p.1)) :=
    (fst.comp snd : Real (fun p : List A × Nat × A => p.2.1)).pair fst
  have s := i.thenP (h.re (fun p : List A × Nat × A => (p.2.1,p.1)))
  apply (Poly.headD (fun p : List A × Nat × A => p.2.2) (fun p => p.1.drop p.2.1) s
    (snd.comp snd : Real (fun p : List A × Nat × A => p.2.2))).replace
  intro p
  simp [List.headD_eq_head?_getD,List.getD]
theorem plus : Real (fun p : Nat × Nat => p.1+p.2) := by
  have h : Poly wire (fun p : Nat × Nat => unary p.1) := fst
  apply (h.cat (w:=fun p : Nat × Nat => unary p.2) snd).replace
  intro p;change _ = unary (p.1+p.2)
  simp [unary,List.replicate_append_replicate]
theorem minus : Real (fun p : Nat × Nat => p.1-p.2) := by
  have s : Poly unary (unary ∘ (fun n => n-1)) := by
    apply Poly.input.tail.replace;intro x;cases x <;>simp [unary,List.replicate_succ]
  have h := Poly.repBound unary (fun n => n-1) s (by simp [un_len])
    (fun n m => unary (m-n)) (Poly.input.replace (by simp)) (by intro n m;congr 1;omega)
  have p : Real (fun z : Nat × Nat => (z.2,z.1)) := snd.pair fst
  exact Poly.thenP p (h.re (fun z : Nat × Nat => (z.2,z.1)))
theorem mul : Real (fun p : Nat × Nat => p.1*p.2) := by
  unfold Real
  refine Poly.scan (fun k => k.getD false) (fun p : Nat × Nat => (p.1+1,p.2))
    id (fun p => unary p.2) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨_|n,a⟩ h
    · contradiction
    · exact ⟨(n,a),rfl⟩
  · rintro ⟨n,a⟩; simp only [id_eq,wire_pair];change (frame (unary n) _).length < (frame (unary (n+1)) _).length
    simp [un_len]
  · rintro ⟨n,a⟩;change unary ((n+1)*a)=unary a ++ unary (n*a)
    rw [Nat.succ_mul,Nat.add_comm];simp [unary,List.replicate_append_replicate]
  · exact Poly.re (snd : Real (@Prod.snd Nat Nat)) _
  · have w : Poly (fun p : Nat × Nat => wire (p.1+1,p.2))
        (fun p => frame (false::unary p.1) (unary p.2)) :=
      Poly.input.replace (by intro p;change frame (unary (p.1+1)) _=_;simp [unary,List.replicate_succ];rfl)
    exact w.first.tail.pair w.rest
  · apply (Poly.const []).replace
    rintro ⟨⟨_|n,a⟩,h⟩
    · simp; rfl
    · have : live (fun k => k.getD false) (wire (n+1,a))=true := by
        change live _ (frame (unary (n+1)) _) = _;simp [unary,List.replicate_succ,frame,live,quoteBits]
      contradiction

theorem upto : Real List.range := by
  suffices v : Poly unary (fun n => (wire (List.range n)).reverse) from
    v.rev.replace (by simp)
  refine Poly.scan Option.isSome Nat.succ id (fun n => (quoteBits (unary n)).reverse) ?_
    (by simp [un_len]) ?_ ?_ ?_ ?_
  · rintro (_|n) h
    · contradiction
    · exact ⟨n,rfl⟩
  · intro n
    rw [List.range_succ,wire_append,List.reverse_append,id_eq]
    simp [wire_cons,frame]; rfl
  · exact Poly.input.tail.quote.rev
  · exact Poly.input.tail
  · apply (Poly.const []).replace
    rintro ⟨_|n,h⟩
    · rfl
    · have : live Option.isSome (unary n.succ)=true := by simp [live,unary,List.replicate_succ]
      contradiction

theorem member [DecidableEq A] : Real (fun z : A × List A => decide (z.1∈z.2)) := by
  have s : Poly wire (fun p : A × List A => Poly.elems wire p.2) := snd
  let g (p : A × List A) (x : A) := if x=p.1 then [true] else []
  have e : Real (fun z : (A × List A) × A => decide (z.2=z.1.1)) :=
    eq.comp (snd.pair (fst.comp fst))
  have j : Poly wire (fun z : (A × List A) × A => [decide (z.2=z.1.1)]) := e
  have f := s.traverse g ((j.casesOf (Poly.const [true]) (Poly.const [])).replace (by simp [g]))
  have z := (f.eq (Poly.const [])).casesOf (Poly.const [false]) (Poly.const [true])
  apply z.replace
  rintro ⟨x,l⟩
  have k : l.flatMap (g (x,l)) = [] ↔ x∉l := by
    simp [g,List.flatMap_eq_nil_iff]; grind
  change (if decide (l.flatMap (g (x,l)) = []) then [false] else [true])=[decide (x∈l)]
  by_cases a : x∈l <;>simp [a,k]

theorem nub [DecidableEq A] : Real (@uniq A _) := by
  let u (z : Unit × A × List A) := frame (wire (z.2.1::z.2.2)) []
  have s : Poly u (fun z => frame (frame (wire z.2.1) (wire z.2.2)) []) := .input
  have b : Poly u (fun z => [decide (z.2.1∈z.2.2)]) := s.first.thenP (Poly.re member Prod.snd)
  have h := b.casesOf (Poly.const []) s.first.first.quote
  have w := Poly.collect (fun _ : Unit => []) wire (fun _ l => wire (uniq l))
    (fun _ (x : A) t => if decide (x∈t) then [] else quoteBits (wire x))
    (fun _ => rfl) (by intro _ x t;by_cases a : x∈t <;>simp [uniq,a]; rfl) h
  exact (Poly.input.pair (.const [])).thenP (w.re (fun l => ((),l)))

open QP.Gadget QP.Gadget.Label
theorem edgeW : Real (@edge A) := (Poly.const (unary 2)).pair Poly.input
theorem pointW : Real (@pt A) := (Poly.const (unary 3)).pair Poly.input
def labelTag : Label A → Nat
  | blank => 0
  | star => 1
  | edge _ => 2
  | pt _ => 3
def value : Label A → BitModel.Bits
  | blank | star => []
  | edge l => wire l
  | pt a => wire a
theorem labelled : Poly wire (fun z : Label A => frame (unary (labelTag z)) (value z)) :=
  Poly.input.replace (by intro z;cases z <;> rfl)
theorem tag : Real (@labelTag A) := labelled.first
theorem edgeData : Real (fun z : Label A => match z with | .edge e => e | _ => []) := by
  apply ((labelled.first.eq (Poly.const (unary 2))).casesOf labelled.rest (Poly.const [])).replace
  intro z;cases z <;>rfl
theorem point (a : A) : Real (fun z : Label A => match z with | .pt x => x | _ => a) := by
  apply ((labelled.first.eq (Poly.const (unary 3))).casesOf labelled.rest (Poly.const (wire a))).replace
  intro z;cases z <;>rfl
end Real
end Physical
