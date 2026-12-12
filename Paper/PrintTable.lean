import Paper.TableMachine
namespace ClassicalTM
open BitModel Fast
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {X : Type} [SizeOf X] [Physical.Wire X]
theorem ltFast {a b : X → Nat} (ha : Fast a) (hb : Fast b) :
    Fast (fun x => decide (a x < b x)) := by
  have h := ((hb.minus ha).eq (const 0)).flip
  exact BitModel.pointwise h (by intro x;apply Bool.eq_iff_iff.mpr; simp [Nat.sub_eq_zero_iff_le])
theorem Spec.lt {a b : X → Nat} {R : X → Coloring → Prop} (ha : Fast a)
    (hb : Fast b) (s : Spec R) : Spec (fun x v => a x < b x → R x v) :=
  (Spec.whenB (ltFast ha hb) s).equiv (by simp)
theorem Spec.eq {a b : X → Nat} {R : X → Coloring → Prop} (ha : Fast a)
    (hb : Fast b) (s : Spec R) : Spec (fun x v => a x = b x → R x v) :=
  (Spec.whenB (ha.eq hb) s).equiv (by simp)
theorem Spec.ne {a b : X → Nat} {R : X → Coloring → Prop} (ha : Fast a)
    (hb : Fast b) (s : Spec R) : Spec (fun x v => a x ≠ b x → R x v) :=
  (Spec.whenB (ha.eq hb).flip s).equiv (by simp)

namespace Machine
variable (M : Machine)

theorem addr (a : M.Tag) {t i : X → Nat} (ht : Fast t) (hi : Fast i) :
    Fast (fun x => M.letter a (t x) (i x)) :=
  BitModel.Tape.key_fast true (const _) ht hi
theorem ctrl (u : M.Readout) {t : X → Nat} (ht : Fast t) :
    Fast (fun x => M.atQ u (t x)) := M.addr _ ht (const _)
theorem hp (i : M.I) {t k : X → Nat} (ht : Fast t) (hk : Fast k) :
    Fast (fun x => M.atH i (t x) (k x)) := M.addr _ ht hk
theorem sp (i : M.I) (a : M.Γ) {t k : X → Nat} (ht : Fast t) (hk : Fast k) :
    Fast (fun x => M.atS i a (t x) (k x)) := M.addr _ ht hk
theorem stepFast (d : Move) {i : X → Nat} (hi : Fast i) :
    Fast (fun x => shift (i x) d) := by
  cases d
  · exact hi.minus (const 1)
  · exact hi
  · exact hi.plus (const 1)
theorem width {T : X → Nat} (h : Fast T) : Fast (fun x => 2*T x+1) :=
  ((const 2).mul h).plus (const 1)

theorem initCell {s : X → Bits} {T q j : X → Nat} (a : Fast s) (b : Fast T)
    (c : Fast q) (d : Fast j) (i : M.I) (r : Bool) :
    Spec (fun x v => v (M.atS i (M.initSymbol (s x) (T x) (q x) i (j x) r) 0 (j x))=true) := by
  have one (y : Option Bool) := Spec.lit (M.sp i (M.symbols y) (const 0) d)
  have empty := one none
  have main := Spec.choose (ltFast (d.minus b) a.len)
    (Spec.choose (a.get (d.minus b) (const false)) (one (some true)) (one (some false))) empty
  have alt := Spec.choose (ltFast (d.minus b) c) (one (some r)) empty
  by_cases h : i=M.main
  · apply (Spec.choose (ltFast d b) empty main).equiv
    intro x v
    simp only [initSymbol,h,ite_true,decide_eq_true_eq]
    split <;> first | rfl | split <;> first | rfl | cases (s x).getD (j x-T x) false <;> simp
  by_cases e : i=M.aux
  · apply (Spec.choose (ltFast d b) empty alt).equiv
    intro x v
    simp only [initSymbol,M.distinct.symm,e,ite_true,ite_false,decide_eq_true_eq]
    split <;> first | rfl | split <;>rfl
  · apply empty.equiv; intro x v; simp [initSymbol,h,e]

theorem startFast {s : X → Bits} {T q : X → Nat} (a : Fast s) (b : Fast T) (c : Fast q) :
    Spec (fun x v => M.initRules (s x) (T x) (q x) v) := by
  unfold initRules
  apply Spec.andS
  · apply Spec.every;intro u
    exact Spec.given (const _) (Spec.fixed _)
  apply Spec.every;intro i
  apply Spec.andS (Spec.lit (M.hp i (const _) b))
  apply Spec.times (width b)
  apply Spec.every;intro r
  apply Spec.assumeBit (M.addr _ (const 0) (input.snd.minus (b.comp input.fst))) r
  exact M.initCell (a.comp input.fst) (b.comp input.fst) (c.comp input.fst) input.snd i r

theorem localFast {T t j : X → Nat} (b : Fast T) (c : Fast t) (d : Fast j)
    (u : M.Readout) (i : M.I) :
    Spec (fun x v => M.localRules (T x) (t x) u i (j x) v) := by
  unfold localRules
  have next := c.plus (const 1)
  apply Spec.andS
  · apply Spec.every;intro a
    exact Spec.given (M.sp i a c d) (Spec.fixed _)
  apply Spec.lt c b
  apply Spec.andS (Spec.lit (M.hp i next (stepFast _ d)))
  apply Spec.andS (Spec.lit (M.sp i _ next d))
  apply Spec.times (width b)
  apply Spec.ne input.snd (d.comp input.fst)
  apply Spec.every;intro a
  exact Spec.given (M.sp i a (c.comp input.fst) input.snd)
    (Spec.lit (M.sp i a (next.comp input.fst) input.snd))

theorem rowFast {T t : X → Nat} (b : Fast T) (c : Fast t) :
    Spec (fun x v => M.rowRules (T x) (t x) v) := by
  unfold rowRules
  apply Spec.andS
  · apply Spec.pick;intro u;exact M.ctrl u c
  apply Spec.every;intro u
  apply Spec.given (M.ctrl u c)
  apply Spec.andS (Spec.eq c b (Spec.fixed _))
  apply Spec.andS
  · apply Spec.lt c b
    apply Spec.every;intro r
    exact Spec.given (M.ctrl r (c.plus (const 1))) (Spec.fixed _)
  apply Spec.every;intro i
  apply Spec.times (width b)
  apply Spec.given (M.hp i (c.comp input.fst) input.snd)
  exact M.localFast (b.comp input.fst) (c.comp input.fst) input.snd u i

theorem printRules {p q : Nat → Nat} (a : Bound p) (b : Bound q) :
    Spec (fun x : Bits => fun v => M.rules x (p x.length) (q x.length) v) := by
  have H : Fast (fun x : Bits => p x.length) := (BitModel.Tape.bound_fast a).comp input.len
  have G : Fast (fun x : Bits => q x.length) := (BitModel.Tape.bound_fast b).comp input.len
  unfold rules
  apply Spec.andS (M.startFast input H G)
  apply Spec.times (H.plus (const 1))
  exact M.rowFast (H.comp input.fst) input.snd
end Machine
end
end ClassicalTM
