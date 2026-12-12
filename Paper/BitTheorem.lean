import Paper.Verifier
import Paper.Conversion
import Paper.Machine

namespace BitModel
open QP Role
set_option autoImplicit false
/-- A bit-level bound over the actual sizes of the input and output.
The charge includes construction of intermediate data. -/
theorem bit_time {f : Bits → Bits} (h : Fast f) :
    ∃ t p, Runs f t ∧ Bound p ∧ ∀ x, t x ≤ p x.length ∧ (f x).length ≤ p x.length := by
  obtain ⟨_,t,p,e,b,g⟩ := h
  refine ⟨t,_,e,b.sub (.add (.num 1) (.mul (.num 2) .var)),fun x => ?_⟩
  have k := g x
  rw [bit_length] at k
  exact ⟨k.1,Nat.le_trans (len_bound _) k.2⟩
theorem reduction_bound {L R : Lang} (h : Karp L R) :
    ∃ (f : Bits → Bits) (t : Bits → Nat) (p : Nat → Nat), Runs f t ∧ Bound p ∧
      ∀ x, t x ≤ p x.length ∧ (f x).length ≤ p x.length ∧ (L x ↔ R (f x)) := by
  obtain ⟨f,g,c⟩ := h
  obtain ⟨t,p,e,b,z⟩ := bit_time g
  exact ⟨_,_,_,e,b,fun x => ⟨(z x).1,(z x).2,c x⟩⟩

/-- Hardness against every language accepted by a polynomially clocked
nondeterministic tape machine, and against every uniform clause verifier.
The map and the running time in each case are uniform on all bit strings. -/
def HardFor (R : Lang) :=
  (∀ L, Tape.Recognizes L → Karp (negate L) R) ∧
  (∀ L, Uniform L → Karp (negate L) R)
def CompleteFor (R : Lang) :=
  Certificates (negate R) ∧ Uniform (negate R) ∧ HardFor R
theorem transfer_binary {R : Lang} (e : Karp (negate splitLang) R) : HardFor R :=
  ⟨fun L h => (Tape.split_hard L h).flip.thenK e,
   fun L h => (split_complete.2 L h).flip.thenK e⟩

/-- The three tests appear in the same order as (22). No arity, size
or well-formedness assumption is imposed on an input string. -/
theorem binary_theorem :
    (∀ w : Word, w ≠ [] →
      (Verification.tests w → CompleteFor (accepts w)) ∧
      (¬Verification.tests w → Decides (accepts w))) ∧
    (∀ w, Verification.tests w → 4 ≤ w.length) ∧
    Verification.tests [E,U,E,C] ∧
    (∀ R : Lang, (∀ s, oneEnd s → (R s ↔ accepts [E,U,E,C] s)) → HardFor R) := by
  refine ⟨fun w _ => ⟨fun h => ?_, fun h => ?_⟩,fun w t =>
    minimum w ((Verification.matchTests _).mp t),
    (Verification.matchTests _).mpr Verification.threshold.1,fun R h =>
      transfer_binary (one_reduction R h)⟩
  · exact ⟨binary_upper w,uniform_upper w,
      transfer_binary (split_reduce w ((Verification.matchTests _).mp h))⟩
  · exact easy_binary w (mt (Verification.matchTests _).mpr h)

/-- End-to-end machine hardness with explicit output and time polynomials. -/
theorem from_tape (w : Word) (h : Verification.tests w) (m : Tape.Machine)
    {p : Nat → Nat} (b : Bound p) :
    ∃ (f : Bits → Bits) (t : Bits → Nat) (q : Nat → Nat), Runs f t ∧ Bound q ∧
    ∀ x, t x ≤ q x.length ∧ (f x).length ≤ q x.length ∧
      ((¬∃ a, Tape.Run m x (p x.length+1) a) ↔ accepts w (f x)) := by
  let L := fun x : Bits => ∃ a, Tape.Run m x (p x.length+1) a
  exact reduction_bound ((transfer_binary (split_reduce w ((Verification.matchTests _).mp h))).1
    L ⟨m,p,b,fun _ => Iff.rfl⟩)

/-- Both representations of the input have the same query. -/
theorem as_scope {w : Word} {t : BT} (h : Proper w t) :
    accepts w (write w t) ↔
      ¬ ∃ P : Bits → Prop, Gap (treeScope t) w (finalP t.val P) := by
  exact (written h).trans (not_congr (final_value (covered h))).symm
end BitModel
