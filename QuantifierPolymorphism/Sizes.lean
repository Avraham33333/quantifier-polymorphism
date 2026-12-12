import QuantifierPolymorphism.Witness
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false

-- c i charges the i-th guard. Each binder is one additional constructor.
def weight (c : Nat → Nat) : Word → Nat → Nat
  | [], _ => 1
  | _::w, i => 1+c i+weight c w (i+1)
def Test.cost (c : Nat → Nat) : Test → Nat → Nat
  | .lit _, _ => 1
  | .neg p, i => 1+p.cost c i
  | .both p q, i | .either p q, i => 1+p.cost c i+q.cost c i
  | .bind _ p, i => 1+c i+p.cost c (i+1)
def Open.cost (c : Nat → Nat) : Open → Nat → Nat
  | .test q, i => q.cost c i
  | .both p q, i | .imp p q, i => 1+p.cost c i+q.cost c i
  | .next p, i => 1+p.cost c (i+1)

theorem closed_size (c : Nat → Nat) (w : Word) (b k : Bool) (i : Nat) :
    (closed b k w).cost c i=weight c w i := by
  induction w generalizing i <;> simp_all [closed,Test.cost,weight]
theorem weight_pos (c : Nat → Nat) (w : Word) (i : Nat) : 1 ≤ weight c w i := by
  cases w <;> simp [weight] <;> omega
theorem d_size (c : Nat → Nat) (w : Word) (r i : Nat) (n : Nat) (h : weight c w i ≤ n) :
    (D w r).cost c i ≤ (10+4*w.length)*n := by
  induction w generalizing r i with
  | nil =>
    have := weight_pos c [] i
    cases r <;> simp only [D,sameBit,Test.cost,closed_size,List.length_nil] <;> omega
  | cons a w ih =>
    have e : (10+4*(a::w).length)*n=(10+4*w.length)*n+4*n := by
      rw [show 10+4*(a::w).length=10+4*w.length+4 by simp; omega,Nat.add_mul]
    rw [e]
    have p := weight_pos c (a::w) i
    have g : weight c w (i+1) ≤ n := by rw [weight] at h; omega
    cases r with
    | zero => simp only [D,sameBit,Test.cost,closed_size]; rw [Nat.add_mul]; omega
    | succ r =>
      have j := ih r (i+1) g
      cases a <;> simp only [D,Test.cost,closed_size,weight] at * <;> omega
theorem w_size (c : Nat → Nat) (w : Word) (r i : Nat) (n : Nat) (h : weight c w i ≤ n) :
    (W w r).cost c i ≤ (w.length+1)*((12+4*w.length)*n) := by
  induction w generalizing r i with
  | nil =>
    have := weight_pos c [] i
    cases r <;> simp only [W,sameBit,Open.cost,Test.cost,closed_size,List.length_nil] <;> omega
  | cons a w ih =>
    have g : weight c w (i+1) ≤ n := by rw [weight] at h; omega
    have p := weight_pos c (a::w) i
    have e : (12+4*(a::w).length)*n=(12+4*w.length)*n+4*n := by
      rw [show 12+4*(a::w).length=12+4*w.length+4 by simp; omega,Nat.add_mul]
    rw [e,List.length_cons,Nat.succ_mul (w.length+1),Nat.mul_add (w.length+1)]
    have l : (12+4*w.length)*n=(10+4*w.length)*n+2*n := by
      rw [show 12+4*w.length=10+4*w.length+2 by omega,Nat.add_mul]
    cases r with
    | zero => simp only [W,sameBit,Open.cost,Test.cost,closed_size]; rw [l]; omega
    | succ r =>
      have j := ih r (i+1) g
      have d := d_size c w r (i+1) n g
      cases a <;> simp only [W,Open.cost] <;> omega
end QP
