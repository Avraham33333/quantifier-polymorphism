import QuantifierPolymorphism.Classification
/- Uniform first-order list programs. Polynomial time is certified, not
   supplied by a cost oracle. Only the enumerated elementary operations,
   composition, pairing and traversal are allowed. Naturals are unary,
   identifiers are strings, and data are charged at their full tree size. -/
namespace BitModel
open QP
set_option autoImplicit false
abbrev Bits := List Bool
variable {A : Type}

-- Escape every payload bit by 1 and terminate each field by 0.
def quoteBits : Bits → Bits
  | [] => [false]
  | x::xs => true::x::quoteBits xs
def pack (s : List Bits) := s.flatMap quoteBits
def fields : Bits → List Bits
  | [] | [true] => []
  | false::l => [] :: fields l
  | true::b::l => match fields l with | [] => [] | x::xs => (b::x)::xs

theorem scan_quote (s t : Bits) : fields (quoteBits s ++ t) = s::fields t := by
  induction s <;> simp_all [fields,quoteBits]
theorem unpack (s : List Bits) : fields (pack s) = s := by
  induction s with
  | nil => rfl
  | cons a s ih => exact (scan_quote a (pack s)).trans (congrArg (List.cons a) ih)
theorem pack_inj {s t : List Bits} : pack s = pack t ↔ s=t :=
  ⟨fun e => by simpa only [unpack] using congrArg fields e,congrArg _⟩

def uniq [DecidableEq A] : List A → List A
  | [] => []
  | x::xs => if x∈xs then uniq xs else x::uniq xs
@[simp] theorem in_uniq [DecidableEq A] (x : A) (l : List A) : x∈uniq l ↔ x∈l := by
  induction l with
  | nil => simp [uniq]
  | cons a l ih =>
    rw [uniq]; split <;> simp [ih] <;> grind
theorem unique [DecidableEq A] (l : List A) : (uniq l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih => rw [uniq]; split <;> simp_all

end BitModel
namespace BitModel
open QP
set_option autoImplicit false
-- Finite structural operations. There is no arbitrary callback in this set.
-- All comparisons are structural. No numeric decoding of identifiers occurs.
inductive Atom : {A B : Type} → (A → B) → Prop where
  | first {A B : Type} : Atom (@Prod.fst A B)
  | second {A B : Type} : Atom (@Prod.snd A B)
  | cond {A : Type} : Atom (fun p : Bool × A × A => if p.1 then p.2.1 else p.2.2)
  | eq {A : Type} [DecidableEq A] : Atom (fun p : A × A => decide (p.1=p.2))
  | plus : Atom (fun p : Nat × Nat => p.1+p.2)
  | minus : Atom (fun p : Nat × Nat => p.1-p.2)
  | mul : Atom (fun p : Nat × Nat => p.1*p.2)
  | upto : Atom List.range
  | size {A : Type} : Atom (@List.length A)
  | cat {A : Type} : Atom (fun p : List A × List A => p.1++p.2)
  | join {A : Type} : Atom (@List.flatten A)
  | push {A : Type} : Atom (fun p : A × List A => p.1::p.2)
  | tail {A : Type} : Atom (@List.tail A)
  | get {A : Type} : Atom (fun p : List A × Nat × A => p.1.getD p.2.1 p.2.2)
  | nub {A : Type} [DecidableEq A] : Atom (@uniq A _)
  | pack : Atom BitModel.pack
  | fields : Atom BitModel.fields
  | mk {A : Type} : Atom (fun p : A × List (Tree A) => Tree.node p.1 p.2)
  | val {A : Type} : Atom (@Tree.val A)
  | kids {A : Type} : Atom (@Tree.kids A)
  | edge {A : Type} : Atom (@Gadget.Label.edge A)
  | pt {A : Type} : Atom (@Gadget.Label.pt A)
  | tag {A : Type} : Atom (fun z : Gadget.Label A => match z with
        | .blank => 0 | .star => 1 | .edge _ => 2 | .pt _ => 3)
  | edgeData {A : Type} : Atom (fun z : Gadget.Label A => match z with | .edge e => e | _ => [])
  | point {A : Type} (a : A) : Atom (fun z : Gadget.Label A => match z with | .pt u => u | _ => a)

-- Polynomial expressions contain constants, the input size, sums and products.
inductive Bound : (Nat → Nat) → Prop where
  | var : Bound (fun n => n)
  | num (k : Nat) : Bound (fun _ => k)
  | add {p q} : Bound p → Bound q → Bound (fun n => p n + q n)
  | mul {p q} : Bound p → Bound q → Bound (fun n => p n * q n)

theorem Bound.mono {p} (h : Bound p) {m n : Nat} (le : m ≤ n) : p m ≤ p n := by
  induction h with
  | var => exact le
  | num => exact Nat.le_refl _
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b

theorem Bound.sub {p q} (h : Bound p) (k : Bound q) : Bound (fun n => p (q n)) := by
  induction h with
  | var => exact k
  | num => exact .num _
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

-- A structural primitive gets a conservative cubic charge in unary
-- constructor units. List traversal sums the charges on every element.
def toll (n : Nat) := (n+2)*(n+2)*(n+2)

inductive Runs : {A B : Type} → [SizeOf A] → [SizeOf B] → (A → B) → (A → Nat) → Prop where
  | input {A : Type} [SizeOf A] : Runs (fun x : A => x) (fun x => 1+sizeOf x)
  | const {A B : Type} [SizeOf A] [SizeOf B] (b : B) : Runs (fun _ : A => b) (fun _ => 1+sizeOf b)
  | op {A B : Type} [SizeOf A] [SizeOf B] {f : A → B} : Atom f →
      Runs f (fun x => toll (sizeOf x) + sizeOf (f x))
  | seq {A B C : Type} [SizeOf A] [SizeOf B] [SizeOf C] {f : A → B} {g : B → C} {s t} :
      Runs f s → Runs g t → Runs (fun x => g (f x)) (fun x => 1+s x+t (f x))
  | pair {A B C : Type} [SizeOf A] [SizeOf B] [SizeOf C] {f : A → B} {g : A → C} {s t} :
      Runs f s → Runs g t → Runs (fun x => (f x,g x)) (fun x => 1+s x+t x)
  | each {A B C : Type} [SizeOf A] [SizeOf B] [SizeOf C] {f : A → List B} {g : A × B → C} {s t} :
      Runs f s → Runs g t → Runs (fun x => (f x).map (fun y => g (x,y)))
        (fun x => 1+s x+((f x).map (fun y => 1+sizeOf x+t (x,y))).sum)

variable {A B C X : Type}
variable [SizeOf A] [SizeOf B] [SizeOf C] [SizeOf X]

def Fast (f : A → B) := ∃ t p, Runs f t ∧ Bound p ∧
  ∀ x, t x ≤ p (sizeOf x) ∧ sizeOf (f x) ≤ p (sizeOf x)

theorem Fast.input : Fast (fun x : A => x) :=
  ⟨_,_,.input,.add (.num 1) .var,fun _ => ⟨Nat.le_refl _,Nat.le_add_left _ _⟩⟩
theorem Fast.const (b : B) : Fast (fun _ : A => b) :=
  ⟨_,_,.const b,.num (1+sizeOf b),fun _ => ⟨Nat.le_refl _,Nat.le_add_left _ _⟩⟩
theorem Fast.op {f : A → B} (a : Atom f) {q} (b : Bound q)
    (h : ∀ x, sizeOf (f x) ≤ q (sizeOf x)) : Fast f := by
  have d : Bound (fun n => n+2) := .add .var (.num 2)
  exact ⟨_,_,.op a,.add (.mul (.mul d d) d) b,fun x =>
    ⟨Nat.add_le_add_left (h x) _,Nat.le_trans (h x) (Nat.le_add_left _ _)⟩⟩

theorem Fast.comp {f : A → B} {g : B → C} (G : Fast g) (F : Fast f) :
    Fast (fun x => g (f x)) := by
  obtain ⟨s,p,a,b,c⟩ := F
  obtain ⟨t,q,d,e,h⟩ := G
  refine ⟨_,_,.seq a d,.add (.add (.num 1) b) (e.sub b),fun x => ?_⟩
  have l := c x
  have m := h (f x)
  have r := e.mono l.2
  dsimp only; omega

theorem Fast.pair {f : A → B} {g : A → C} (F : Fast f) (G : Fast g) :
    Fast (fun x => (f x,g x)) := by
  obtain ⟨s,p,a,b,c⟩ := F
  obtain ⟨t,q,d,e,h⟩ := G
  refine ⟨_,_,.pair a d,.add (.add (.num 1) b) e,fun x => ?_⟩
  have := c x
  have := h x
  simp only [Prod.mk.sizeOf_spec]; omega

theorem sum_bound {f : A → Nat} (l : List A) (k : Nat) (h : ∀ a ∈ l, f a ≤ k) :
    (l.map f).sum ≤ sizeOf l*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.cons.sizeOf_spec,Nat.add_mul,Nat.one_mul]
    have := ih (fun x e => h x (.tail _ e))
    have := h a (.head _); omega

theorem map_bound (f : A → B) (l : List A) (k : Nat) (h : ∀ a ∈ l, sizeOf (f a) ≤ k) :
    sizeOf (l.map f) ≤ 1 + sizeOf l * (1+k) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.cons.sizeOf_spec,Nat.add_mul,Nat.one_mul]
    have := ih (fun x e => h x (.tail _ e))
    have := h a (.head _); omega

theorem Fast.each {f : A → List B} {g : A × B → C} (F : Fast f) (G : Fast g) :
    Fast (fun x => (f x).map (fun y => g (x,y))) := by
  obtain ⟨s,p,a,b,c⟩ := F
  obtain ⟨t,q,d,e,h⟩ := G
  have eq := e.sub (Bound.add (.add (.num 1) .var) b)
  refine ⟨_,_,.each a d,.add (.add (.num 1) b)
    (.mul b (.add (.add (.num 1) .var) eq)),fun x => ?_⟩
  let k := q (1+sizeOf x+p (sizeOf x))
  have l := c x
  have u (y) (i : y ∈ f x) : t (x,y) ≤ k ∧ sizeOf (g (x,y)) ≤ k := by
    have m := Nat.le_trans (Nat.le_of_lt (List.sizeOf_lt_of_mem i)) l.2
    have r : sizeOf (x,y) ≤ 1 + sizeOf x + p (sizeOf x) := by
      simp only [Prod.mk.sizeOf_spec]; omega
    exact ⟨Nat.le_trans (h _).1 (e.mono r),Nat.le_trans (h _).2 (e.mono r)⟩
  dsimp only
  constructor
  · apply Nat.add_le_add (Nat.add_le_add_left l.1 _)
    exact Nat.le_trans (sum_bound _ (1+sizeOf x+k) (fun y i =>
      Nat.add_le_add_left (u y i).1 _)) (Nat.mul_le_mul_right _ l.2)
  · refine Nat.le_trans (map_bound (fun y => g (x,y)) _ k (fun y i => (u y i).2)) ?_
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul l.2
      (Nat.add_le_add_right (Nat.le_add_right _ _) _))
end BitModel
