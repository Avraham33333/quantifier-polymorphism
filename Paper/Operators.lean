import Paper.Certified
namespace BitModel
open QP
set_option autoImplicit false
variable {A B X : Type} [SizeOf A] [SizeOf B] [SizeOf X]
theorem cat_bound (a b : List A) : sizeOf (a++b) ≤ sizeOf a + sizeOf b := by
  induction a <;> simp_all <;> omega
theorem join_bound (a : List (List A)) : sizeOf a.flatten ≤ sizeOf a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons s l ih => rw [List.flatten_cons]; have := cat_bound s l.flatten; simp only [List.cons.sizeOf_spec]; omega
theorem uniq_bound [DecidableEq A] (a : List A) : sizeOf (uniq a) ≤ sizeOf a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x a ih => rw [uniq]; split <;> simp only [List.cons.sizeOf_spec] <;> omega
theorem len_bound (a : List A) : a.length ≤ sizeOf a := by
  induction a <;> simp_all <;> omega
theorem range_bound (n : Nat) : sizeOf (List.range n) ≤ (n+1)*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := cat_bound (List.range n) [n]
    rw [List.range_succ]; simp [Nat.mul_add,Nat.add_mul] at *; omega
theorem bit_size (a : Bool) : sizeOf a = 1 := by cases a <;> rfl
theorem bit_length (a : Bits) : sizeOf a = 1 + 2*a.length := by
  induction a <;> simp_all <;> omega
theorem quote_len (a : Bits) : (quoteBits a).length = 1+2*a.length := by
  induction a <;> simp_all [quoteBits] <;> omega
theorem pack_len (l : List Bits) : (pack l).length = (l.map sizeOf).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [show pack (x::l)=quoteBits x++pack l by rfl,List.length_append,quote_len,ih]
                   simp [bit_length]
theorem pack_bound (l : List Bits) : (pack l).length ≤ sizeOf l := by
  rw [pack_len]; induction l <;> simp_all <;> omega
theorem fields_bound (l : Bits) : sizeOf (fields l) ≤ sizeOf l := by
  induction l using fields.induct with
  | case1 => decide
  | case2 => decide
  | case3 l h => simp [fields]; omega
  | case4 b l h _ => simp [fields,h]; omega
  | case5 b l x xs h u => rw [h] at u; simp [fields,h] at *; omega

namespace Fast
variable [Physical.Wire X] [Physical.Wire A] [Physical.Wire B]
theorem fst {f : X → A × B} (h : Fast f) : Fast (fun x => (f x).1) :=
  (Fast.op (@Atom.first A B) Physical.Real.fst .var (by rintro ⟨a,b⟩; simp <;> omega)).comp h
theorem snd {f : X → A × B} (h : Fast f) : Fast (fun x => (f x).2) :=
  (Fast.op (@Atom.second A B) Physical.Real.snd .var (by rintro ⟨a,b⟩; simp <;> omega)).comp h
theorem branch {p : X → Bool} {f g : X → A} (hp : Fast p) (hf : Fast f) (hg : Fast g) :
    Fast (fun x => if p x then f x else g x) :=
  (Fast.op (@Atom.cond A) Physical.Real.cond .var (by rintro ⟨b,u,v⟩;cases b <;> simp <;> omega)).comp (hp.pair (hf.pair hg))
theorem eq [DecidableEq A] {f g : X → A} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => decide (f x = g x)) :=
  (Fast.op (@Atom.eq A _) Physical.Real.eq (.num 1) (fun _ => Nat.le_of_eq (bit_size _))).comp (hf.pair hg)
theorem flip {f : X → Bool} (h : Fast f) : Fast (fun x => !f x) := by
  simpa using h.branch (const false) (const true)
theorem andB {f g : X → Bool} (hf : Fast f) (hg : Fast g) : Fast (fun x => f x && g x) := by
  have e : (fun x => f x && g x) = (fun x => if f x then g x else false) := by
    funext x; cases f x <;> rfl
  rw [e]; exact hf.branch hg (const false)
theorem orB {f g : X → Bool} (hf : Fast f) (hg : Fast g) : Fast (fun x => f x || g x) := by
  have e : (fun x => f x || g x) = (fun x => if f x then true else g x) := by
    funext x; cases f x <;> rfl
  rw [e]; exact hf.branch (const true) hg
theorem plus {f g : X → Nat} (hf : Fast f) (hg : Fast g) : Fast (fun x => f x+g x) :=
  (Fast.op .plus Physical.Real.plus .var (by rintro ⟨a,b⟩;simp <;> omega)).comp (hf.pair hg)
theorem minus {f g : X → Nat} (hf : Fast f) (hg : Fast g) : Fast (fun x => f x-g x) :=
  (Fast.op .minus Physical.Real.minus .var (by rintro ⟨a,b⟩;simp <;> omega)).comp (hf.pair hg)
theorem mul {f g : X → Nat} (hf : Fast f) (hg : Fast g) : Fast (fun x => f x*g x) :=
  (Fast.op .mul Physical.Real.mul (.mul .var .var) (by rintro ⟨a,b⟩;simp;apply Nat.mul_le_mul <;> omega)).comp (hf.pair hg)
theorem upto {f : X → Nat} (hf : Fast f) : Fast (fun x => List.range (f x)) :=
  (Fast.op .upto Physical.Real.upto (.mul (.add .var (.num 1)) (.add .var (.num 1))) range_bound).comp hf
theorem len {f : X → List A} (hf : Fast f) : Fast (fun x => (f x).length) :=
  (Fast.op (@Atom.size A) Physical.Real.length .var len_bound).comp hf
theorem cat {f g : X → List A} (hf : Fast f) (hg : Fast g) : Fast (fun x => f x++g x) :=
  (Fast.op (@Atom.cat A) Physical.Real.cat .var (by rintro ⟨a,b⟩;have := cat_bound a b;simp <;> omega)).comp (hf.pair hg)
theorem join {f : X → List (List A)} (hf : Fast f) : Fast (fun x => (f x).flatten) :=
  (Fast.op (@Atom.join A) Physical.Real.join .var join_bound).comp hf
theorem push {f : X → A} {g : X → List A} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x::g x) :=
  (Fast.op (@Atom.push A) Physical.Real.push .var (by rintro ⟨a,b⟩;simp)).comp (hf.pair hg)
theorem one {f : X → A} (hf : Fast f) : Fast (fun x => [f x]) := hf.push (const [])
theorem tail {f : X → List A} (hf : Fast f) : Fast (fun x => (f x).tail) :=
  (Fast.op (@Atom.tail A) Physical.Real.tail .var (by intro l;cases l <;>simp <;>omega)).comp hf
theorem get {f : X → List A} {i : X → Nat} {d : X → A} (hf : Fast f) (hi : Fast i) (hd : Fast d) :
    Fast (fun x => (f x).getD (i x) (d x)) := by
  refine (Fast.op (@Atom.get A) Physical.Real.get .var ?_).comp (hf.pair (hi.pair hd))
  rintro ⟨l,n,v⟩
  by_cases h : n < l.length
  · have := List.sizeOf_lt_of_mem (List.getElem_mem h)
    simp only [List.getD,List.getElem?_eq_getElem h,Option.getD_some,Prod.mk.sizeOf_spec] <;> omega
  · simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt h),Option.getD_none,Prod.mk.sizeOf_spec] <;> omega
theorem nub [DecidableEq A] {f : X → List A} (hf : Fast f) : Fast (fun x => uniq (f x)) :=
  (Fast.op (@Atom.nub A _) Physical.Real.nub .var uniq_bound).comp hf
theorem encode {f : X → List Bits} (hf : Fast f) : Fast (fun x => pack (f x)) :=
  (Fast.op .pack Physical.Real.encode (.add (.num 1) (.mul (.num 2) .var)) (by intro l;rw [bit_length];have := pack_bound l;omega)).comp hf
theorem splitBits {f : X → Bits} (hf : Fast f) : Fast (fun x => fields (f x)) :=
  (Fast.op .fields Physical.Real.splitBits .var fields_bound).comp hf
theorem mk {f : X → A} {g : X → List (Tree A)} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => Tree.node (f x) (g x)) :=
  (Fast.op (@Atom.mk A) Physical.Real.node .var (by rintro ⟨a,b⟩;simp)).comp (hf.pair hg)
theorem val {f : X → Tree A} (hf : Fast f) : Fast (fun x => (f x).val) :=
  (Fast.op (@Atom.val A) Physical.Real.val .var (by rintro ⟨a,b⟩;simp [Tree.val] <;> omega)).comp hf
theorem kids {f : X → Tree A} (hf : Fast f) : Fast (fun x => (f x).kids) :=
  (Fast.op (@Atom.kids A) Physical.Real.kids .var (by rintro ⟨a,b⟩;simp [Tree.kids] <;> omega)).comp hf

theorem map {f : X → List A} {g : X → A → B} (hf : Fast f)
    (hg : Fast (fun z : X × A => g z.1 z.2)) : Fast (fun x => (f x).map (g x)) :=
  hf.each hg
theorem bind {f : X → List A} {g : X → A → List B} (hf : Fast f)
    (hg : Fast (fun z : X × A => g z.1 z.2)) : Fast (fun x => (f x).flatMap (g x)) := by
  simpa only [List.flatMap_def] using (hf.map (g:=g) hg).join

theorem liftMap {f : X → List A} {g : A → B} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => (f x).map g) := hf.each (hg.comp input.snd)

theorem truth {f : X → List Bool} (hf : Fast f) : Fast (fun x => (f x).all id) := by
  have e : (fun x => (f x).all id) = (fun x => decide (uniq (f x) = if (f x).length = 0 then [] else [true])) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    generalize f x = l
    have u := unique l
    have v : ∀ s : List Bool, s.Nodup → (∀ a∈s, a=true) → s=[] ∨ s=[true] := by
      rintro (_|⟨a,(_|⟨b,t⟩)⟩) h g
      · exact .inl rfl
      · simp_all
      · have := g a (.head _);have := g b (.tail _ (.head _));simp_all
    rw [List.all_eq_true,decide_eq_true_eq];simp only [id_eq]
    cases l with
    | nil => simp [uniq]
    | cons a l =>
      simp only [List.length_cons,Nat.add_one_ne_zero,ite_false]
      constructor
      · intro h
        rcases v _ u (by simpa using h) with q|q
        · have hh : a ∈ uniq (a::l) := by simp
          rw [q] at hh;cases hh
        · exact q
      · intro e a h
        have z := (in_uniq _ _).mpr h;rw [e] at z;simpa using z
  rw [e]
  apply Fast.eq hf.nub
  simpa using (hf.len.eq (const 0)).branch (const ([] : List Bool)) (const [true])
end Fast
end BitModel

namespace BitModel.Fast
variable {X A : Type} [SizeOf X] [SizeOf A] [Physical.Wire X] [Physical.Wire A]
theorem all {f : X → List A} {g : X → A → Bool} (hf : Fast f)
    (hg : Fast (fun z : X × A => g z.1 z.2)) : Fast (fun x => (f x).all (g x)) := by
  simpa only [List.all_map,Function.id_comp] using (hf.map (g:=g) hg).truth
theorem any {f : X → List A} {g : X → A → Bool} (hf : Fast f)
    (hg : Fast (fun z : X × A => g z.1 z.2)) : Fast (fun x => (f x).any (g x)) := by
  simpa only [List.any_eq_not_all_not] using (hf.all (g:=fun x y => !g x y) hg.flip).flip
theorem mem [DecidableEq A] {f : X → List A} {g : X → A} (hf : Fast f)
    (hg : Fast g) : Fast (fun x => decide (g x ∈ f x)) := by
  have h := hf.any (g:=fun x y => decide (y=g x)) (input.snd.eq (hg.comp input.fst))
  have e : (fun x => (f x).any (fun y => decide (y=g x))) = (fun x => decide (g x∈f x)) := by
    funext x;apply Bool.eq_iff_iff.mpr;simp
  exact e ▸ h
end BitModel.Fast
