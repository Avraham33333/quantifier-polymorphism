import Paper.Guards
/- Deletion at any depth. Absence concerns the actual free variables
of Mathlib formulas. No hypothesis about the values of later guards
or the target is required. All indices are zero based. -/
namespace Deletion
open FirstOrder Language QP GuardLanguage
set_option autoImplicit false
noncomputable section
variable {A : Type} {L : Language.{0,0}} [L.Structure A]

def unused {n : Nat} (j : Nat) (f : L.Formula (Fin (n+1))) :=
  j ≤ n ∧ ∀ i ∈ f.freeVarFinset, i.val ≠ j

def cut {n : Nat} (j : Nat) (f : L.Formula (Fin (n+1))) (h : unused j f) :
    L.Formula (Fin n) :=
  f.restrictFreeVar fun i =>
    ⟨if i.val.val < j then i.val.val else i.val.val - 1,by
      have := h.2 i.val i.property
      have hj := h.1
      have := i.val.isLt
      split <;> omega⟩

theorem values {n : Nat} (a b : List A) (x d : A) (f : L.Formula (Fin (n+1)))
    (h : unused a.length f) :
    (cut a.length f h).Realize (fun i => (a++b).getD i.val d) ↔
    f.Realize (fun i => (a++x::b).getD i.val d) := by
  apply BoundedFormula.realize_restrictFreeVar
  intro i
  change (a++b).getD (if i.val.val < a.length then i.val.val else i.val.val - 1) d =
    (a++x::b).getD i.val.val d
  split
  · rename_i l
    rw [List.getD_eq_getElem _ _ (by simp; omega),List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left l,List.getElem_append_left l]
  · rename_i l
    have u := h.2 i.val i.property
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),
      show i.val.val - a.length = (i.val.val-1-a.length)+1 by omega]
    rfl

-- The fallback formula is only for out-of-scope arities. No condition
-- is imposed on the infinitely many guard slots after the finite word.
def remove (g : Guards L) (j : Nat) : Guards L := fun n => by
  classical
  exact if n < j then g n else if h : unused j (g (n+1)) then cut j _ h else ⊥

def body {n : Nat} (f : L.Formula (Fin n)) (d : A) : Target A :=
  fun p => f.Realize fun i => p.getD i.val d

def after (p : List A) (P : Target A) : Target A := fun q => P (p++q)

theorem cut_guard (g : Guards L) (a b : List A) (x y : A)
    (h : unused a.length (g ((a++b).length+1))) :
    scope (remove g a.length) (a++b) [] y ↔ scope g (a++x::b) [] y := by
  simp only [scope,List.append_nil]
  unfold applied
  have eq : (a++x::b).length=(a++b).length+1 := by simp; omega
  rw [eq,remove,ite_eq_right (by simp),dite_eq_left h]
  exact values a b x y _ _

theorem compare_tail (q : List Bool) (g g' : Guards L) (p p' : List A)
    (P Q : Target A)
    (cells : ∀ b : List A, b.length < q.length → ∀ y,
       scope g (p++b) [] y ↔ scope g' (p'++b) [] y)
    (last : ∀ b : List A, b.length=q.length → (P (p++b) ↔ Q (p'++b))) :
    Phi (scope g p) q (after p P) ↔ Phi (scope g' p') q (after p' Q) := by
  induction q generalizing p p' with
  | nil => simpa [Phi,after] using last [] rfl
  | cons u q ih =>
    have cell : scope g p [] = scope g' p' [] := by
      funext y; apply propext; simpa using cells [] (by simp) y
    rw [Phi,Phi,cell]
    apply quant_congr
    intro x _
    rw [bindScope,bindScope]
    have shift (p : List A) (P : Target A) : tailP (after p P) x = after (p++[x]) P := by
      funext b; simp [tailP,after]
    rw [shift,shift]
    exact ih _ _ (fun b e y => by simpa using cells (x::b) (by simpa using e) y)
      (fun b e => by simpa using last (x::b) (by simpa using e))

theorem through_prefix (l : List Bool) (g g' : Guards L) (a : List A)
    (q q' : List Bool) (P Q : Target A)
    (same : ∀ n, n < a.length+l.length → g n = g' n)
    (finish : ∀ p : List A, p.length = a.length+l.length → Legal (scope g []) p →
      (Phi (scope g p) q (after p P) ↔ Phi (scope g' p) q' (after p Q)))
    (ok : Legal (scope g []) a) :
    Phi (scope g a) (l++q) (after a P) ↔ Phi (scope g' a) (l++q') (after a Q) := by
  induction l generalizing a with
  | nil => exact finish a (by simp) ok
  | cons u l ih =>
    have cell : scope g' a [] = scope g a [] := by
      funext x; unfold scope; rw [List.append_nil]; unfold applied; rw [same a.length (by simp)]
    simp only [List.cons_append,Phi,cell]
    apply quant_congr
    intro x hx
    have more (s t : List A) (k : Legal (scope g s) t) (v : scope g (s++t) [] x) :
        Legal (scope g s) (t++[x]) := by
      induction t generalizing s with
      | nil => exact ⟨by simpa using v,trivial⟩
      | cons y t it =>
        simp only [List.cons_append,Legal,bindScope] at k ⊢
        exact ⟨k.1,it _ k.2 (by simpa using v)⟩
    have shift (P : Target A) : tailP (after a P) x = after (a++[x]) P := by
      funext b; simp [tailP,after]
    rw [bindScope,bindScope,shift,shift]
    have z : (a++[x]).length+l.length=a.length+(u::l).length := by simp; omega
    exact ih _ (by rwa [z]) (by rwa [z]) (more [] a ok (by simpa using hx))

theorem at_prefix (g : Guards L) (a : List A) (x : A) :
    scope g [] a x ↔ scope g a [] x := by simp [scope]

theorem delete_unused [Nonempty A] (g : Guards L) (l r : List Bool) (u : Bool)
    (f : L.Formula (Fin (l.length+r.length+1)))
    (serial : Ser (scope (A:=A) g []) l.length)
    (later : ∀ n, l.length ≤ n → n < l.length+r.length → unused l.length (g (n+1)))
    (absent : unused l.length f) :
    Phi (scope g []) (l++u::r) (body f (Classical.arbitrary A)) ↔
    Phi (scope (remove g l.length) []) (l++r)
      (body (cut l.length f absent) (Classical.arbitrary A)) := by
  let d := Classical.arbitrary A
  let Q := body (cut l.length f absent) d
  apply through_prefix l g (remove g l.length) [] (u::r) r (body f d) Q _ _ (by trivial)
  · intro n h; simp [remove,show n<l.length by simpa using h]
  · intro a ha legal
    simp only [List.length_nil,Nat.zero_add] at ha
    obtain ⟨z,hz⟩ := serial a ha legal
    have hz' := (at_prefix _ _ _).mp hz
    rw [Phi]
    have eq (x : A) :
        Phi (down (scope g a) x) r (tailP (after a (body f d)) x) ↔
        Phi (scope (remove g l.length) a) r (after a Q) := by
      rw [bindScope,show tailP (after a (body f d)) x = after (a++[x]) (body f d) by
        funext b; simp [tailP,after] ]
      apply Iff.symm
      apply compare_tail
      · intro b hb y
        rw [← ha,List.append_assoc,List.singleton_append]
        apply cut_guard
        rw [ha]
        exact later _ (by simp [ha]) (by simp [ha]; omega)
      · intro b _
        rw [List.append_assoc,List.singleton_append]
        have h : unused a.length f := by rw [ha]; exact absent
        have e : cut l.length f absent = cut a.length f h := by congr 1; exact ha.symm
        unfold Q
        rw [e]
        exact values a b x d f h
    cases u
    · exact ⟨fun ⟨x,_,v⟩ => (eq x).mp v,fun v => ⟨z,hz',(eq z).mpr v⟩⟩
    · exact ⟨fun v => (eq z).mp (v z hz'),fun v x _ => (eq x).mpr v⟩
end
end Deletion
