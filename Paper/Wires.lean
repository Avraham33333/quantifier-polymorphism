import Paper.Fields
namespace Physical
open BitModel
open QP hiding Bits
set_option autoImplicit false
class Wire (A : Type) where
  write : A → Bits
  faithful : ∀ x y, write x=write y → x=y
def wire {A : Type} [Wire A] (x : A) := Wire.write x
variable {A B C X : Type} [Wire A] [Wire B] [Wire C] [Wire X]
@[simp] theorem inject {x y : A} : wire x=wire y ↔ x=y := ⟨Wire.faithful _ _,congrArg _⟩

instance boolWire : Wire Bool := ⟨fun b => [b],by simp⟩
def unary (i : Nat) : Bits := List.replicate i false
theorem un_len (i : Nat) : (unary i).length=i := by simp [unary]
instance natWire : Wire Nat := ⟨unary,by
  intro x y h;have := congrArg List.length h;simpa [un_len] using this⟩
instance pairWire : Wire (A × B) := ⟨fun p => frame (wire p.1) (wire p.2),by
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  have := frame_inj h
  simp_all⟩
omit [Wire A] [Wire B] in
theorem map_inject {f : A → B} (h : ∀ x y, f x=f y → x=y) (l r : List A)
    (e : l.map f=r.map f) : l=r := by
  induction l generalizing r with
  | nil => simpa using e.symm
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      simp only [List.map_cons,List.cons.injEq] at e
      rw [h a b e.1,ih _ e.2]
def listWire (l : List A) := pack (l.map wire)
instance listW : Wire (List A) := ⟨listWire,by
  intro l r e;exact map_inject (fun _ _ h => inject.mp h) _ _ (pack_inj.mp e)⟩
@[simp] theorem wire_nil : wire ([] : List A)=[] := rfl
theorem wire_cons (x : A) (l : List A) : wire (x::l)=frame (wire x) (wire l) := rfl
theorem wire_append (x y : List A) : wire (x++y)=wire x ++ wire y := by
  induction x <;> simp_all [wire_cons,frame]
theorem wire_pair (x : A) (y : B) : wire (x,y)=frame (wire x) (wire y) := rfl

def treeWire : Tree A → Bits
  | .node a l => frame (wire a) (pack (l.map treeWire))
theorem tree_inj (t u : Tree A) (e : treeWire t=treeWire u) : t=u := by
  match t,u with
  | .node a l,.node b r =>
    rw [treeWire,treeWire] at e
    obtain ⟨j,oldk⟩ := frame_inj e
    have satisfy : ∀ t∈l, ∀ u, treeWire t=treeWire u → t=u := by
      intro t ht u q
      exact tree_inj t u q
    have aux (k : l.map treeWire=r.map treeWire)
        (ok : ∀ t∈l, ∀ u, treeWire t=treeWire u → t=u) : l=r := by
      clear e oldk satisfy
      induction l generalizing r with
      | nil => simpa using k.symm
      | cons x l ih =>
        cases r with
        | nil => contradiction
        | cons y r =>
          simp only [List.map_cons,List.cons.injEq] at k
          rw [ok x (.head _) y k.1, ih r k.2 (fun a h => ok a (.tail _ h))]
    rw [inject.mp j,aux (pack_inj.mp oldk) satisfy]
termination_by t
decreasing_by
  have := List.sizeOf_lt_of_mem ht
  simp only [Tree.node.sizeOf_spec];omega
instance treeW : Wire (Tree A) := ⟨treeWire,tree_inj⟩
theorem tree_view (t : Tree A) : wire t=frame (wire t.val) (wire t.kids) := by
  cases t with
  | node a l => change treeWire _ = _;rw [treeWire];rfl

open Gadget.Label
def labelWire : Gadget.Label A → Bits
  | blank => frame (unary 0) []
  | star => frame (unary 1) []
  | edge l => frame (unary 2) (wire l)
  | pt a => frame (unary 3) (wire a)
instance labelW : Wire (Gadget.Label A) := ⟨labelWire,by
  intro a b h
  cases a <;> cases b <;> try rfl
  all_goals unfold labelWire at h <;>
    obtain ⟨x,y⟩ := frame_inj h <;> first | contradiction | rfl | rw [inject.mp y]⟩

def Real (f : A → B) := Poly wire (fun x => wire (f x))
namespace Real
theorem input : Real (fun x : A => x) := Poly.input
theorem const (y : B) : Real (fun _ : A => y) := Poly.const _
theorem comp {f : A → B} {g : B → C} (G : Real g) (F : Real f) :
    Real (fun x => g (f x)) := Poly.thenP F (Poly.re G f)
theorem pair {f : A → B} {g : A → C} (F : Real f) (G : Real g) :
    Real (fun x => (f x,g x)) := Poly.pair F G
theorem fst : Real (@Prod.fst A B) :=
  Poly.first (v:=fun p : A × B => wire p.1) (w:=fun p => wire p.2) Poly.input
theorem snd : Real (@Prod.snd A B) :=
  Poly.rest (v:=fun p : A × B => wire p.1) (w:=fun p => wire p.2) Poly.input
theorem cond : Real (fun p : Bool × A × A => if p.1 then p.2.1 else p.2.2) := by
  have h : Poly wire (fun p : Bool × A × A => [p.1]) := fst
  exact (h.casesOf (v:=fun p : Bool × A × A => wire p.2.1) (w:=fun p => wire p.2.2)
    (fst (A:=A) (B:=A) |>.comp (snd (A:=Bool))) (snd (A:=A) (B:=A) |>.comp (snd (A:=Bool)))).replace (by intro p;split <;> simp_all)
theorem eq [DecidableEq A] : Real (fun p : A × A => decide (p.1=p.2)) := by
  have h : Poly wire (fun p : A × A => [decide (wire p.1=wire p.2)]) :=
    Poly.eq (X:=A × A) (v:=fun p => wire p.1) (w:=fun p => wire p.2) fst snd
  exact h.replace (by intro p;simp; rfl)
theorem node : Real (fun p : A × List (Tree A) => Tree.node p.1 p.2) :=
  Poly.input.replace (fun p => by rw [tree_view];rfl)
theorem val : Real (@Tree.val A) :=
  Poly.first (w:=fun p : Tree A => wire p.kids) (Poly.input.replace tree_view)
theorem kids : Real (@Tree.kids A) :=
  Poly.rest (v:=fun p : Tree A => wire p.val) (Poly.input.replace tree_view)
theorem cat : Real (fun p : List A × List A => p.1++p.2) :=
  (Poly.cat (X:=List A × List A) (v:=fun p => wire p.1) (w:=fun p => wire p.2) fst snd).replace
    (fun _ => (wire_append _ _).symm)
theorem push : Real (fun p : A × List A => p.1::p.2) := Poly.input
theorem each {f : X → List A} {g : X × A → B} (F : Real f) (G : Real g) :
    Real (fun x => (f x).map (fun y => g (x,y))) := by
  have s : Poly wire (fun x => Poly.elems wire (f x)) := F
  refine (s.traverse (fun x y => quoteBits (wire (g (x,y)))) (Poly.quote G)).replace ?_
  intro x
  change _ = pack (List.map wire _)
  simp [pack,List.flatMap_map,List.map_map,Function.comp_def]
theorem length : Real (@List.length A) := by
  have s : Poly wire (fun x : List A => Poly.elems wire x) := .input
  refine (s.traverse (fun _ _ => [false]) (.const _)).replace ?_
  intro l
  change _ = unary l.length
  induction l <;>simp_all [unary,List.replicate_succ]
theorem join : Real (@List.flatten A) := by
  have s : Poly wire (fun x : List (List A) => Poly.elems wire x) := .input
  refine (s.traverse (fun _ y => wire y) snd).replace ?_
  intro l;induction l <;>simp_all [wire_append]
end Real
end Physical
