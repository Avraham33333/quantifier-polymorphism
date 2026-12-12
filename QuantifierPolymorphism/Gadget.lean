import QuantifierPolymorphism.Decision
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A B : Type}

def Proper : Word → Tree A → Prop
  | [], t => t.kids=[]
  | _::w, t => (t.kids.map Tree.val).Nodup ∧ ∀ u∈t.kids, Proper w u
def treeScope (t : Tree A) : Scope A
  | [], x => ∃ s∈t.kids, s.val=x
  | y::ys, x => ∃ s∈t.kids, s.val=y ∧ treeScope s ys x

theorem unique_child (ts : List (Tree A)) (h : (ts.map Tree.val).Nodup)
    {s u : Tree A} (a : s∈ts) (b : u∈ts) (e : s.val=u.val) : s=u := by
  induction ts with
  | nil => simp at a
  | cons v ts ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp a with rfl|aa <;> rcases List.mem_cons.mp b with rfl|bb
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨_,bb,e.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨_,aa,e⟩)).elim
    · exact ih h.2 aa bb

theorem covered {w : Word} {t : Tree A} (h : Proper w t) : Covers (treeScope t) w t := by
  induction w generalizing t with
  | nil => exact h
  | cons c w ih =>
    rw [Proper] at h
    rw [Covers]
    refine ⟨fun x => by rw [treeScope],fun s hs => ?_⟩
    have e : down (treeScope t) s.val=treeScope s := by
      funext p x; rw [down,treeScope]
      apply propext
      constructor
      · rintro ⟨u,hu,k,hx⟩; rwa [unique_child _ h.1 hu hs k] at hx
      · exact fun a => ⟨s,hs,rfl,a⟩
    rw [e]; exact ih (h.2 s hs)

def deadEnds : Word → Tree A → Nat
  | [], _ => 0
  | _::w, t => if t.kids.isEmpty then 1 else (t.kids.map (deadEnds w)).sum

theorem map_inj {f : A → B} (inj : ∀ x y, f x=f y → x=y)
    {l : List A} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro i; obtain ⟨y,j,e⟩ := List.mem_map.mp i; exact h.1 (inj y x e ▸ j)

namespace Gadget
inductive Label (A : Type) where
  | blank
  | star
  | edge (e : List A)
  | pt (u : A)
  deriving DecidableEq
open Tree Label
abbrev T (A : Type) := Tree (Label A)

def leaf (x : A) : T A := node (pt x) []
def forced (x : A) : T A := node (pt x) [leaf x]
def distinguished (k : Kind) (e : List A) : T A :=
  node (edge e) (if k=.second then [node blank (e.map leaf)] else e.map forced)
def direct (k : Kind) (x : A) : T A :=
  node (pt x) (if k=.third then [forced x,node blank []] else [forced x])
def edgeNode (k : Kind) (e : List A) : T A := node (edge e) (e.map (direct k))
def extra (k : Kind) : T A := node blank (if k=.second then [] else [node blank []])
def gadget (k : Kind) (F : List (List A)) : T A :=
  node blank (node star (extra k :: F.map (distinguished k)) :: F.map (edgeNode k))

def Well (F : List (List A)) :=
  F≠[] ∧ F.Nodup ∧ ∀ e∈F, e≠[] ∧ e.Nodup

theorem proper (k : Kind) (F : List (List A)) (h : Well F) :
    Proper (base k) (gadget k F) := by
  have l : (F.map (@edge A)).Nodup := map_inj (by simp) h.2.1
  have u (e) (he : e∈F) : (e.map (@pt A)).Nodup := map_inj (by simp) (h.2.2 e he).2
  cases k <;> simp [Proper,base,gadget,direct,edgeNode,forced,leaf,distinguished,extra,
    kids,val,List.map_map,Function.comp_def,List.nodup_cons,l,u] <;> exact u

def Splits (F : List (List A)) (P : A → Bool) :=
  (∀ e ∈ F, ∃ u∈e, P u=true) ∧ ¬∃ e∈F, ∀ u∈e, P u=true
theorem realizes (k : Kind) (F : List (List A)) (p : Label A → Bool) :
    separates (base k) (gadget k F) p=true ↔ Splits F (fun u => p (pt u)) := by
  cases k <;> simp [separates,test,mode,foldQ,base,gadget,direct,edgeNode,forced,leaf,
    distinguished,extra,kids,val,List.any_map,List.all_map,Function.comp_def,Splits,
    Classical.not_forall]
  all_goals
    intro h x i e
    obtain ⟨u,j,a⟩ := h x i; have := e u j; grind

theorem base_split (k : Kind) (F : List (List A)) :
    (∃ P, separates (base k) (gadget k F) P=true) ↔ ∃ p, Splits F p := by
  constructor
  · rintro ⟨P,h⟩; exact ⟨_,(realizes k F P).mp h⟩
  · rintro ⟨p,h⟩
    exact ⟨fun l => match l with | pt u => p u | _ => false,(realizes k F _).mpr h⟩

theorem sum_constant (l : List A) (n : Nat) :
    (l.map (fun _ => n)).sum=l.length*n := by
  induction l <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem zero_total (l : List A) (f : A → Nat) (h : ∀ a∈l, f a=0) :
    (l.map f).sum=0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    simp [h.1,ih h.2]

theorem one_dead (F : List (List A)) (h : Well F) :
    deadEnds (base .first) (gadget .first F)=1 := by
  simp [deadEnds,base,gadget,distinguished,extra,kids,edgeNode,direct,forced,leaf,
    List.map_map,Function.comp_def,sum_constant]

  have j (f : A → T A) :
      (F.map (fun x => if (x.map f).isEmpty then 1 else 0)).sum=0 := by
    apply zero_total; intro e i; have := (h.2.2 e i).1
    cases e <;> simp_all
  rw [j,j]

def input (F : List (List A)) := 1+F.length+(F.map List.length).sum
theorem linear (k : Kind) (F : List (List A)) :
    nodes (base k) (gadget k F) ≤ 6*input F := by
  cases k <;> simp [nodes,base,gadget,distinguished,extra,kids,edgeNode,direct,forced,
    leaf,List.map_map,Function.comp_def,sum_constant,input]
  all_goals induction F <;> simp only [List.length_cons,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,List.length_nil] at * <;> omega
end Gadget
end QP
