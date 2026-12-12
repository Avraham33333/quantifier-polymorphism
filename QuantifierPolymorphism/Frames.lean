import QuantifierPolymorphism.Definable
import QuantifierPolymorphism.Reduction
namespace QP
open Tag Stage
set_option autoImplicit false
set_option grind.warning false
variable {A B : Type}

theorem fin_enum (n : Nat) : Enumerated (Fin n) := by
  refine ⟨List.finRange n,fun i => ?_⟩
  exact List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩
theorem prod_enum (ha : Enumerated A) (hb : Enumerated B) : Enumerated (A × B) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨u.flatMap (fun x => v.map (Prod.mk x)),?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,hu x,List.mem_map_of_mem (hv y)⟩

abbrev World (ls : List Stage) (A : Type) := Fin (ls.length+1) × State A
def origin (ls : List Stage) (o : A) : World ls A := (⟨0,by omega⟩,root,o)
def frame (ls : List Stage) (F : Rel A) : Rel (World ls A) :=
  fun x y => y.1.val=x.1.val+1 ∧ ∃ l, ls[x.1.val]?=some l ∧ step F l x.2 y.2

theorem frame_enum (ls : List Stage) (n : Nat) : Enumerated (World ls (Fin n)) := by
  refine prod_enum (fin_enum _) (prod_enum ?_ (fin_enum _))
  refine ⟨[root,star,edge,hEdge,extra,vertex,copy,delay,dead,out],?_⟩
  intro t; cases t <;> simp

theorem unroll (ls : List Stage) (F : Rel A) (P : World ls A → Prop) (b : Bool)
    (w : Word) (i : Fin (ls.length+1)) (x : State A) (h : i.val+w.length=ls.length) :
    modal (frame ls F) w b (i,x) P ↔
      play (step F) (ls.drop i.val) w b x (fun y => P (⟨ls.length,by omega⟩,y)) := by
  induction w generalizing i x with
  | nil =>
    simp at h
    have e : i=⟨ls.length,by omega⟩ := Fin.ext h
    rw [e]
    simp [play]
  | cons c w ih =>
    simp only [List.length_cons] at h
    let j : Fin (ls.length+1) := ⟨i.val+1,by omega⟩
    have hj : j.val+w.length=ls.length := by dsimp [j]; omega
    have e : ls.drop i.val = ls[i.val]'(by omega)::ls.drop j.val := by
      rw [List.drop_eq_getElem_cons (by omega)]
    rw [mcons,e,play]
    have eqv (k : Fin (ls.length+1)) (z : State A) :
        frame ls F (i,x) (k,z) ↔ k=j ∧ step F ls[i.val] x z := by
      simp [frame,List.getElem?_eq_getElem (show i.val < ls.length by omega),j,Fin.ext_iff]
    cases mode b c <;> simp [quant,Prod.forall,Prod.exists,eqv,and_imp,and_assoc,ih j _ hj]
    constructor
    · exact fun k a b => (ih j _ hj).mp ∘ k j a b rfl
    · rintro k a s t rfl he; exact (ih j _ hj).mpr (k s t he)

theorem frame_gap (ls : List Stage) (F : Rel A) (o : A) (w : Word) (n : ls.length=w.length) :
    (¬ Valid (frame ls F) w (origin ls o)) ↔ ∃ P, Fits (step F) ls w (root,o) P := by
  simp only [Valid,Classical.not_not]
  have hh (P : World ls A → Prop) (b : Bool) := unroll ls F P b w ⟨0,by omega⟩
    (root,o) (by simp [n])
  simp only [List.drop_zero] at hh
  constructor
  · rintro ⟨P,a,b⟩
    exact ⟨_,(hh P true).mp a,mt (hh P false).mpr b⟩
  · rintro ⟨P,a,b⟩
    exact ⟨fun z => P z.2,(hh _ true).mpr a,mt (hh _ false).mp b⟩

namespace Ring
variable {n : Nat}
def zero (h : 0<n) : Fin n := ⟨0,h⟩
def next (x : Fin n) : Fin n :=
  if h : x.val+1<n then ⟨x.val+1,h⟩ else ⟨0,by omega⟩
def incidence (e u : Fin n) := u=e ∨ u=next e
theorem inc_eq (e u : Fin n) : incidence e u ↔
    u.val=e.val ∨ u.val=e.val+1 ∨ e.val+1=n ∧ u.val=0 := by
  unfold incidence next; split <;> simp only [Fin.ext_iff] <;> omega
theorem colors (p : Fin n → Prop) : Split incidence p ↔
    ∀ i, p (next i) ↔ ¬p i := by
  constructor
  · rintro ⟨h,k⟩ i
    obtain ⟨u,e,a⟩ := h i
    have : ¬(p i ∧ p (next i)) := by
      rintro ⟨b,c⟩; apply k; refine ⟨i,?_⟩; rintro u (rfl|rfl) <;> assumption
    rcases e with rfl|rfl <;> grind
  · intro h
    constructor
    · intro e
      by_cases he : p e
      · exact ⟨e,.inl rfl,he⟩
      · exact ⟨_,.inr rfl,(h e).mpr he⟩
    · rintro ⟨e,k⟩
      exact (h e).mp (k _ (.inr rfl)) (k _ (.inl rfl))

theorem parity (hn : 0<n) : (∃ p : Fin n → Prop, Split incidence p) ↔ n%2=0 := by
  constructor
  · rintro ⟨p,h⟩
    have c := (colors p).mp h
    have alt : ∀ i (hi : i<n), (p ⟨i,hi⟩ ↔ p (zero hn)) ↔ i%2=0 := by
      intro i
      induction i with
      | zero => simp [zero]
      | succ i ih =>
        intro hi
        have h0 : i<n := by omega
        have a := c ⟨i,h0⟩
        simp only [next,dite_eq_left hi] at a
        have b := ih h0
        have : (i+1)%2=0 ↔ ¬i%2=0 := by omega
        grind
    have hl : n-1<n := by omega
    have e := c ⟨n-1,hl⟩
    have k : ¬ n-1+1<n := by omega
    simp only [next,dite_eq_right k] at e
    have b := alt (n-1) hl
    unfold zero at b
    have : ¬(n-1)%2=0 := by grind
    omega
  · intro h
    refine ⟨fun i => i.val%2=0,(colors _).mpr ?_⟩
    intro i; have : i.val<n := i.isLt; unfold next; split <;> simp <;> omega
end Ring
end QP
