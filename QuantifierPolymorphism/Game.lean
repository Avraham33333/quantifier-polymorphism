import QuantifierPolymorphism.Frames
/-! A back-and-forth argument with two fixed landmarks. The endpoint n
is a sentinel, not a selectable vertex. -/
namespace QP.Game
set_option autoImplicit false
set_option grind.warning false
variable {n m t : Nat}
def Close (t a b c d : Nat) :=
  (a+t ≤ c ∧ b+t ≤ d) ∨ (c+t ≤ a ∧ d+t ≤ b) ∨ a+d=b+c
structure Good (n m t : Nat) (H : Rel Nat) : Prop where
  zero : H 0 0
  last : H n m
  ok : ∀ {a b c d}, H a b → H c d → Close t a b c d

variable {H : Rel Nat}
theorem Good.flip (h : Good n m t H) : Good m n t (fun a b => H b a) := by
  refine ⟨h.zero,h.last,?_⟩
  intro a b c d i j
  have := h.ok i j; unfold Close at *; omega

theorem largest (p : Nat → Prop) (k : Nat) (h : p 0) :
    ∃ j, j ≤ k ∧ p j ∧ ∀ i, i ≤ k → p i → i ≤ j := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,h,fun _ e _ => e⟩
  | succ k ih =>
    by_cases a : p (k+1)
    · exact ⟨_,Nat.le_refl _,a,fun _ e _ => e⟩
    obtain ⟨j,hj,pj,l⟩ := ih
    refine ⟨j,by omega,pj,fun i hi pi => l i ?_ pi⟩
    have : i≠k+1 := by rintro rfl; exact a pi
    omega

theorem reply (h : Good n m (2*t) H) (ht : 0<t) (x : Fin n) :
    ∃ y : Fin m, ∀ a b, H a b → Close t x.val y.val a b := by
  by_cases near : ∃ a b, H a b ∧ a<x.val+t ∧ x.val<a+t
  · obtain ⟨a,b,i,l,r⟩ := near
    have z := h.ok h.zero i
    have e := h.ok h.last i
    unfold Close at z e
    refine ⟨⟨x.val+b-a,by omega⟩,?_⟩
    intro c d j
    have f := h.ok i j
    unfold Close at f ⊢; dsimp; omega
  · have far (a b) (i : H a b) : a+t ≤ x.val ∨ x.val+t ≤ a := by
      apply Classical.byContradiction; intro bad
      exact near ⟨a,b,i,by omega,by omega⟩
    have pos := far 0 0 h.zero
    obtain ⟨a,ha,⟨b,hb⟩,maxi⟩ :=
      largest (fun a => ∃ b, H a b) (x.val-t) ⟨0,h.zero⟩
    have e := h.ok hb h.last
    have last := far n m h.last
    unfold Close at e
    refine ⟨⟨b+t,by omega⟩,?_⟩
    intro c d j
    have f := h.ok hb j
    have k := far c d j
    have l : c ≤ x.val-t → c ≤ a := fun u => maxi c u ⟨d,j⟩
    unfold Close at f ⊢; dsimp; omega

theorem extend (h : Good n m (2*t) H) (ht : 0<t) (x : Fin n) :
    ∃ (y : Fin m) (K : Rel Nat), Good n m t K ∧ K x.val y.val ∧ ∀ a b, H a b → K a b := by
  obtain ⟨y,hxy⟩ := reply h ht x
  refine ⟨y,fun a b => H a b ∨ a=x.val ∧ b=y.val,
    ⟨.inl h.zero,.inl h.last,?_⟩,.inr ⟨rfl,rfl⟩,fun _ _ => Or.inl⟩
  rintro a b c d (i|⟨rfl,rfl⟩) (j|⟨rfl,rfl⟩)
  · have := h.ok i j; unfold Close at *; omega
  · have := hxy _ _ i; unfold Close at *; omega
  · exact hxy _ _ j
  · unfold Close; omega

open Ring Tag
variable {ls : List Stage}
abbrev V (ls : List Stage) (n : Nat) := World ls (Fin n)
def Pair (H : Rel Nat) (x : V ls n) (y : V ls m) :=
  x.1=y.1 ∧ x.2.1=y.2.1 ∧ H x.2.2.val y.2.2.val

theorem atoms (h : Good n m t H) (ht : 2 ≤ t) (a c : Fin n) (b d : Fin m)
    (i : H a.val b.val) (j : H c.val d.val) :
    (a=c ↔ b=d) ∧ (incidence a c ↔ incidence b d) := by
  have z := h.ok j h.zero
  have e := h.ok i h.last
  have f := h.ok i j
  rw [inc_eq,inc_eq,Fin.ext_iff,Fin.ext_iff]
  unfold Close at *; omega

theorem layer (l : Stage) (s u : Tag) (a c : Fin n) (b d : Fin m)
    (e : a=c ↔ b=d) (f : incidence a c ↔ incidence b d) :
    step incidence l (s,a) (u,c) ↔ step incidence l (s,b) (u,d) := by
  have ee : c=a ↔ d=b := by rw [eq_comm,e,eq_comm]
  cases l with
  | mid k => cases k <;> cases s <;> simp [step,f,ee]
  | _ => cases s <;> simp [step,f,ee]

theorem transfer (h : Good n m t H) (ht : 2 ≤ t) {x u : V ls n} {y v : V ls m}
    (i : Pair H x y) (j : Pair H u v) :
    (x=u ↔ y=v) ∧ (frame ls incidence x u ↔ frame ls incidence y v) := by
  rcases x with ⟨l,s,a⟩; rcases u with ⟨k,r,c⟩
  rcases y with ⟨l',s',b⟩; rcases v with ⟨k',r',d⟩
  simp only [Pair] at i j
  rcases i with ⟨rfl,rfl,i⟩; rcases j with ⟨rfl,rfl,j⟩
  obtain ⟨e,f⟩ := atoms h ht a c b d i j
  simp [frame,e,layer _ s r a c b d e f]

def size : Sentence → Nat
  | .eq _ _ | .rel _ _ _ => 0
  | .neg f => size f
  | .and f g => max (size f) (size g)
  | .ex f => 1+size f
def scale (k : Nat) := 2*2^k
theorem stepScale (k : Nat) : scale (k+1) = 2*scale k := by
  unfold scale; rw [Nat.pow_succ]; omega
theorem large (k : Nat) : 2 ≤ scale k := by
  have := Nat.two_pow_pos k; unfold scale; omega

theorem matchVar {a : Nat → V ls n} {b : Nat → V ls m}
    (h : Good n m (2*t) H) (ht : 0<t) (ha : ∀ i, Pair H (a i) (b i))
    (x : V ls n) :
    ∃ (y : V ls m) (K : Rel Nat), Good n m t K ∧
      ∀ i, Pair K (push a x i) (push b y i) := by
  obtain ⟨y,K,g,r,inc⟩ := extend h ht x.2.2
  refine ⟨(x.1,x.2.1,y),K,g,?_⟩
  rintro (_|i)
  · exact ⟨rfl,rfl,r⟩
  · exact ⟨(ha i).1,(ha i).2.1,inc _ _ (ha i).2.2⟩

theorem compareFO (hn : 0<n) (hm : 0<m) (f : Sentence) (k : Nat)
    (a : Nat → V ls n) (b : Nat → V ls m)
    (h : Good n m (scale k) H) (hk : size f ≤ k) (ha : ∀ i, Pair H (a i) (b i)) :
    models (frame ls incidence) (origin ls (zero hn)) f a ↔
    models (frame ls incidence) (origin ls (zero hm)) f b := by
  unfold models
  induction f generalizing k a b H with
  | eq s u | rel _ s u =>
    have he (z : Term) : Pair H (z.val (origin ls (zero hn)) a)
        (z.val (origin ls (zero hm)) b) := by
      cases z
      · apply ha
      · exact ⟨rfl,rfl,h.zero⟩
    first | exact (transfer h (large k) (he s) (he u)).1
          | exact (transfer h (large k) (he s) (he u)).2
  | neg f ih => exact not_congr (ih k a b h hk ha)
  | and f g ih ig =>
    simp [size] at hk
    exact and_congr (ih k a b h (by omega) ha) (ig k a b h (by omega) ha)
  | ex f ih =>
    cases k with
    | zero => simp [size] at hk
    | succ k =>
      rw [stepScale] at h
      have hl := large k
      have le : size f ≤ k := by simp [size] at hk; omega
      simp only [FO.eval,true_and]
      constructor
      · rintro ⟨x,hx⟩
        obtain ⟨y,K,g,p⟩ := matchVar h (by omega) ha x
        exact ⟨y,(ih k _ _ g le p).mp hx⟩
      · rintro ⟨y,hy⟩
        have hh (i) : Pair (fun v u => H u v) (b i) (a i) :=
          ⟨(ha i).1.symm,(ha i).2.1.symm,(ha i).2.2⟩
        obtain ⟨x,K,g,p⟩ := matchVar h.flip (by omega) hh y
        exact ⟨x,(ih k _ _ g.flip le (fun i =>
          ⟨(p i).1.symm,(p i).2.1.symm,(p i).2.2⟩)).mpr hy⟩

theorem initial (u : t≤n) (v : t≤m) :
    Good n m t (fun i j => i=0 ∧ j=0 ∨ i=n ∧ j=m) := by
  refine ⟨.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,?_⟩
  intro a b c d i j
  unfold Close; omega

theorem negative (w : Word) (hw : Hard w) (defn : Definable w) : False := by
  obtain ⟨f,hf⟩ := defn
  obtain ⟨ls,len,red⟩ := split_reduction w hw
  have law (i : Nat) (hi : 0<i) :
      (¬ models (frame ls incidence) (origin ls (zero hi)) f (fun _ => origin ls (zero hi)))
        ↔ i%2=0 := by
    rw [hf _ (frame_enum ls i),frame_gap ls _ _ w len,red,Ring.parity hi]
  let t := scale (size f)
  have ht : 2≤t := large _
  have hn : 0<2*t := by omega
  have hm : 0<2*t+1 := by omega
  have e := compareFO (ls:=ls) hn hm f (size f) (fun _ => origin ls (zero hn))
    (fun _ => origin ls (zero hm)) (initial (show t≤2*t by omega) (by omega))
    (Nat.le_refl _) (fun _ => ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩)
  have u := (law _ hn).mpr (by omega)
  have v := (law _ hm).mp (mt e.mpr u)
  omega
end QP.Game

namespace QP
theorem finite_boundary (w : Word) : Definable w ↔ ¬Hard w :=
  ⟨fun d h => Game.negative w h d,easy_def w⟩
end QP
