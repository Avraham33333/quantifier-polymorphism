import QuantifierPolymorphism.Unary
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false

-- Return to the original quantifiers over decision, scenario and response.
section Planning
variable {X S Y : Type} (B : X → S → Prop) (R : X → S → Y → Prop)
def active (x : X) (s : S) := B x s ∧ ∃ y, R x s y

theorem scenario_full :
    (∀ P : S → Prop, (∃ x, ∀ s, B x s → ∀ y, R x s y → P s) →
       ∃ z, ∀ s, B z s → ∃ y, R z s y ∧ P s) ↔
     ∀ x, ∃ z, active B R z=B z ∧ ∀ s, B z s → active B R x s := by
  have l (P : S → Prop) (x : X) :
      (∀ s, B x s → ∀ y, R x s y → P s) ↔ ∀ s, active B R x s → P s :=
    ⟨fun h s ⟨i,y,j⟩ => h s i y j, fun h s i y j => h s ⟨i,y,j⟩⟩
  have r (P : S → Prop) (x : X) :
      (∀ s, B x s → ∃ y, R x s y ∧ P s) ↔
      active B R x=B x ∧ ∀ s, B x s → P s := by
    constructor
    · intro h
      refine ⟨funext (fun s => propext ⟨And.left,fun i => ?_⟩),fun s i => ?_⟩
      · obtain ⟨y,j,_⟩ := h s i; exact ⟨i,y,j⟩
      · obtain ⟨_,_,j⟩ := h s i; exact j
    · rintro ⟨e,h⟩ s i
      obtain ⟨y,j⟩ := (show active B R x s by rw [e]; exact i).2
      exact ⟨y,j,h s i⟩
  simp only [l,r]
  exact scenario _ _

theorem conditional (D P : X → Prop) (C : X → Y → Prop) :
    (∀ F : X → Y → Prop,
      ((∀ x, D x → ∃ y, C x y ∧ (P x → F x y)) ↔
       (∀ x, D x → P x → ∃ y, C x y ∧ F x y))) ↔
    ((∀ x, D x → P x → ∃ y, C x y) → ∀ x, D x → ¬P x → ∃ y, C x y) := by
  constructor
  · intro h hc x i _
    obtain ⟨y,j,_⟩ := (h (fun _ _ => True)).mpr
      (fun z u v => by obtain ⟨a,b⟩ := hc z u v; exact ⟨a,b,trivial⟩) x i
    exact ⟨y,j⟩
  · intro h F
    constructor
    · intro f x i j
      obtain ⟨y,k,l⟩ := f x i
      exact ⟨y,k,l j⟩
    · intro f x i
      by_cases p : P x
      · obtain ⟨y,k,l⟩ := f x i p; exact ⟨y,k,fun _ => l⟩
      · obtain ⟨y,k⟩ := h (fun z u v => by
          obtain ⟨a,g,_⟩ := f z u v; exact ⟨a,g⟩) x i p
        exact ⟨y,k,fun j => (p j).elim⟩
theorem planning :
    (∃ F : X → S → Y → Prop,
      (∃ x, ∀ s, B x s → ∀ y, R x s y → F x s y) ∧
      ¬∃ x, ∀ s, B x s → ∃ y, R x s y ∧ F x s y) ↔
    (∀ x, ∃ s, B x s) ∧ ∃ x s, B x s ∧ ¬∃ y, R x s y := by
  constructor
  · rintro ⟨F,⟨x,h⟩,g⟩
    constructor
    · intro u
      apply Classical.byContradiction; intro v
      exact g ⟨u,fun s b => (v ⟨s,b⟩).elim⟩
    · apply Classical.byContradiction; intro v
      apply g; refine ⟨x,fun s hs => ?_⟩
      have : ∃ y, R x s y := Classical.byContradiction (fun a => v ⟨x,s,hs,a⟩)
      obtain ⟨y,hy⟩ := this; exact ⟨y,hy,h s hs y hy⟩
  · rintro ⟨a,x,s,hs,b⟩
    refine ⟨fun u _ _ => u=x,⟨x,fun _ _ _ _ => rfl⟩,?_⟩
    rintro ⟨z,h⟩
    obtain ⟨t,ht⟩ := a z
    obtain ⟨_,_,rfl⟩ := h t ht
    obtain ⟨y,hy,_⟩ := h s hs
    exact b ⟨y,hy⟩

theorem conditioned (p : Prop) (C F : Y → Prop) :
    (∃ y, C y ∧ (p → F y)) ↔ (p → ∃ y, C y ∧ F y) ∧ (¬p → ∃ y, C y) := by
  by_cases h : p <;> simp [h]
end Planning

variable {A : Type}

def Serial (G : Scope A) (n : Nat) := ∀ i, i<n → Ser G i
theorem tailSerial {G : Scope A} {n : Nat} (h : Serial G (n+1)) {x} (hx : G [] x) :
    Serial (down G x) n :=
  fun i hi => (ser_succ G i).mp (h (i+1) (by omega)) _ hx
theorem complete {G : Scope A} {n : Nat} (h : Serial G n) :
    ∃ p, p.length=n ∧ Legal G p := by
  induction n generalizing G with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := (ser_zero _).mp (h 0 (by omega))
    obtain ⟨p,l,g⟩ := ih (tailSerial h hx)
    exact ⟨x::p,by simp [l],hx,g⟩

theorem reuse (q : List Bool) (P : Target A) (G H : Scope A)
    (g : Serial G q.length) (h : Serial H q.length)
    (e : ∀ p, p.length=q.length → (Legal G p ↔ Legal H p)) :
    Phi G q P ↔ Phi H q P := by
  induction q generalizing G H P with
  | nil => rfl
  | cons u q ih =>
    have l (x) (hx : G [] x) : H [] x := by
      obtain ⟨p,n,k⟩ := complete (tailSerial g hx)
      exact ((e (x::p) (by simp [n])).mp ⟨hx,k⟩).1
    have r (x) (hx : H [] x) : G [] x := by
      obtain ⟨p,n,k⟩ := complete (tailSerial h hx)
      exact ((e (x::p) (by simp [n])).mpr ⟨hx,k⟩).1
    rw [Phi,Phi,show H [] = G [] from funext fun x => propext ⟨r x,l x⟩]
    apply quant_congr
    intro x hx
    apply ih _ _ _ (tailSerial g hx) (tailSerial h (l x hx))
    intro p n; simpa [Legal,hx,l x hx] using e (x::p) (by simp [n])

theorem deletion (u : Bool) (G H : Scope A) (q : List Bool) (P Q : Target A)
    (g : Ser G 0)
    (unused : ∀ x, G [] x → down G x=H ∧ tailP P x=Q) :
    Phi G (u::q) P ↔ Phi H q Q := by
  obtain ⟨x,hx⟩ := (ser_zero G).mp g
  rw [Phi]
  have e (y) (hy : G [] y) : Phi (down G y) q (tailP P y) ↔ Phi H q Q := by
    rw [(unused y hy).1,(unused y hy).2]
  cases u
  · exact ⟨fun ⟨y,i,j⟩ => (e y i).mp j,fun k => ⟨x,hx,(e x hx).mpr k⟩⟩
  · exact ⟨fun k => (e x hx).mp (k x hx),fun k y i => (e y i).mpr k⟩

theorem constant_uniform {A : Type} (G : Scope A) (w : Word) (h : depth w=0)
    (P : Target A) (g : Gap G w P) :
    Gap G w (constP ((sameBit true w).holds G)) := by
  have d := sharpD g
  rw [h] at d
  have g' := gap_of_d d
  rw [W] at g'
  exact g'
end QP
