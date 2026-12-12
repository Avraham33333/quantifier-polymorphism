import QuantifierPolymorphism.Witness
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {α : Type}

-- Exactly the two subsequences in (13) of the manuscript.
def Triple (w : Word) := [E,U,C].Sublist w ∨ [U,E,C].Sublist w
instance (w : Word) : Decidable (Triple w) := by unfold Triple; infer_instance

-- Peel off one position while a triple remains. The number peeled is
-- the one-based index of the latest possible start, or zero.
def depth : Word → Nat
  | [] => 0
  | c::w => if Triple (c::w) then depth w + 1 else 0

theorem depth_pos (w : Word) : 0 < depth w ↔ Triple w := by
  cases w with
  | nil => simp [depth,Triple]
  | cons c w => simp [depth]; split <;> simp_all

theorem depth_start (w : Word) (i : Nat) : i < depth w ↔ Triple (w.drop i) := by
  induction w generalizing i with
  | nil => simp [depth,Triple]
  | cons c w ih =>
    cases i with
    | zero => simp [depth_pos]
    | succ i =>
      rw [depth,List.drop_succ_cons,← ih]
      split
      · omega
      · rename_i h
        have hd : ¬ 0 < depth w := fun e =>
          h (((depth_pos _).mp e).imp (List.Sublist.cons c) (List.Sublist.cons c))
        omega

theorem sub1 (a : Role) (w : Word) : [a].Sublist w ↔ a ∈ w := by simp
theorem sub2 (a b c : Role) (w : Word) :
    [a,b].Sublist (c::w) ↔ [a,b].Sublist w ∨ a=c ∧ b∈w := by
  rw [List.sublist_cons_iff]; simp [and_assoc]
theorem sub3 (a b d c : Role) (w : Word) :
    [a,b,d].Sublist (c::w) ↔ [a,b,d].Sublist w ∨ a=c ∧ [b,d].Sublist w := by
  rw [List.sublist_cons_iff]; simp [and_assoc]
theorem triple_iff (w : Word) :
    Triple w ↔ [E,C].Sublist w ∧ [U,C].Sublist w := by
  induction w with
  | nil => simp [Triple]
  | cons c w ih =>
    have first (a : Role) (h : [a,C].Sublist w) : C ∈ w :=
      h.subset (by simp)
    unfold Triple at *
    cases c <;> simp only [sub3,sub2] <;> grind

theorem agree_noC (G : Scope α) (w : Word) (h : C ∉ w) (P : Target α) :
    run G w true P ↔ run G w false P := by
  have H : w.map (mode true) = w.map (mode false) :=
    List.map_congr_left fun c hc => by cases c <;> first | rfl | contradiction
  simp only [run,H]

theorem top_case (G : Scope α) (w : Word) (h : ¬[E,C].Sublist w)
    (P : Target α) (a : run G w true P) (b : run G w false (constP True)) :
    run G w false P := by
  induction w generalizing G P with
  | nil => exact a
  | cons c w ih =>
    have h' : ¬[E,C].Sublist w := fun z => h (z.cons c)
    cases c with
    | E =>
      apply (agree_noC _ _ _ _).mp a
      simpa [sub2] using (show C ∉ w from fun hc => h ((sub2 ..).mpr (.inr ⟨rfl,hc⟩)))
    | U => exact fun x hx => ih _ h' _ (a x hx) (b x hx)
    | C =>
      obtain ⟨x,hx,b'⟩ := b
      exact ⟨x,hx,ih _ h' _ (a x hx) b'⟩

theorem forced_false (G : Scope α) (w : Word) (h : ¬[U,C].Sublist w)
    (P : Target α) (a : run G w true P) (b : ¬run G w false P) :
    run G w true (constP False) := by
  induction w generalizing G P with
  | nil => exact (b a).elim
  | cons c w ih =>
    have h' : ¬[U,C].Sublist w := fun z => h (z.cons c)
    cases c with
    | U =>
      apply False.elim ∘ b
      exact (agree_noC _ _ (by simp; exact fun hc => h ((sub2 ..).mpr (.inr ⟨rfl,hc⟩))) _).mp a
    | E =>
      obtain ⟨x,hx,a'⟩ := a
      exact ⟨x,hx,ih _ h' _ a' (fun bb => b ⟨x,hx,bb⟩)⟩
    | C => exact fun x hx => ih _ h' _ (a x hx) (fun bb => b ⟨x,hx,bb⟩)

theorem constants {G : Scope α} {w : Word} {P : Target α} (h : ¬Triple w)
    (g : Gap G w P) : Gap G w (constP True) ∨ Gap G w (constP False) := by
  by_cases a : [E,C].Sublist w
  · have b : ¬[U,C].Sublist w := fun e => h ((triple_iff w).mpr ⟨a,e⟩)
    exact .inr ⟨forced_false G w b P g.1 g.2, fun x =>
      g.2 (nested_mono (fun _ _ _ hf => False.elim hf) x)⟩
  · exact .inl ⟨nested_mono (fun _ _ _ _ => trivial) g.1,
      fun x => g.2 (top_case G w a P g.1 x)⟩

theorem sharpD {G : Scope α} {w : Word} {P : Target α} (g : Gap G w P) :
    (D w (depth w)).holds G := by
  induction w generalizing G P with
  | nil => exact (g.2 g.1).elim
  | cons c w ih =>
    rw [depth]
    split
    · obtain ⟨a,b⟩ := g
      cases c with
      | U =>
        rw [D,Test.holds,closed_eval]
        refine ⟨gap_up a, ?_⟩
        simp only [run_cons,mode,quant,if_true,Classical.not_forall,not_imp] at b
        obtain ⟨x,hx,no⟩ := b
        exact ⟨x,hx,ih (G:=down G x) (P:=tailP P x) ⟨a x hx,no⟩⟩
      | E =>
        rw [D,Test.holds,Test.holds,closed_eval]
        refine ⟨gap_down b, ?_⟩
        obtain ⟨x,hx,h'⟩ := a
        exact ⟨x,hx,ih (G:=down G x) (P:=tailP P x) ⟨h',fun y => b ⟨x,hx,y⟩⟩⟩
      | C => exact fun x hx => ih (G:=down G x) (P:=tailP P x) ⟨a x hx,fun y => b ⟨x,hx,y⟩⟩
    · rename_i h; exact (atZero ..).mpr (constants h g)

def Supported (G : Scope α) (n : Nat) (I : Nat → Prop) (P : Target α) :=
  ∀ p q, p.length = n → q.length = n → Legal G p → Legal G q →
    (∀ i, I i → p[i]? = q[i]?) → (P p ↔ P q)

theorem least_upper {G : Scope α} {w : Word} {P : Target α} {I : Nat → Prop}
    (h : ∀ i, i < depth w → I i) (g : Gap G w P) :
    Gap G w ((W w (depth w)).holds G) ∧
    Supported G w.length I ((W w (depth w)).holds G) := by
  refine ⟨gap_of_d (sharpD g), ?_⟩
  intro p q _ _ _ _ he
  have hh : p.take (depth w) = q.take (depth w) := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take]
    split
    · exact he i (h i (by assumption))
    · rfl
  rw [← Open.take _ G p _ (width_bound w _), hh, Open.take _ _ _ _ (width_bound w _)]
end QP
