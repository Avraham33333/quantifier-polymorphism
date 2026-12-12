import QuantifierPolymorphism

/-! A second reading of the paper using an explicit growing history.
These examples restate results after the proof was written. They check
alignment with the stated formal definitions, not independent authorship. -/
namespace Review
open QP QP.Role
set_option autoImplicit false
variable {A : Type}

def evalAt (G : List A → A → Prop) (p : List A) : List Bool → (List A → Prop) → Prop
  | [], P => P p
  | true::q, P => ∀ x, G p x → evalAt G (p++[x]) q P
  | false::q, P => ∃ x, G p x ∧ evalAt G (p++[x]) q P

theorem alignment (G : Scope A) (p : List A) (q : List Bool) (P : Target A) :
    evalAt G p q P ↔ Phi (fun v => G (p++v)) q (fun v => P (p++v)) := by
  induction q generalizing p with
  | nil => simp [evalAt,Phi]
  | cons b q ih =>
    cases b <;> simp [evalAt,Phi,quant,ih,List.append_assoc] <;> rfl

def separatesAt (G : Scope A) (w : Word) (P : Target A) :=
  evalAt G [] (w.map (mode true)) P ∧ ¬ evalAt G [] (w.map (mode false)) P

theorem aligned (G : Scope A) (w : Word) (P : Target A) :
    separatesAt G w P ↔ Gap G w P := by
  simp [separatesAt,Gap,run,alignment]

-- Theorem 5. Both pieces of syntax are chosen BEFORE the domain and guards.
example (w : Word) (r : Nat) :
    ∃ (d : Test) (f : Open), f.width ≤ r ∧
      ∀ (B : Type) (G : List B → B → Prop),
        ((∃ P : List B → Prop, separatesAt G w (fun p => P (p.take r))) ↔ d.holds G) ∧
        (d.holds G ↔ separatesAt G w (f.holds G)) := by
  refine ⟨D w r,W w r,width_bound w r,fun B G => ?_⟩
  simp only [aligned]
  exact fixed_pair _ _ _

-- Theorem 7. Arbitrary subsets of positions, with support measured only
-- on legal completions. The right side expands the threshold as subsequences.
example (w : Word) (I : Nat → Prop) :
    (∀ (B : Type) [Nonempty B] (G : Scope B) (P : Target B), separatesAt G w P →
      ∃ Q, separatesAt G w Q ∧
        ∀ p q : List B, p.length=w.length → q.length=w.length →
          Legal G p → Legal G q → (∀ i, I i → p[i]?=q[i]?) → (Q p ↔ Q q)) ↔
    ∀ i, ([E,U,C].Sublist (w.drop i) ∨ [U,E,C].Sublist (w.drop i)) → I i := by
  simp only [aligned]
  change Sufficient w I ↔ ∀ i, Triple (w.drop i) → I i
  simp only [least_support,depth_start]

-- Corollary 8. Only legal prefixes must extend.
example (G : Scope A) (m : Nat) :
    (∀ w : Word, w.length=m → ∀ P, ¬separatesAt G w P) ↔
    ∀ i, i<m → ∀ p, p.length=i → Legal G p → ∃ x, G p x := by
  simp only [aligned]
  exact uniform_preservation G m

-- Proposition 10. The reported bit is equivalent to existence of a target.
example (G : Scope A) (w : Word) (t : Tree A) (r : Nat)
    (h : Covers G w t) (l : r ≤ w.length) :
    (solve w r t).1=true ↔ ∃ P : List A → Prop, separatesAt G w (fun p => P (p.take r)) := by
  simp only [aligned]
  exact (prefix_algorithm r h l).1

-- Theorem 11. The concrete reduction realizes precisely two-colorability.
example (w : Word) (h : Hard w) :
    ∃ (k : Kind) (p : Plan), ∀ (B : Type) (F : List (List B)), Gadget.Well F →
      let t := p.insert (Gadget.gadget k F)
      Proper w t ∧ nodes w t ≤ (w.length+1)*(6*Gadget.input F) ∧
      ((∃ v, separates w t v=true) ↔
        ∃ P : B → Bool, (∀ e∈F, ∃ u∈e, P u=true) ∧ (∀ e∈F, ∃ u∈e, P u=false)) := by
  obtain ⟨k,p,ok⟩ := hard_tree w h
  refine ⟨k,p,fun B F f => ?_⟩
  simpa [Bad,Gadget.Splits,Classical.not_forall] using ok B F f

-- Corollary 12. One sentence works for every finite pointed frame.
example (w : Word) :
    (∃ f : FO Unit, ∀ (B : Type), (∃ l : List B, ∀ x, x∈l) →
      ∀ (R : Rel B) (o : B), models R o f (fun _ => o) ↔
        ∀ P : B → Prop, modal R w true o P → modal R w false o P) ↔
    ¬ (0<depth w ∧ ([U,E].Sublist w ∨ [C,E].Sublist w) ∧
         ([E,U].Sublist w ∨ [C,U].Sublist w)) := by
  simpa [Definable,Enumerated,Valid,Fails,Hard,LAlt,RAlt,depth_pos,
    not_and] using finite_boundary w

-- Theorem 13. Even the binary-guard fragment forces the threshold.
example (w : Word) :
    (∀ (B L : Type) (R : L → Rel B) (ls : List L) (x : B), ls.length=w.length →
      (∃ P, Fits R ls w x P) →
      ∃ f : FO L, Fits R ls w x (fun y => f.eval (fun _ => True) R x (fun _ => y))) ↔
    depth w=0 := unary_boundary w
#print axioms alignment
#print axioms aligned
end Review
