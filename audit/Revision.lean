import Paper
/- Supplemental type checks. Keep the cross-model claims unbundled. -/
open QP QP.Role FirstOrder BitModel
set_option autoImplicit false

example (w : Word) (r : Nat) (h : r ≤ w.length) (c : Nat → Nat) :
    ∃ l : List Sharing.Stage, Sharing.space c l 0 ≤ 23 * weight c w 0 ∧
     (Sharing.unfoldProgram l).test = D w r ∧ (Sharing.unfoldProgram l).witness = W w r := by
  obtain ⟨l,u,v,s,_⟩ := Sharing.shared_formulas w r h c
  exact ⟨l,u,v,s⟩

-- No assumption of identical downstream continuations.
example {A : Type} [Nonempty A] (L : Language.{0,0}) [L.Structure A]
    (g : GuardLanguage.Guards L) (l r : List Bool) (u : Bool)
    (f : L.Formula (Fin (l.length+r.length+1)))
    (h : ∀ p : List A, p.length=l.length → Legal (GuardLanguage.scope g []) p →
      ∃ x, GuardLanguage.scope g [] p x)
    (k : ∀ n, l.length ≤ n → n < l.length + r.length →
      ∀ i∈(g (n+1)).freeVarFinset, i.val ≠ l.length)
    (a : ∀ i∈f.freeVarFinset,i.val ≠ l.length) :
    Phi (GuardLanguage.scope g []) (l++u::r) (Deletion.body f (Classical.arbitrary A)) ↔
    Phi (GuardLanguage.scope (Deletion.remove g l.length) []) (l++r)
      (Deletion.body (Deletion.cut l.length f ⟨by omega,a⟩) (Classical.arbitrary A)) :=
  Deletion.delete_unused g l r u f h (fun n e v => ⟨by omega,k n e v⟩) _

example (w : Word) (h : 0 < depth w ∧ ([U,E].Sublist w ∨ [C,E].Sublist w) ∧
      ([E,U].Sublist w ∨ [C,U].Sublist w)) (m : Tape.Machine) (p : Nat → Nat) (b : Bound p) :
    ∃ (f : BitModel.Bits → BitModel.Bits) (t : BitModel.Bits → Nat) (q : Nat → Nat), Runs f t ∧ Bound q ∧
    ∀ x, t x ≤ q x.length ∧ (f x).length ≤ q x.length ∧
      ((¬∃ a, Tape.Run m x (p x.length+1) a) ↔
        ∃ t, Proper w t ∧ write w t=f x ∧ ¬∃ P, separates w t P=true) :=
  from_tape w h m b

example (w : Word) :
    ∃ (check : BitModel.Bits × BitModel.Bits → Bool) (q : Nat → Nat), Fast check ∧ Bound q ∧
    ∀ x, (¬ accepts w x) ↔ ∃ c, c.length ≤ q x.length ∧ check (x,c)=true :=
  binary_upper w

example (w : Word) (n : w≠[]) :
    Fast (Graph.toGraph w) ∧ Fast (Graph.toTree w) ∧
    (∀ x, checked w x=true → (accepts w x ↔
      Verification.validity w (Graph.Vertex (Graph.readRows (Graph.toGraph w x))))) :=
  ⟨(Graph.conversions w).2,(Graph.conversions w).1,Graph.tree_to_structure w n⟩
