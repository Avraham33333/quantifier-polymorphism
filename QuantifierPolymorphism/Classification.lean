import QuantifierPolymorphism.Gadget
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}

theorem dual_test (w : Word) (b : Bool) (t : Tree A) (P : A → Bool) :
    test (w.map flip) b t P = !test w (!b) t (fun x => !P x) := by
  induction w generalizing t with
  | nil => simp [test]
  | cons c w ih =>
    apply Bool.eq_iff_iff.mpr
    cases c <;> cases b <;> simp [test,mode,foldQ,flip,ih,Classical.not_forall]

def Bad (w : Word) (t : Tree A) := ∃ P, separates w t P=true
theorem dual_bad (w : Word) (t : Tree A) : Bad (w.map flip) t ↔ Bad w t := by
  have u (P : A → Bool) :
      separates (w.map flip) t P=separates w t (fun x => !P x) := by
    simp [separates,dual_test,Bool.and_comm]
  constructor
  · rintro ⟨P,i⟩; exact ⟨_,by rwa [u] at i⟩
  · rintro ⟨P,i⟩; exact ⟨fun x => !P x,by simpa [u] using i⟩
theorem dual_proper (w : Word) (t : Tree A) : Proper (w.map flip) t ↔ Proper w t := by
  induction w generalizing t <;> simp_all [Proper]
theorem dual_nodes (w : Word) (t : Tree A) : nodes (w.map flip) t=nodes w t := by
  induction w generalizing t with
  | nil => rfl
  | cons c w ih => simp [nodes,funext ih]

-- A finite recipe chosen once per fixed word. No input hypergraph
-- participates in finding the subsequence.
inductive Plan where
  | done
  | keep (c : Role) (p : Plan)
  | skip (c : Role) (p : Plan)
namespace Plan
def src : Plan → Word | done => [] | keep c p => c::p.src | skip _ p => p.src
def dst : Plan → Word | done => [] | keep c p | skip c p => c::p.dst
def insert : Plan → Tree A → Tree A
  | done, t => t
  | keep _ p, t => .node t.val (t.kids.map p.insert)
  | skip _ p, t => .node t.val [p.insert t]

theorem exists_plan {s w : Word} (i : s.Sublist w) :
    ∃ p : Plan, p.src=s ∧ p.dst=w := by
  induction i with
  | slnil => exact ⟨done,rfl,rfl⟩
  | cons c i ih =>
    obtain ⟨p,rfl,rfl⟩ := ih; exact ⟨skip c p,rfl,rfl⟩
  | cons₂ c i ih =>
    obtain ⟨p,rfl,rfl⟩ := ih; exact ⟨keep c p,rfl,rfl⟩

@[simp] theorem same_val (p : Plan) (t : Tree A) : (p.insert t).val=t.val := by cases p <;> rfl
theorem proper (p : Plan) (t : Tree A) (h : Proper p.src t) : Proper p.dst (p.insert t) := by
  induction p generalizing t with
  | done => exact h
  | keep c p ih =>
    simp only [src,Proper] at h
    simp [dst,insert,Tree.kids,Proper,List.map_map,Function.comp_def]
    exact ⟨h.1,fun u hu => ih u (h.2 u hu)⟩
  | skip c p ih => simp [dst,insert,Tree.kids,Proper,ih t h]

theorem preserves (p : Plan) (t : Tree A) (b : Bool) (P : A → Bool) :
    test p.dst b (p.insert t) P=test p.src b t P := by
  induction p generalizing t with
  | done => rfl
  | keep c p ih =>
    cases h : mode b c <;> simp [dst,src,insert,test,foldQ,h,Tree.kids,ih,
      List.all_map,List.any_map,Function.comp_def]
  | skip c p ih => cases h : mode b c <;> simp [src,dst,insert,test,foldQ,h,Tree.kids,ih]
theorem bad (p : Plan) (t : Tree A) : Bad p.dst (p.insert t) ↔ Bad p.src t := by
  simp only [Bad,separates,preserves]

theorem linear (p : Plan) (t : Tree A) :
    nodes p.dst (p.insert t) ≤ (p.dst.length+1)*nodes p.src t := by
  induction p generalizing t with
  | done => simp [insert,src,dst]
  | skip c p ih =>
    have h : 1 ≤ nodes p.src t := by cases p.src <;> simp [nodes]
    simp [insert,dst,src,nodes,Tree.kids,Nat.succ_mul]
    have := ih t; rw [Nat.succ_mul] at this; omega
  | keep c p ih =>
    have sum (ts : List (Tree A)) :
        ((ts.map p.insert).map (nodes p.dst)).sum ≤
        (p.dst.length+1)*(ts.map (nodes p.src)).sum := by
      induction ts with
      | nil => simp
      | cons a ts ht =>
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        exact Nat.add_le_add (ih a) ht
    cases t with | node a ts =>
      simp only [src,dst,insert,nodes,Tree.kids,List.length_cons]
      rw [Nat.mul_add,Nat.mul_one,Nat.succ_mul (p.dst.length+1)]
      have := sum ts; omega
end Plan

open Gadget
theorem hard_tree (w : Word) (hw : Hard w) :
    ∃ (k : Kind) (p : Plan), ∀ (A : Type) (F : List (List A)), Well F →
    let t := p.insert (gadget k F)
    Proper w t ∧ nodes w t ≤ (w.length+1)*(6*input F) ∧
      (Bad w t ↔ ∃ bit, Splits F bit) := by
  obtain ⟨k,d,sub⟩ := (coverage w).mp hw
  obtain ⟨p,s,v⟩ := Plan.exists_plan sub
  subst w
  refine ⟨k,p,fun A F h => ?_⟩
  dsimp only
  refine ⟨p.proper _ ?_,Nat.le_trans (p.linear _) (Nat.mul_le_mul_left _ ?_),?_⟩
  · rw [s]; cases d <;> simp only [pattern,if_true,Bool.false_eq_true,if_false,dual_proper]
      <;> exact proper k F h
  · rw [s]; cases d <;> simp only [pattern,if_true,Bool.false_eq_true,if_false,dual_nodes]
      <;> exact linear k F
  · rw [p.bad,s]; cases d <;> simp only [pattern,if_true,Bool.false_eq_true,if_false,dual_bad]
      <;> exact base_split k F
end QP
