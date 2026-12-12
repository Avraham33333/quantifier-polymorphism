module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/- Two nonempty unordered blocks of a list of distinct points. Fix the first
   point in block one and assign each remaining point by a bit. Membership is
   determined before applying the matrix, so collapsed images retain identity. -/
@[expose] public section
namespace Clustering
set_option autoImplicit false
noncomputable section
abbrev Pt := ℝ × ℝ
structure Linear where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
def unit : Linear := ⟨1,0,0,1⟩
def stretch : Linear := ⟨1,0,0,3⟩
def sq (M : Linear) (x y : ℝ) :=
  (M.a*x+M.b*y)^2+(M.c*x+M.d*y)^2

def scatter (M : Linear) (xs : List Pt) : ℝ :=
  let x := (xs.map Prod.fst).sum / xs.length
  let y := (xs.map Prod.snd).sum / xs.length
  (xs.map fun p => sq M (p.1-x) (p.2-y)).sum

def select : List Pt → List Bool → List Pt
  | p::ps,b::bs => if b then p::select ps bs else select ps bs
  | _,_ => []

def legal (xs : List Pt) (bs : List Bool) :=
  bs.length+1=xs.length ∧ false ∈ bs

def score (M : Linear) (xs : List Pt) (bs : List Bool) :=
  scatter M (select xs (true::bs)) + scatter M (select xs (false::bs.map (!·)))

def best (M : Linear) (xs : List Pt) (bs : List Bool) :=
  legal xs bs ∧ ∀ cs, legal xs cs → score M xs bs ≤ score M xs cs
def common (xs : List Pt) (M : Linear) := ∃ b, best unit xs b ∧ best M xs b

def rect : List Pt := [(-2,-1),(-2,1),(2,-1),(2,1)]
def line : List Pt := [(0,0),(1,0),(3,0)]
def col := [true,false,false]
def row := [false,true,false]
def seven := [col,row,[false,false,true],[false,false,false],
  [false,true,true],[true,false,true],[true,true,false]]
def three := [ [true,false],[false,false],[false,true] ]

theorem enumerate4 (bs : List Bool) : legal rect bs ↔ bs ∈ seven := by
  rcases bs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,ds⟩⟩⟩⟩
  all_goals simp [legal,seven,col,row,rect]
  cases a <;> cases b <;> cases c <;> decide

theorem enumerate3 (bs : List Bool) : legal line bs ↔ bs ∈ three := by
  rcases bs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩
  all_goals simp [legal,three,line]
  cases a <;> cases b <;> decide

set_option maxHeartbeats 2500000 in
theorem rectangle_costs :
    seven.map (score unit rect) = [4,16,20,40/3,40/3,40/3,40/3] ∧
    seven.map (score stretch rect) = [36,16,52,104/3,104/3,104/3,104/3] := by
  norm_num [seven,col,row,rect,score,unit,stretch,scatter,sq,select]

theorem line_costs (M : Linear) :
    let z := M.a^2+M.c^2
    three.map (score M line) = [z/2,2*z,9*z/2] := by
  simp [three,line,score,scatter,sq,select]
  constructor
  · ring
  · constructor <;> ring

theorem conflict : ¬common rect stretch := by
  rintro ⟨bs,⟨l,u⟩,_,v⟩
  have m : (score unit rect bs,score stretch rect bs) ∈
      (seven.map (score unit rect)).zip (seven.map (score stretch rect)) := by
    have aux (t : List (List Bool)) (h : bs ∈ t) :
        (score unit rect bs,score stretch rect bs) ∈
        (t.map (score unit rect)).zip (t.map (score stretch rect)) := by
      induction t with
      | nil => contradiction
      | cons b t ih =>
        rcases List.mem_cons.mp h with rfl|k
        · exact .head _
        · exact .tail _ (ih k)
    exact aux _ ((enumerate4 _).mp l)
  have f := rectangle_costs.1
  have g := rectangle_costs.2
  rw [f,g] at m
  have i : score unit rect col = 4 := (List.cons.inj f).1
  have j : score stretch rect row = 16 := (List.cons.inj (List.cons.inj g).2).1
  have a := u col (by simp [legal,rect,col])
  have b := v row (by simp [legal,rect,row])
  rw [i] at a
  rw [j] at b
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,
    Prod.mk.injEq,or_false] at m
  rcases m with h|h|h|h|h|h|h <;> linarith [h.1,h.2]

theorem stable (M : Linear) : best M line [true,false] := by
  refine ⟨by simp [legal,line],fun bs h => ?_⟩
  have m := List.mem_map_of_mem (f:=score M line) ((enumerate3 bs).mp h)
  have c := line_costs M
  rw [c] at m
  rw [(List.cons.inj c).1]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have z := add_nonneg (sq_nonneg M.a) (sq_nonneg M.c)
  rcases m with m|m|m <;> linarith

theorem change_only_X :
    (¬∀ X : List Pt, X.Nodup → 3 ≤ X.length → ∀ M, common X M) ∧
    (∃ X : List Pt, X.Nodup ∧ 3 ≤ X.length ∧ ∀ M, common X M) := by
  refine ⟨fun f => conflict (f rect ?_ (by decide) stretch),line,?_,by decide,
    fun M => ⟨_,stable unit,stable M⟩⟩
  · norm_num [rect]
  · norm_num [line]
end
end Clustering
