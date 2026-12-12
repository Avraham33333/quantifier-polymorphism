import Paper.TreeReduction
namespace BitModel.Graph
open QP Fast
set_option autoImplicit false
abbrev Rows := List (List Bits × List Bits)
abbrev Table := List (Bits × List Bits)
def rel (F : Table) (x y : Bits) := ∃ l, (x,l)∈F ∧ y∈l
def nexts (F : Table) (x : Bits) :=
  uniq (F.flatMap (fun e => if decide (e.1=x) then e.2 else []))
theorem adjacent (F : Table) (x y : Bits) : y∈nexts F x ↔ rel F x y := by
  rw [nexts,in_uniq,List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,l⟩,h,g⟩
    by_cases e : a=x
    · subst a;exact ⟨l,h,by simpa using g⟩
    · simp [e] at g
  · rintro ⟨l,h,i⟩;exact ⟨(x,l),h,by simpa using i⟩

-- Unfold at the unique distinguished vertex. Isolated vertices have
-- an empty adjacency list. Other components do not affect the answer.
def unfoldAt (F : Table) : Word → Bits → BT
  | [],x => .node x []
  | _::w,x => .node x ((nexts F x).map (unfoldAt F w))
@[simp] theorem value (F : Table) (w : Word) (x : Bits) : (unfoldAt F w x).val=x := by
  cases w <;> rfl
theorem proper (F : Table) (w : Word) (x : Bits) : Proper w (unfoldAt F w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [Proper,unfoldAt,Tree.kids]
    constructor
    · simpa [List.map_map,Function.comp_def] using (show (nexts F x).Nodup from unique _)
    · intro t h;obtain ⟨y,_,rfl⟩ := List.mem_map.mp h;exact ih y

theorem graph_eval (F : Table) (w : Word) (x : Bits) (p : Bits → Bool) (b : Bool) :
    test w b (unfoldAt F w x) p=true ↔ modal (rel F) w b x (fun y => p y=true) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [test,mcons,unfoldAt,Tree.kids]
    apply foldQ_ok (v:=Tree.val)
    · intro y;rw [← adjacent];constructor
      · intro i;exact ⟨_,List.mem_map_of_mem i,value _ _ _⟩
      · rintro ⟨s,h,rfl⟩;obtain ⟨u,i,rfl⟩ := List.mem_map.mp h;rw [value];exact i
    · intro t h;obtain ⟨y,_,rfl⟩ := List.mem_map.mp h;rw [value,ih]
theorem graph_meaning (F : Table) (w : Word) (x : Bits) :
    accepts w (write w (unfoldAt F w x)) ↔ Valid (rel F) w x := by
  classical
  rw [written (proper _ _ _)]
  have no (z : Bool) : z=false ↔ ¬ z=true := by cases z <;> decide
  simp only [Bad,sep_side _ _ _ true, Bool.not_true,no,graph_eval,Valid,Fails]
  apply not_congr
  constructor
  · rintro ⟨p,a,b⟩;exact ⟨_,a,b⟩
  · rintro ⟨p,a,b⟩;exact ⟨fun t => decide (p t),by simpa using a, by simpa using b⟩

-- Prefix identifiers and final-value identifiers are disjoint.
def address (p : List Bits) := false::pack p
def child (w : Word) (p : List Bits) (x : Bits) :=
  if w=[] then true::x else address (p++[x])
def row (w : Word) (p : List Bits) (t : BT) :=
  t.kids.map (fun u => child w p u.val)
def records : Word → List Bits → BT → Rows
  | [],_,_ => []
  | _::w,p,t => (p,row w p t)::t.kids.flatMap (fun u => records w (p++[u.val]) u)
def graph (F : Rows) : Table := F.map (fun z => (address z.1,z.2))

theorem extends_path {w : Word} {p q s : List Bits} {t : BT}
    (i : (q,s)∈records w p t) : ∃ z, q=p++z := by
  induction w generalizing p t with
  | nil => cases i
  | cons c w ih =>
    rw [records] at i
    rcases List.mem_cons.mp i with e|k
    · exact ⟨[],by simpa using congrArg Prod.fst e⟩
    · obtain ⟨u,_,g⟩ := List.mem_flatMap.mp k
      obtain ⟨z,rfl⟩ := ih g
      exact ⟨u.val::z,by simp⟩

theorem functional {w : Word} {t : BT} (h : Proper w t) (p q l r : List Bits)
    (i : (q,l)∈records w p t) (j : (q,r)∈records w p t) : l=r := by
  induction w generalizing t p with
  | nil => cases i
  | cons c w ih =>
    rw [Proper] at h
    rw [records,List.mem_cons,List.mem_flatMap] at i j
    rcases i with e|⟨u,k,g⟩ <;> rcases j with d|⟨v,m,s⟩
    · exact congrArg Prod.snd (e.trans d.symm)
    · obtain ⟨z,rfl⟩ := extends_path s
      simp at e
    · obtain ⟨z,rfl⟩ := extends_path g
      simp at d
    · obtain ⟨a,e⟩ := extends_path g
      obtain ⟨b,d⟩ := extends_path s
      have eq := e.symm.trans d
      simp at eq
      have f := unique_child _ h.1 k m eq.1
      subst v;exact ih (h.2 u k) _ g s

theorem tree_eval (F : Rows)
    (one : ∀ q l r, (q,l)∈F → (q,r)∈F → l=r)
    (w : Word) (p : List Bits) (t : BT) (j : records w p t ⊆ F)
    (P : Bits → Bool) (b : Bool) :
    test w b t (fun y => P (true::y))=true ↔
    modal (rel (graph F)) w b (if w=[] then true::t.val else address p) (fun y => P y=true) := by
  induction w generalizing p t with
  | nil => rfl
  | cons c w ih =>
    rw [records] at j
    have edge (y : Bits) : rel (graph F) (address p) y ↔ y∈row w p t := by
      constructor
      · rintro ⟨l,i,a⟩
        obtain ⟨⟨q,r⟩,s,e⟩ := List.mem_map.mp i
        simp [address,pack_inj] at e
        obtain ⟨rfl,rfl⟩ := e
        rwa [← one _ _ _ s (j (.head _))]
      · intro h;exact ⟨_,List.mem_map.mpr ⟨_,j (.head _),rfl⟩,h⟩
    rw [test,mcons,ite_eq_right (by simp)]
    apply foldQ_ok (v:=fun u : BT => child w p u.val)
    · intro y; rw [edge];simp [row]
    · intro u i
      exact ih (p++[u.val]) u (fun _ m => j (.tail _ (List.mem_flatMap.mpr ⟨u,i,m⟩)))

def table (w : Word) (t : BT) := graph (records w [] t)
theorem tree_meaning {w : Word} {t : BT} (n : w≠[]) (h : Proper w t) :
    accepts w (write w t) ↔ Valid (rel (table w t)) w (address []) := by
  classical
  have rels (P : Bits → Bool) (b : Bool) :=
    tree_eval _ (functional h []) w [] t (fun _ i => i) P b
  simp only [ite_eq_right n] at rels
  rw [written h,Valid]
  apply not_congr
  constructor
  · rintro ⟨q,g⟩
    let P : Bits → Bool := fun l => q l.tail
    exact ⟨fun y => P y=true,(rels P true).mp (Bool.and_eq_true _ _ |>.mp g).1,
      fun e => by
        have r : test w false t q=true := (rels P false).mpr e
        simp [separates,r] at g⟩
  · rintro ⟨Q,a,b⟩
    let P := fun y => decide (Q y)
    have u := (rels P true).mpr (by simpa [P,table] using a)
    have v := mt (rels P false).mp (by simpa [P,table] using b)
    exact ⟨fun y => P (true::y),by simp [separates,u,Bool.not_eq_true _ ▸ v]⟩


-- Table wire format. One root id followed by rows, each row consisting
-- of its source id followed by all the corresponding successor ids.
def serialize (z : Table × Bits) :=
  pack (z.2::z.1.map (fun a => pack (a.1::a.2)))
def readRows (s : Bits) : Table × Bits :=
  ((fields s).tail.map (fun x => ((fields x).getD 0 [],(fields x).tail)),
    (fields s).getD 0 [])
theorem read_serial (z : Table × Bits) : readRows (serialize z) = z := by
  rcases z with ⟨F,x⟩
  simp [serialize,readRows,unpack,List.map_map,Function.comp_def,List.getD]
def toTree (w : Word) (s : Bits) := write w (unfoldAt (readRows s).1 w (readRows s).2)
def toGraph (w : Word) (s : Bits) := serialize (table w (parse w s),address [])
theorem forward (w : Word) (z : Table × Bits) :
    accepts w (toTree w (serialize z)) ↔ Valid (rel z.1) w z.2 := by
  rw [toTree,read_serial]; exact graph_meaning _ _ _
theorem backward (w : Word) (n : w≠[]) (s : Bits) (h : checked w s=true) :
    accepts w s ↔ Valid (rel (readRows (toGraph w s)).1) w (readRows (toGraph w s)).2 := by
  obtain ⟨t,e,rfl⟩ := (parse_ok w s).mp h
  rw [toGraph,roundtrip e,read_serial]
  exact tree_meaning n e

theorem serialize_fast : Fast serialize := by
  unfold serialize
  apply Fast.encode;apply Fast.push input.snd;apply Fast.map input.fst
  exact (input.snd.fst.push input.snd.snd).encode
theorem read_fast : Fast readRows := by
  unfold readRows
  apply Fast.pair _ (input.splitBits.get (const 0) (const []))
  apply Fast.map input.splitBits.tail
  exact (input.snd.splitBits.get (const 0) (const [])).pair input.snd.splitBits.tail
theorem nexts_fast : Fast (fun z : Table × Bits => nexts z.1 z.2) := by
  unfold nexts
  apply Fast.nub;apply Fast.bind input.fst
  exact (input.snd.fst.eq input.fst.snd).branch input.snd.snd (const [])
theorem unfold_fast (w : Word) : Fast (fun z : Table × Bits => unfoldAt z.1 w z.2) := by
  induction w with
  | nil => exact input.snd.mk (const [])
  | cons c w ih =>
    simp only [unfoldAt]
    apply Fast.mk input.snd
    apply Fast.map nexts_fast
    exact ih.comp (input.fst.fst.pair input.snd)

theorem address_fast : Fast address := (const false).push input.encode
theorem child_fast (w : Word) : Fast (fun z : List Bits × Bits => child w z.1 z.2) := by
  cases w with
  | nil => exact (const true).push input.snd
  | cons c w => exact address_fast.comp (input.fst.cat input.snd.one)
theorem records_fast (w : Word) : Fast (fun z : List Bits × BT => records w z.1 z.2) := by
  induction w with
  | nil => exact const []
  | cons c w ih =>
    simp only [records,row]
    apply Fast.push
    · apply Fast.pair input.fst
      apply Fast.map input.snd.kids
      exact (child_fast w).comp (input.fst.fst.pair input.snd.val)
    · apply Fast.bind input.snd.kids
      exact ih.comp ((input.fst.fst.cat input.snd.val.one).pair input.snd)
theorem graph_fast : Fast graph := by
  unfold graph; apply Fast.map input
  exact (address_fast.comp input.snd.fst).pair input.snd.snd
theorem conversions (w : Word) : Fast (toTree w) ∧ Fast (toGraph w) :=
  ⟨(write_fast w).comp ((unfold_fast w).comp read_fast),
   serialize_fast.comp ((graph_fast.comp ((records_fast w).comp
     ((const []).pair (parse_fast w)))).pair (const _))⟩
end BitModel.Graph
