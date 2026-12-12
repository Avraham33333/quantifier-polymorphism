import Paper.Bits
namespace BitModel
open QP QP.Gadget QP.Gadget.Label Fast
set_option autoImplicit false
abbrev Family := List (List Bits)
abbrev LabelB := Label Bits
abbrev TreeB := Tree LabelB

def name : LabelB → Bits
  | blank => []
  | star => [false]
  | edge l => true::pack l
  | pt x => false::false::x
theorem name_inj (a b : LabelB) : name a=name b ↔ a=b := by
  cases a <;> cases b <;> simp [name,pack_inj]

def rename : Word → TreeB → BT
  | [],t => .node (name t.val) []
  | _::w,t => .node (name t.val) (t.kids.map (rename w))
@[simp] theorem rename_val (w : Word) (t : TreeB) : (rename w t).val = name t.val := by
  cases w <;> rfl
theorem rename_ok (w : Word) (t : TreeB) (h : Proper w t) : Proper w (rename w t) := by
  induction w generalizing t with
  | nil => rfl
  | cons c w ih =>
    rw [Proper] at h
    simp only [rename,Proper,Tree.kids,List.map_map,Function.comp_def,rename_val]
    constructor
    · exact map_inj (f:=name) (fun a b => (name_inj a b).mp) h.1 |>
        (fun e => by rw [List.map_map] at e; exact e)
    · intro s i;obtain ⟨v,k,rfl⟩ := List.mem_map.mp i;exact ih v (h.2 v k)
theorem rename_eval (w : Word) (t : TreeB) (p : Bits → Bool) (b : Bool) :
    test w b (rename w t) p = test w b t (p ∘ name) := by
  induction w generalizing t with
  | nil => rfl
  | cons c w ih =>
    simp [test,rename,Tree.kids,foldQ,List.all_map,List.any_map,Function.comp_def,ih]
theorem rename_bad (w : Word) (t : TreeB) : Bad w (rename w t) ↔ Bad w t := by
  simp only [Bad,separates,rename_eval]
  constructor
  · rintro ⟨p,h⟩;exact ⟨_,h⟩
  · rintro ⟨p,h⟩
    classical
    let q := fun x => decide (∃ y, name y=x ∧ p y=true)
    have e : q ∘ name = p := by
      funext y;apply Bool.eq_iff_iff.mpr;simp [q,name_inj]
    exact ⟨q,by rw [e];exact h⟩
theorem rename_dead (w : Word) (t : TreeB) :
    deadEnds w (rename w t)=deadEnds w t := by
  induction w generalizing t with
  | nil => rfl
  | cons c w ih => simp [deadEnds,rename,Tree.kids,List.map_map,Function.comp_def,ih]

theorem pointwise {A B : Type} [Physical.Wire A] [Physical.Wire B] [SizeOf A] [SizeOf B] {f g : A → B}
    (h : Fast f) (e : ∀ x, f x=g x) : Fast g := funext e ▸ h
theorem name_fast : Fast name := by
  have K := Fast.op (@Atom.tag Bits) Physical.Real.tag (.num 3) (by intro x;cases x <;>simp)
  have U := Fast.op (@Atom.edgeData Bits) Physical.Real.edgeData .var (by intro x;cases x <;>simp <;> omega)
  have V := Fast.op (Atom.point ([] : Bits)) (Physical.Real.point []) .var (by intro x;cases x <;>simp <;>omega)
  apply pointwise ((K.eq (const 0)).branch (const []) ((K.eq (const 1)).branch (const [false])
    ((K.eq (const 2)).branch ((const true).push U.encode) ((const false).push ((const false).push V)))))
  intro z;cases z <;> rfl
theorem rename_fast (w : Word) : Fast (rename w) := by
  induction w with
  | nil => exact (name_fast.comp input.val).mk (const [])
  | cons c w ih => exact (name_fast.comp input.val).mk (input.kids.liftMap ih)
theorem insert_fast (p : Plan) : Fast (@Plan.insert LabelB p) := by
  induction p with
  | done => exact input
  | keep _ _ ih => exact input.val.mk (input.kids.liftMap ih)
  | skip _ _ ih => exact input.val.mk ih.one
theorem gadget_fast (k : Kind) : Fast (@gadget Bits k) := by
  have E : Fast (@edge Bits) := Fast.op .edge Physical.Real.edgeW (.add (.num 1) .var) (fun _ => Nat.le_refl _)
  have P : Fast (@pt Bits) := Fast.op .pt Physical.Real.pointW (.add (.num 1) .var) (fun _ => Nat.le_refl _)
  have L : Fast (@leaf Bits) := P.mk (const [])
  have F : Fast (@forced Bits) := P.mk L.one
  have D : Fast (@direct Bits k) := by
    cases k
    · exact P.mk F.one
    · exact P.mk F.one
    · exact P.mk (F.push (const [Tree.node (blank : LabelB) []]))
  have H : Fast (@distinguished Bits k) := by
    cases k
    · exact E.mk (input.liftMap F)
    · exact E.mk ((const blank).mk (input.liftMap L)).one
    · exact E.mk (input.liftMap F)
  have N : Fast (@edgeNode Bits k) := E.mk (input.liftMap D)
  exact (const blank).mk (((const star).mk ((const (extra k)).push (input.liftMap H))).push (input.liftMap N))

def store (f : Family) := pack (f.map pack)
def load (s : Bits) := (fields s).map fields
theorem reload (f : Family) : load (store f)=f := by
  simp [store,load,unpack,List.map_map,Function.comp_def]
def goodFamily (f : Family) :=
  !(decide (f=[])) && decide (uniq f=f) &&
    f.all (fun e => !(decide (e=[])) && decide (uniq e=e))
theorem family_iff (f : Family) : goodFamily f=true ↔ Well f := by
  simp [goodFamily,Well,clean,and_assoc]
def canonical (s : Bits) := decide (store (load s)=s) && goodFamily (load s)
def splitLang : Lang := fun s => canonical s=true ∧ ∃ p, Splits (load s) p
def normalize (s : Bits) : Family := if canonical s then load s else [[[]]]
theorem normal (s : Bits) : Well (normalize s) ∧
    ((∃ p, Splits (normalize s) p) ↔ splitLang s) := by
  unfold normalize splitLang;split
  · rename_i h;exact ⟨(family_iff _).mp (Bool.and_eq_true _ _|>.mp h).2,by simp [h]⟩
  · rename_i h
    have no : ¬∃ p : Bits → Bool, Splits [[[]]] p := by
      simp [Splits]
    exact ⟨by simp [Well],by simp [no,h]⟩
theorem split_store {f : Family} (h : Well f) : splitLang (store f) ↔ ∃ p, Splits f p := by
  simp [splitLang,canonical,reload,family_iff,h]
theorem store_fast : Fast store := (input.liftMap input.encode).encode
theorem load_fast : Fast load := input.splitBits.liftMap input.splitBits
theorem goodFamily_fast : Fast goodFamily := by
  unfold goodFamily
  apply Fast.andB
  · exact (input.eq (const [])).flip.andB (input.nub.eq input)
  · apply Fast.all input
    exact (input.snd.eq (const [])).flip.andB (input.snd.nub.eq input.snd)
theorem canonical_fast : Fast canonical :=
  ((store_fast.comp load_fast).eq input).andB (goodFamily_fast.comp load_fast)
theorem normalize_fast : Fast normalize := canonical_fast.branch load_fast (const [[[]]])

theorem split_reduce (w : Word) (h : Hard w) :
    Karp (negate splitLang) (accepts w) := by
  obtain ⟨k,p,e⟩ := hard_tree w h
  refine ⟨_,(write_fast w).comp ((rename_fast w).comp ((insert_fast p).comp
    ((gadget_fast k).comp normalize_fast))),fun s => ?_⟩
  obtain ⟨u,v⟩ := normal s
  obtain ⟨j,_,a⟩ := e Bits (normalize s) u
  rw [written (rename_ok _ _ j),rename_bad]
  exact not_congr (a.trans v).symm

def oneEnd (s : Bits) := checked (base .first) s=true ∧
    deadEnds (base .first) (parse (base .first) s)=1

theorem one_reduction (R : Lang) (h : ∀ s, oneEnd s → (R s ↔ accepts (base .first) s)) :
    Karp (negate splitLang) R := by
  let w := base .first
  refine ⟨_,(write_fast w).comp ((rename_fast w).comp ((gadget_fast .first).comp normalize_fast)),fun s => ?_⟩
  obtain ⟨u,v⟩ := normal s
  let t := gadget .first (normalize s)
  have j := rename_ok w t (Gadget.proper .first _ u)
  have o : oneEnd (write w (rename w t)) :=
    ⟨(parse_ok _ _).mpr ⟨_,j,rfl⟩,by rw [roundtrip j,rename_dead];exact one_dead _ u⟩
  rw [h _ o,written j,rename_bad]
  exact not_congr ((base_split .first _).trans v).symm
end BitModel
