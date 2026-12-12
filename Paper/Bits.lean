import Paper.Operators
namespace BitModel
open QP
set_option autoImplicit false
abbrev BT := Tree Bits
abbrev Lang := Bits → Prop
def negate (L : Lang) : Lang := fun x => ¬ L x
def Decides (L : Lang) := ∃ d : Bits → Bool, Fast d ∧ ∀ x, d x=true ↔ L x
def Certificates (L : Lang) := ∃ (d : Bits × Bits → Bool) (p : Nat → Nat),
  Fast d ∧ Bound p ∧ ∀ x, L x ↔ ∃ y, y.length ≤ p x.length ∧ d (x,y)=true
def Karp (L R : Lang) := ∃ f : Bits → Bits, Fast f ∧ ∀ x, L x ↔ R (f x)
theorem Karp.thenK {L M R : Lang} (a : Karp L M) (b : Karp M R) : Karp L R := by
  obtain ⟨f,h,e⟩ := a; obtain ⟨g,k,i⟩ := b
  exact ⟨_,k.comp h,fun x => (e x).trans (i _)⟩
theorem Karp.flip {L M : Lang} (a : Karp L M) : Karp (negate L) (negate M) := by
  obtain ⟨f,h,e⟩ := a
  exact ⟨_,h,fun x => not_congr (e x)⟩

-- A bit string names a nonnegative integer by prefixing a leading 1
-- and subtracting one. No arithmetic on an identifier is necessary.
def write : Word → BT → Bits
  | [],t => pack [t.val]
  | _::w,t => pack (t.val::t.kids.map (write w))
def parse : Word → Bits → BT
  | [],s => .node ((fields s).getD 0 []) []
  | _::w,s => .node ((fields s).getD 0 []) ((fields s).tail.map (parse w))
def legal : Word → BT → Bool
  | [],t => t.kids.isEmpty
  | _::w,t => let l := t.kids.map Tree.val;
               decide (uniq l = l) && t.kids.all (legal w)
def checked (w : Word) (x : Bits) :=
  decide (write w (parse w x) = x) && legal w (parse w x)
def accepts (w : Word) : Lang := fun x =>
  ∃ t : BT, Proper w t ∧ write w t=x ∧ ¬Bad w t

theorem uniq_done {A : Type} [DecidableEq A] {l : List A} (h : l.Nodup) : uniq l = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.nodup_cons] at h;rw [uniq,ite_eq_right h.1,ih h.2]
theorem clean {A : Type} [DecidableEq A] (l : List A) : uniq l=l ↔ l.Nodup :=
  ⟨fun e => e ▸ unique l,uniq_done⟩
theorem legal_iff (w : Word) (t : BT) : legal w t=true ↔ Proper w t := by
  induction w generalizing t with
  | nil => simp [legal,Proper]
  | cons c w ih => simp [legal,Proper,clean,ih]
theorem roundtrip {w : Word} {t : BT} (h : Proper w t) : parse w (write w t)=t := by
  induction w generalizing t with
  | nil =>
    cases t with | node x ts =>
      change ts=[] at h
      subst ts;rw [write,parse,unpack];rfl
  | cons c w ih =>
    rw [write,parse,unpack]
    have e : (t.kids.map (write w)).map (parse w) = t.kids := by
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) (fun y hy => ih (by rw [Proper] at h;exact h.2 y hy))).trans (List.map_id _)
    simp only [List.tail_cons,e]; cases t; rfl
theorem parse_ok (w : Word) (x : Bits) :
    checked w x=true ↔ ∃ t, Proper w t ∧ write w t=x := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,legal_iff]
  exact ⟨fun h => ⟨_,h.2,h.1⟩,by rintro ⟨t,h,rfl⟩; rw [roundtrip h];exact ⟨rfl,h⟩⟩
theorem meaning (w : Word) (x : Bits) :
    accepts w x ↔ checked w x=true ∧ ¬ Bad w (parse w x) := by
  rw [accepts,parse_ok]
  constructor
  · rintro ⟨t,h,rfl,k⟩;rw [roundtrip h];exact ⟨⟨_,h,rfl⟩,k⟩
  · rintro ⟨⟨t,h,rfl⟩,k⟩;rw [roundtrip h] at k;exact ⟨_,h,rfl,k⟩
theorem written {w : Word} {t : BT} (h : Proper w t) :
    accepts w (write w t) ↔ ¬Bad w t := by
  rw [meaning,parse_ok,roundtrip h];exact and_iff_right ⟨_,h,rfl⟩

open Fast
theorem write_fast (w : Word) : Fast (write w) := by
  induction w with
  | nil => exact (Fast.input.val.one).encode
  | cons c w ih => exact (input.val.push (input.kids.liftMap ih)).encode
theorem parse_fast (w : Word) : Fast (parse w) := by
  have v := input.splitBits.get (const 0) (const [])
  induction w with
  | nil => exact v.mk (const [])
  | cons c w ih => exact v.mk (input.splitBits.tail.liftMap ih)
theorem legal_fast (w : Word) : Fast (legal w) := by
  induction w with
  | nil =>
    have e : legal [] = fun t => decide (t.kids.length = 0) := by
      funext t;cases t with | node a l => cases l <;> rfl
    rw [e];exact input.kids.len.eq (const 0)
  | cons c w ih =>
    have l : Fast (fun t : BT => t.kids.map Tree.val) := input.kids.liftMap input.val
    exact (l.nub.eq l).andB (input.kids.all (g:=fun _ => legal w) (ih.comp input.snd))
theorem checked_fast (w : Word) : Fast (checked w) :=
  (((write_fast w).comp (parse_fast w)).eq input).andB ((legal_fast w).comp (parse_fast w))
theorem malformed (w : Word) : Decides (fun s => ¬∃ t, Proper w t ∧ write w t=s) ∧
    ∀ s, (¬∃ t, Proper w t ∧ write w t=s) → ¬ accepts w s := by
  exact ⟨⟨_,(checked_fast w).flip,by intro x; simp [← parse_ok]⟩,
    fun s h a => h ((parse_ok w s).mp ((meaning _ _).mp a).1)⟩

theorem labels_fast (w : Word) : Fast (@labels Bits w) := by
  induction w with
  | nil => exact input.val.one
  | cons c w ih =>
    change Fast (fun t : BT => t.kids.flatMap (labels w))
    apply Fast.bind input.kids
    exact ih.comp input.snd
theorem cones_fast (w : Word) (b : Bool) : Fast (@cones Bits b w) := by
  induction w with
  | nil => exact input.val.one.one
  | cons c w ih =>
    by_cases e : mode b c=b
    · simp only [show (@cones Bits b (c::w)) = fun t => [labels (c::w) t] by funext t;simp [cones,e]]
      exact (labels_fast _).one
    · rw [show (@cones Bits b (c::w)) = fun t => t.kids.flatMap (cones b w) by funext t;simp [cones,e]]
      apply Fast.bind input.kids
      exact ih.comp input.snd

variable {X : Type} [SizeOf X] [Physical.Wire X]
theorem eval_fast (w : Word) (b : Bool) (t : X → BT) (p : X → Bits → Bool)
    (ht : Fast t) (hp : Fast (fun z : X × Bits => p z.1 z.2)) :
    Fast (fun x => test w b (t x) (p x)) := by
  induction w generalizing X with
  | nil => exact hp.comp (input.pair ht.val)
  | cons c w ih =>
    have h := ih (fun z : X × BT => z.2) (fun z => p z.1)
      input.snd (hp.comp (input.fst.fst.pair input.snd))
    simp only [test,foldQ]
    cases mode b c
    · exact ht.kids.any (g:=fun x s => test w b s (p x)) h
    · exact ht.kids.all (g:=fun x s => test w b s (p x)) h

theorem sep_fast (w : Word) (t : X → BT) (p : X → Bits → Bool)
    (ht : Fast t) (hp : Fast (fun z : X × Bits => p z.1 z.2)) :
    Fast (fun x => separates w (t x) (p x)) :=
  (eval_fast w true t p ht hp).andB (eval_fast w false t p ht hp).flip

theorem candidate_fast (b : Bool) {f : X → List Bits} (hf : Fast f) :
    Fast (fun z : X × Bits => candidate b (f z.1) z.2) := by
  have h := ((hf.comp (input (A:=X × Bits)).fst).mem input.snd).branch (const b) (const (!b))
  suffices ∀ (v : X × Bits → Bool), (∀ z, v z=true ↔ z.2∈f z.1) →
      Fast (fun z => if v z then b else !b) → Fast (fun z : X × Bits => candidate b (f z.1) z.2) from
    this _ (by intro z; simp) h
  intro v hv k
  rwa [show (fun z : X × Bits => candidate b (f z.1) z.2) = (fun z => if v z then b else !b) by
    funext z;by_cases e : z.2∈f z.1 <;> simp [candidate,hv,e]]
theorem scan_fast (w : Word) (b : Bool) : Fast (fun t : BT => QP.scan w t b) := by
  unfold QP.scan
  apply Fast.any (cones_fast w b)
  exact sep_fast _ _ (fun z => candidate b z.2) input.fst (candidate_fast (X:= BT × List Bits) (f:=Prod.snd) b input.snd)
theorem easy_fast (w : Word) : Fast (@checkEasy Bits _ w) := by
  by_cases h : Triple w
  · rw [show (@checkEasy Bits _ w) = fun t => QP.scan w t true || QP.scan w t false by
      funext t;simp [checkEasy,h]]
    exact (scan_fast w true).orB (scan_fast w false)
  · rw [show (@checkEasy Bits _ w) = fun t => separates w t (fun _ => true) ||
        separates w t (fun _ => false) by funext t;simp [checkEasy,h]]
    exact (sep_fast _ _ (fun _ _ => true) input (const true)).orB
      (sep_fast _ _ (fun _ _ => false) input (const false))

theorem easy_binary (w : Word) (h : ¬Hard w) : Decides (accepts w) := by
  refine ⟨_,(checked_fast w).andB ((easy_fast w).comp (parse_fast w)).flip,?_⟩
  intro x
  rw [meaning,Bool.and_eq_true]
  apply and_congr_right
  intro j
  obtain ⟨t,k,rfl⟩ := (parse_ok _ _).mp j
  rw [roundtrip k]
  simp [Bad,← easy_decision (covered k) h]

theorem filter_bound (p : Bits → Bool) (l : List Bits) : sizeOf (l.filter p) ≤ sizeOf l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => rw [List.filter_cons];split <;> simp only [List.cons.sizeOf_spec] <;> omega

theorem binary_upper (w : Word) : Certificates (negate (accepts w)) := by
  have f := (labels_fast w).comp (parse_fast w)
  obtain ⟨_,_,p,_,b,h⟩ := f
  have B := b.sub (Bound.add (.num 1) (.mul (.num 2) .var))
  have chk := ((checked_fast w).comp (input (A:=Bits × Bits)).fst).flip.orB
    (sep_fast w _ (fun z => candidate true (fields z.2)) ((parse_fast w).comp input.fst)
      (candidate_fast _ input.snd.splitBits))
  refine ⟨_,_,chk,B,?_⟩
  intro x
  simp only [negate,meaning, Bool.or_eq_true, Bool.not_eq_true',Bool.eq_false_iff]
  by_cases k : checked w x = true
  · simp [k]
    constructor
    · rintro ⟨v,hv⟩
      let l := (labels w (parse w x)).filter v
      refine ⟨pack l,?_,?_⟩
      · have e := (h x).2
        rw [bit_length] at e
        exact Nat.le_trans (pack_bound _) (Nat.le_trans (filter_bound _ _) e)
      · rw [unpack,sep_side _ _ _ true]
        have eq (a) (i : a ∈ labels w (parse w x)) : candidate true l a = v a := by
          cases e : v a <;> simp [candidate,l,i,e]
        rw [sep_side _ _ _ true] at hv
        exact ⟨tmono (fun a i => by rw [eq a i];exact id) hv.1,
          tmono (fun a i => by rw [eq a i];exact id) hv.2⟩
    · exact fun ⟨_,_,e⟩ => ⟨_,e⟩
  · exact iff_of_true (fun a => k a.1) ⟨[],Nat.zero_le _,.inl k⟩
end BitModel
