import Paper.Tableau
namespace BitModel.Tape
open Fast QP
set_option autoImplicit false

variable {X : Type} [SizeOf X] [Physical.Wire X]
theorem bound_fast {p} (h : Bound p) : Fast p := by
  induction h with
  | var => exact input
  | num => exact const _
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
theorem unary_fast : Fast unary := input.upto.liftMap (const true)
theorem key_fast (b : Bool) {t i j : X → Nat} (ht : Fast t) (hi : Fast i) (hj : Fast j) :
    Fast (fun x => key b (t x) (i x) (j x)) :=
  (const b).push ((unary_fast.comp ht).push ((unary_fast.comp hi).push (unary_fast.comp hj).one)).encode
theorem take_fast {t : X → Nat} {a : X → Act} (ht : Fast t) (ha : Fast a) :
    Fast (fun x => takeKey (t x) (a x)) := key_fast _ ht ha.fst ha.snd
theorem instr_fast (m : Machine) : Fast (instr m) :=
  (const m).get input.snd (const _)
theorem initial_fast {f : X → Bits} {i : X → Nat} (h : Fast f) (k : Fast i) :
    Fast (fun x => initial (f x) (i x)) :=
  (h.liftMap (input.branch (const 2) (const 1))).get k (const 0)
theorem options_fast (m : Machine) : Fast (options m) := by
  unfold options
  apply Fast.bind input.upto
  apply Fast.map (const _)
  exact input.fst.snd.pair input.snd
theorem only_fast {b : X → Bool} {c : X → Clause} (h : Fast b) (k : Fast c) :
    Fast (fun x => only (b x) (c x)) := h.branch k.one (const [])
theorem permit_fast (m : Machine) {T t : X → Nat} {a : X → Act}
    (H : Fast T) (h : Fast t) (A : Fast a) :
    Fast (fun x => permit m (T x) (t x) (a x)) := by
  have r := (instr_fast m).comp A
  exact ((h.eq (const 0)).flip.orB ((A.fst.eq (const 0)).andB (r.fst.eq (const 0)))).andB
    (((h.plus (const 1)).eq H).flip.orB (r.snd.snd.fst.eq (const 1)))
theorem follows_fast (m : Machine) {a b : X → Act} (A : Fast a) (B : Fast b) :
    Fast (fun x => follows m (a x) (b x)) := by
  have r := (instr_fast m).comp A
  have next := r.snd.snd.snd.snd.branch (A.fst.plus (const 1)) (A.fst.minus (const 1))
  exact (B.fst.eq next).andB (((instr_fast m).comp B).fst.eq r.snd.snd.fst)
theorem update_fast (m : Machine) {t i s : X → Nat} {a : X → Act}
    (h : Fast t) (A : Fast a) (I : Fast i) (S : Fast s) :
    Fast (fun x => update m (t x) (a x) (i x) (s x)) := by
  have r := (instr_fast m).comp A
  have u := (take_fast h A).pair (const false)
  have v := (key_fast false h I S).pair (const false)
  have z := (key_fast false (h.plus (const 1)) I
    ((I.eq A.fst).branch r.snd.snd.snd.fst S)).pair (const true)
  exact (only_fast ((I.eq A.fst).andB (S.eq r.snd.fst).flip) (u.push v.one)).cat
    (u.push (v.push z.one)).one

theorem req_fast (m : Machine) {T t : X → Nat} {a : X → Act}
    (H : Fast T) (h : Fast t) (A : Fast a) :
    Fast (fun x => requirements m (T x) (t x) (a x)) := by
  unfold requirements
  apply Fast.cat
  · apply Fast.cat (only_fast (permit_fast m H h A).flip ((take_fast h A).pair (const false)).one)
    apply Fast.bind ((options_fast m).comp H)
    apply only_fast
    · exact ((((h.plus (const 1)).eq H).flip.comp input.fst).andB
        (follows_fast m (A.comp input.fst) input.snd).flip)
    · exact (((take_fast h A).comp input.fst).pair (const false)).push
        ((take_fast ((h.plus (const 1)).comp input.fst) input.snd).pair (const false)).one
  · apply Fast.bind H.upto
    apply Fast.bind (const _)
    exact update_fast m (h.comp input.fst.fst) (A.comp input.fst.fst) input.fst.snd input.snd

theorem tableau_fast (m : Machine) {p : Nat → Nat} (h : Bound p) :
    Fast (fun x : Bits => tableau m x (p x.length+1)) := by
  have H : Fast (fun x : Bits => p x.length+1) := ((bound_fast h).comp input.len).plus (const 1)
  unfold tableau
  apply Fast.cat
  · apply Fast.bind H.upto
    exact ((key_fast false (const 0) input.snd (initial_fast input.fst input.snd)).pair (const true)).one.one
  · apply Fast.bind H.upto
    have opt : Fast (fun z : Bits × Nat => options m (p z.1.length+1)) :=
      (options_fast m).comp (H.comp input.fst)
    apply Fast.cat
    · apply Fast.one
      apply Fast.map opt
      exact (take_fast input.fst.snd input.snd).pair (const true)
    · apply Fast.bind opt
      exact req_fast m (H.comp input.fst.fst) input.fst.snd input.snd

theorem split_hard (L : Lang) (h : Recognizes L) : Karp L splitLang := by
  obtain ⟨m,p,b,e⟩ := h
  exact compile_clauses (tableau_fast m b) (fun x => (e x).trans (cook _ _ _))
end BitModel.Tape
