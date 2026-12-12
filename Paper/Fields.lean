import Paper.Scan
namespace Physical
open BitModel
set_option autoImplicit false

theorem frame_inj {x y z t : Bits} (h : frame x y=frame z t) : x=z ∧ y=t := by
  have e := congrArg fields h
  simp only [frame,scan_quote,List.cons.injEq] at e
  rw [e.1] at h
  exact ⟨e.1,List.append_cancel_left h⟩

/-- Append two delimiters so even a truncated escape has a first field. -/
theorem padded (l : Bits) : ∃ x y, l++[false,false]=frame x y ∧
    ((y.length < 2 ∧ fields l=[]) ∨ ∃ t, y=t++[false,false] ∧ l=frame x t) := by
  induction l using fields.induct with
  | case1 => exact ⟨[],[false],rfl,.inl ⟨by decide,rfl⟩⟩
  | case2 => exact ⟨[false],[],rfl,.inl ⟨by decide,rfl⟩⟩
  | case3 l ih => exact ⟨[],l++[false,false],rfl,.inr ⟨l,rfl,rfl⟩⟩
  | case4 b l e ih | case5 b l u v e ih =>
    obtain ⟨x,y,h,r⟩ := ih
    refine ⟨b::x,y,by simp [frame,quoteBits] at *;exact h,?_⟩
    rcases r with ⟨k,i⟩|⟨t,j,z⟩
    · exact .inl ⟨k,by simp [fields,i]⟩
    · exact .inr ⟨t,j,by rw [z]; rfl⟩
noncomputable def left (l : Bits) := Classical.choose (padded l)
noncomputable def right (l : Bits) := Classical.choose (Classical.choose_spec (padded l))
theorem pad_ok (l : Bits) : l++[false,false]=frame (left l) (right l) ∧
    (((right l).length < 2 ∧ fields l=[]) ∨ ∃ t, right l=t++[false,false] ∧ l=frame (left l) t) :=
  Classical.choose_spec (Classical.choose_spec (padded l))
def cutTwo (t : Bits) := t.reverse.tail.tail.reverse
noncomputable def remain (l : Bits) := cutTwo (right l)
noncomputable def extract (l : Bits) := if (right l).tail=[] then [] else quoteBits (left l)
theorem step_canon (l : Bits) :
    pack (fields l) = extract l ++ pack (fields (remain l)) ∧
     (l≠[] → (remain l).length < l.length) := by
  rcases (pad_ok l).2 with ⟨a,b⟩|⟨t,j,h⟩
  · have r : (right l).tail=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_tail];omega)
    have i : remain l=[] := List.eq_nil_of_length_eq_zero (by simp [remain,cutTwo];omega)
    simp [extract,r,b,i,fields,pack];intro e;cases l <;>simp_all
  · have z : remain l=t := by simp [remain,j,cutTwo]
    have i : (right l).tail≠[] := by intro k;have := congrArg List.length k;simp [j] at this
    have a : fields l=left l :: fields t := by
      calc fields l = fields (frame (left l) t) := congrArg fields h
           _ = _ := scan_quote _ _
    rw [z,a,extract,ite_eq_right i]
    exact ⟨rfl,fun _ => by have := congrArg List.length h;rw [frame_len] at this;omega⟩

namespace Poly
variable {X A C : Type} {u v : X → Bits}
theorem canon (p : Poly u v) : Poly u (fun x => pack (fields (v x))) := by
  have s : Poly (fun l : Bits => l) (fun l => frame (left l) (right l)) :=
    (input.cat (const [false,false])).replace (fun l => (pad_ok l).1)
  have e : Poly (fun l : Bits => l) extract :=
    by unfold extract; simpa using (s.rest.tail.eq (const [])).casesOf (const []) s.first.quote
  have n : Poly (fun l : Bits => l) remain := s.rest.rev.tail.tail.rev
  suffices h : Poly (fun l : Bits => l) (fun l => pack (fields l)) from p.thenP (h.re v)
  refine scan Option.isSome (fun l : {l : Bits // l≠[]} => l.val) (fun l => remain l.val)
    (fun l => extract l.val) ?_ (fun y => (step_canon _).2 y.property) (fun y => (step_canon _).1)
    (e.re Subtype.val) (n.re Subtype.val) ?_
  · intro x h;exact ⟨⟨x,by rintro rfl;contradiction⟩,rfl⟩
  · apply (const []).replace
    rintro ⟨l,h⟩;cases l <;> first | rfl | contradiction

/-- Process successive fields with access to a fixed context and to the remaining fields. -/
theorem collect (c : C → Bits) (a : A → Bits) (f : C → List A → Bits)
    (d : C → A → List A → Bits)
    (nil : ∀ s, f s []=[]) (cons : ∀ s x t, f s (x::t)=d s x t ++ f s t)
    (h : Poly (fun z : C × A × List A => frame (pack ((z.2.1::z.2.2).map a)) (c z.1))
      (fun z => d z.1 z.2.1 z.2.2)) :
    Poly (fun z : C × List A => frame (pack (z.2.map a)) (c z.1)) (fun z => f z.1 z.2) := by
  refine scan (fun k => k.getD false) (fun z : C × A × List A => (z.1,z.2.1::z.2.2))
    (fun z => (z.1,z.2.2)) (fun z => d z.1 z.2.1 z.2.2) ?_ ?_ (fun z => cons _ _ _) h ?_ ?_
  · rintro ⟨s,_|⟨x,t⟩⟩ e
    · contradiction
    · exact ⟨(s,x,t),rfl⟩
  · rintro ⟨s,x,t⟩
    change (frame (pack (t.map a)) (c s)).length < (frame (frame (a x) (pack (t.map a))) (c s)).length
    simp;omega
  · have w : Poly (fun z : C × A × List A => frame (pack ((z.2.1::z.2.2).map a)) (c z.1))
        (fun z => frame (frame (a z.2.1) (pack (z.2.2.map a))) (c z.1)) := input
    exact w.first.rest.pair w.rest
  · apply (const []).replace
    rintro ⟨⟨s,_|⟨x,t⟩⟩,e⟩
    · exact (nil s).symm
    · have u : ∀ w q, live (fun k => k.getD false) (frame (frame (a x) w) q)=true := by
        intro w q;cases a x <;>rfl
      exact (Bool.false_ne_true (e.symm.trans (u (pack (t.map a)) (c s)))).elim

def elems (a : A → Bits) (l : List A) := pack (l.map a)
theorem traverse {l : X → List A} {a : A → Bits} (s : Poly u (fun x => elems a (l x)))
    (g : X → A → Bits)
    (h : Poly (fun z : X × A => frame (u z.1) (a z.2)) (fun z => g z.1 z.2)) :
    Poly u (fun x => (l x).flatMap (g x)) := by
  apply (s.pair input).thenP
  apply (collect u a (fun x l => l.flatMap (g x)) (fun x v _ => g x v)
    (fun _ => rfl) (fun _ _ _ => rfl) ?_).re (fun x => (x,l x))
  have w : Poly (fun z : X × A × List A =>
      frame (pack ((z.2.1::z.2.2).map a)) (u z.1))
      (fun z => frame (frame (a z.2.1) (pack (z.2.2.map a))) (u z.1)) := input
  exact (w.rest.pair w.first.first).thenP (h.re (fun z : X × A × List A => (z.1,z.2.1)))
end Poly
end Physical
