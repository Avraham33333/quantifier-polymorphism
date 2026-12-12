import Paper.Simulation
import Paper.Verifier
namespace ClassicalTM
open BitModel Fast
set_option autoImplicit false
def part (x : Bits) (n : Nat) := (List.range n).map (fun i => x.getD i false)
theorem part_ok {x : Bits} {n : Nat} (h : n ≤ x.length) : part x n=x.take n := by
  apply List.ext_getElem
  · simp [part,Nat.min_eq_left h]
  · intro i a b
    have j : i<n := by simpa [part] using a
    simp [part,List.getD,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le j h)]
def paddedCheck (d : Bits × Bits → Bool) (z : Bits × Bits) : Bool :=
  (List.range (z.2.length+1)).any (fun i => d (z.1,part z.2 i))
theorem padded_fast {d : Bits × Bits → Bool} (h : Fast d) : Fast (paddedCheck d) := by
  have p : Fast (fun z : Bits × Nat => part z.1 z.2) := by
    apply Fast.map input.snd.upto
    exact input.fst.fst.get input.snd (const false)
  unfold paddedCheck
  apply Fast.any (input.snd.len.plus (const 1)).upto
  exact h.comp (input.fst.fst.pair (p.comp (input.fst.snd.pair input.snd)))

theorem padding (d : Bits × Bits → Bool) (x : Bits) (n : Nat) :
    (∃ y : Bits, y.length≤n ∧ d (x,y)=true) ↔
    (∃ y : Bits, y.length=n ∧ paddedCheck d (x,y)=true) := by
  simp only [paddedCheck,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨y,l,h⟩
    let z := y ++ List.replicate (n-y.length) false
    have e : z.length=n := by simp [z];omega
    refine ⟨z,e,y.length,by omega,?_⟩
    rw [part_ok (show y.length≤z.length by omega)]
    simpa [z] using h
  · rintro ⟨y,rfl,i,k,h⟩
    exact ⟨_,by simp [part];omega,h⟩

theorem exact_member {L : Lang} (h : Certificates L) : Exact L := by
  obtain ⟨d,q,f,b,g⟩ := h
  obtain ⟨m,p,c,r⟩ := Physical.verifier (padded_fast f) b
  refine ⟨m,p,q,c,b,fun x y e => (r x y (Nat.le_of_eq e)).1,fun x => ?_⟩
  rw [g,padding]
  exact exists_congr (fun y => and_congr_right (fun e => (r x y (Nat.le_of_eq e)).2.symm))
theorem member {L : Lang} (h : Certificates L) : NP L := by
  obtain ⟨d,q,f,b,g⟩ := h
  obtain ⟨m,p,c,r⟩ := Physical.verifier f b
  refine ⟨m,p,q,c,b,fun x y e => (r x y e).1,fun x => ?_⟩
  rw [g]
  exact exists_congr (fun y => and_congr_right (fun e => (r x y e).2.symm))

theorem many {L R : Lang} (h : BitModel.Karp L R) : ClassicalTM.Karp L R := by
  obtain ⟨f,k,g⟩ := h
  exact ⟨f,Physical.compute k,g⟩
end ClassicalTM
