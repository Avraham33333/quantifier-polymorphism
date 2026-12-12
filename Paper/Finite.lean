module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public def Option.orElseD {A : Type} (u v : Option A) := match u with | some a => some a | none => v
