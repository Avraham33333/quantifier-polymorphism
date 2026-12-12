# Quantifier Polymorphism over Mathematical Scopes

Lean 4 companion to *When Does a Change of Quantifiers Preserve Truth?* by Avraham Yair Negozio, revision 7.

## Reproduce

Unpack the project and run the following commands in the directory containing `lakefile.toml`. Lean 4.19.0 is pinned in `lean-toolchain`. The only imports outside this project come from Lean's standard distribution. With the toolchain already available, no further downloads are needed.

```sh
lake build
lake env lean Examples.lean
```

The first command checks the proof modules and prints the axiom dependencies of all 204 named theorems, including helper lemmas. The second runs the opening example, the one-edge reduction and the triangle. It is silent on success. To inspect everything in a single file, run `lean Standalone.lean` with the pinned toolchain. This file is a concatenation of the same proofs in dependency order. For a short introduction, `QuantifierPolymorphism/Core.lean` also compiles by itself.

## Reading the statements

All names below are in namespace `QP`. A guard takes the list of previous values and a proposed value. `down` and `tailP` fix the next coordinate. `Phi` evaluates the remaining prefix. Lists follow declaration order, and indices start at zero. A word uses `U` for two universals, `E` for two existentials and `C` for a universal on the left and an existential on the right. `Gap` means left true and right false. On the final-value problem, `checkEasy` and `certificate` return true for a failure of validity.

| Paper | Modules | Main declarations |
|---|---|---|
| Definitions 1–2 and Lemma 4 | Core | `Scope`, `Legal`, `Phi`, `allExists`, `allForall`, `duality`, `mono` |
| Theorem 5 | Witness, Sizes | `fixed_pair`, `width_bound`, `d_size`, `w_size` |
| Lemma 6 | Depth | `depth_start`, `constants` |
| Theorem 7 | Depth, Lower | `least_upper`, `clash`, `least_support` |
| Corollary 8 | Core | `Ser`, `local_preservation`, `uniform_preservation` |
| Section 5 and Proposition 9 | Applications | `reuse`, `deletion`, `conditioned`, `conditional`, `planning`, `scenario_full` |
| Proposition 10 | Tables | `solve`, `prefix_algorithm`, `overhead` |
| Theorem 11 | Patterns, Decision, Gadget, Classification | `coverage`, `minimum`, `final_value`, `certifies`, `easy_decision`, `polynomial`, `Gadget.one_dead`, `hard_tree` |
| Corollary 12 | Chains, Modal, Definable, Reduction, Frames, Game | `positive`, `split_reduction`, `Ring.parity`, `Game.compareFO`, `finite_boundary` |
| Theorem 13 | Unary, Applications | `Small.obstruction`, `unary_boundary`, `constant_uniform` |

## Scope of verification

`Test` and `Open` are syntax for restricted first-order formulas over the ordered guards. The input guards and targets are interpreted by their truth predicates. The construction is independent of the carrier and uses no data values as parameters. The core proofs also work on empty carriers. `Sufficient` uses the paper's nonempty-carrier convention.

For the explicit trees Lean checks the algorithms, the bound on the number of visits in the two passes, certificate length, candidate counts and a polynomial scan budget. It checks the reductions, their node bounds, and the one-dead-end count. The paper uses constant-time label operations, standard complexity theory and the cited NP-completeness of Set Splitting externally. The project does not formalize a machine model, compiler running time, or that cited theorem. The proof of the finite first-order boundary is independent of those complexity facts. It compares layered frames directly using a bounded-rank back-and-forth argument. The unary obstruction uses binary guards on three elements and a symmetry fixing the distinguished point.

`Axioms.txt` records the results of `#print axioms`. The only dependencies are `propext`, `Classical.choice` and `Quot.sound`. The artifact was developed with OpenAI Codex in ChatGPT in December 2026. It checks formal statements. Comparing them with the paper remains part of reviewing the result.
