# Quantifier Polymorphism over Mathematical Scopes

**Lean companion for manuscript revision 8**  
*When Does a Change of Quantifiers Preserve Truth?* · Avraham Yair Negozio · 12 December 2026

The companion formalizes ordered scopes and the preservation problem. It constructs a first-order separator, proves its least guaranteed support, and checks the algorithm that returns a marked tree on failure. For final-value predicates it classifies finite relational encodings, importing the Lean proof that Set Splitting is NP-complete. The article gives a separate polynomial-time many-one proof for binary encodings of explicit trees.

## Run the proofs

Run these commands at the repository root with elan and the pinned Lean 4.36.0 toolchain.

```sh
lake build
lake env lean Examples.lean
lake env lean audit/Contract.lean
lake env lean audit/AllAxioms.lean
```

Lake resolves the pinned dependencies on first use. If Mathlib is missing its build cache, run `lake exe cache get`. The full project needs Mathlib and the descriptive-complexity library described by [Senellart and Gnatenko](https://doi.org/10.48550/arXiv.2609.18261). The separate file `Standalone.lean` needs only the pinned Lean distribution. Run `lean Standalone.lean` to check its 215 theorems, including Proposition 10. The complexity classification in `Paper/Machine.lean` requires the full project.

## Where to start

| Manuscript | Entry points | What to check |
|---|---|---|
| Definitions 1 and 2, pp. 2–3 | QP.Scope, Legal, Phi, run, mode | A guard can inspect only the past and the current value. Positions start at zero. |
| Example 3, p. 3 | Illustrations.placement | Two scopes agree on length-two legal histories and disagree on the mixed claim. |
| Lemma 4, p. 3 | QP.allExists, allForall, duality, mono | Boundary cases, complements and monotonicity. |
| Theorem 5, p. 4 | QP.fixed_pair, width_bound, d_size, w_size. GuardLanguage.uniformFO | Ordinary formulas for the decision and the separator are fixed before the structure. |
| Lemma 6, p. 6 | QP.constants, depth_pos | A zero threshold suffices for a constant separator. |
| Theorem 7, p. 6 | QP.least_support, least_upper, clash, depth_start | Every necessary position can be forced on a two-element carrier even if all others are visible. |
| Corollary 8, p. 7 | QP.local_preservation, uniform_preservation | Only legal histories require extensions. |
| Section 5, pp. 7–9 | QP.reuse, deletion, conditioned, conditional, planning | Scope reuse, deletion, conditional targets and the unrestricted planning comparison. |
| Proposition 9, p. 8 | QP.scenario_full | The replacement decision may depend on the original decision. |
| Illustrations, pp. 7–9 | Illustrations.intermediate, extremes. Clustering.change_only_X | Both calculus claims and both sides of the clustering example with a fixed target. |
| Proposition 10, pp. 9–10 | QP.Cost.returned, linear_witness, solve_cost | The returned bit reports failure. Reading the marked prefix set itself yields a separating predicate exactly on failure. |
| Theorem 11, pp. 10–11, 13–14 | Verification.finalValues, machineBounds, tableMeaning, decoded_one | All fixed words, the two upper bounds, the hardness promise, minimum length and the EUEC restriction. |
| Corollary 12, p. 12 | QP.positive, Game.negative, finite_boundary | Direct finite-frame proof without a complexity separation. |
| Theorem 13, p. 15 | QP.constant_uniform, Small.obstruction, unary_boundary | Uniform upper bound for all scopes and a three-element binary-guard counterexample. |

The project indexes all 291 explicitly named proof declarations, including auxiliary lemmas, by file and line in `audit/names.tsv`. The number counts named results in the proof modules. It excludes automatically generated declarations, the companion test scripts and imported results.

## What the definitions mean

A history is a list in declaration order. A word uses U for two universals, E for two existentials, and C for a universal on the left and an existential on the right. A true first bit of the solver means that the implication **fails**. The core semantics work even on an empty carrier. The support test quantifies over nonempty carriers, and the complexity framework uses finite nonempty structures. The depth cutoff concerns all subsets of positions, including sets with gaps.

In `Paper/Guards.lean`, the guard at zero-based position n is an ordinary formula with n + 1 variable slots. The preceding n slots read the past, and the last reads the proposed value. A sequence of guards supplies formulas at every depth. Evaluation of the word uses its finite initial segment. The returned witness has variable type `Fin r`. The size estimates charge the original restricted syntax and given guard weights. They do not measure the implementation overhead of Mathlib's internal representation.

In `Paper/Cost.lean`, a transition handles a fixed-size record or one list cell. Each recursive call and traversal is charged. The model uses constant-time word operations on node and label identifiers, pointers, remaining depth, and Boolean fields. With N equal to word length plus nodes plus edges, the upward pass costs at most 9 × (nodes + edges), the downward pass at most 2 × (nodes + edges), and the final combination costs one transition. The bound of 12N includes producing the marked prefix tree. It assumes the explicit tree is already provided. It excludes parsing, machine-specific timing, and conversion to a list of separately copied complete paths.

## Theorem 11 and its dependencies

`Verification.finalValues` uses the finite-structure definitions in [descriptive-complexity at 19bdd981](https://github.com/PierreSenellart/descriptive-complexity/tree/19bdd9812629150f53a5e6a3f918462e2c99a0a7). The proof imports the theorem `DescriptiveComplexity.setSplitting_NP_complete`. The axiom report and the empty-environment replay explicitly include that theorem.

| Step | Checked declaration | Role |
|---|---|---|
| Define failure | Verification.inNP, inCoNP | One unary relation supplies shared final bits. Its existence witnesses failure. |
| Easy inputs | Verification.easy | The positive first-order formula yields an ordered second-order Horn definition. |
| Source normalization | Verification.splitEquiv, totalRow | Non-family indices get harmless pairs and empty family members get unsplittable singletons. Every row has a successor. |
| Reduction | Verification.firstReduction, tree_output, transfer | First-order interpretations assemble the gadget and create distinct internal histories, with a shared record for each final value. |
| Decode | Verification.proper, readTable, tableMeaning | Decoding yields sibling-distinct trees. The validity bit agrees with the original guard semantics. |
| Hard cases | Verification.hardOnTrees, hardness_one_stop, decoded_one | Hardness holds for every total problem agreeing on the promised inputs. The decoded EUEC tree has exactly one dead end. |
| Non-vacuity | Verification.bothAnswers, promised_examples | Every hard word admits both answers. The restricted EUEC outputs also realize both answers. |
| Machines | Verification.machineBounds | Failure reduces to bounded nondeterministic acceptance, easy validity to deterministic acceptance, and complemented nondeterministic acceptance reduces to hard validity. |

The table encoding identifies final values and allows unused records outside the distinguished rooted component. Each internal record has at most one parent. A child's id can serve as its earlier edge label, which is invisible to the final-value predicate. The proof for the list representation and its linear node bounds is in `QP.hard_tree`. The first-order reduction is a separate construction. The hardness statement applies to every total problem that agrees with validity on promised inputs. Membership applies to the specified total extension.

Here NP uses existential second-order definitions and PTIME uses ordered second-order Horn definitions. Hardness uses the dependency's relativized ordered first-order reductions. The explicit gadget uses an ordered first-order interpretation. In the checked acceptance problems the output structures encode both a machine and its unary time bound. This project does not prove a separate equivalence to a particular binary serialization with polynomial-time Karp reductions or a fixed compiled program. It uses no unproved capture hypothesis about strings.

## Reproduce the audit

Run the following in a Unix-like shell with Python 3.10 or newer and assertions enabled. The last command reruns the kernel on all imported declarations and can take several minutes.

```sh
sha256sum -c SOURCE.sha256
bash audit/run.sh
bash audit/run.sh --replay --fresh
```

For the second kernel, run `bash audit/second.sh`. This downloads [Lean4Lean at 23fd0341](https://github.com/digama0/lean4lean/tree/23fd0341e823a332ce5df21a1897c8afcbf34471), checks the archive's commit identifier, adds an audit executable and builds it beside the upstream checker. It prints a directory. Use it as the last argument here.

```sh
bash audit/run.sh --fresh --second /absolute/path/to/checker/.lake/build/bin
```

The audit uses one process per proof module. In the test environment both checkers crashed on multi-module batches. The pinned source build of Lean4Lean also avoids an incompatible object header observed with the bundled executable. The replay script checks each module against its imports. The separate `Closure.lean` executable uses Lean4Lean's recursive proof checker starting from an empty kernel environment and follows the dependencies of every audited root. It checks postponed constructors and recursors. The distribution's `leanchecker --fresh Paper` checks the whole import graph with Lean's kernel. The two kernel implementations have a shared lineage. These are mechanical checks, independent of whether the formal statements express the intended mathematics.

The recorded build used the pinned source snapshots via Lake's local package overrides, with compiled dependencies cached. The project build directory began empty. To reuse already staged packages, set `PACKAGE_OVERRIDES` to the absolute path of a Lake package override file. The included manifest uses the original Git URLs and exact revisions. No local paths are required for a standard checkout.

`audit/Statements.lean` relates a separate growing-history evaluator to Phi. `audit/Contract.lean` restates the new results and connects the two restricted examples to the decoded trees. Both were written alongside the formalization. These are internal consistency checks. They cannot establish that every natural-language statement has been faithfully translated. No independent review of the correspondence is claimed.

## Version identity

| Item | Identity |
|---|---|
| Manuscript | Quantifier-Polymorphism-v8.pdf |
| Public v7 Lean snapshot | [f25463a](https://github.com/Avraham33333/quantifier-polymorphism/tree/f25463a89f73f60f1d2e1a599c30ec965ce473d2) |
| Toolchain | leanprover/lean4 v4.36.0 |
| Mathlib | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 |

`audit/Signatures.lean` exports the 204 earlier theorem types as de Bruijn expressions. Run it with the corresponding project on its Lean search path, from the directory containing that project's root module. The old result from Lean 4.19.0 is in `audit/v7.types`. The new types agree after one generated proof is renamed in QP.unroll. The check compares that proof's type separately. This regression check does not by itself compare the bodies of all referenced definitions. The source manifest identifies the checked files. Run `python3 audit/check.py results` to check the recorded results against the project. The finite enumeration in `audit/Checks.py` was retained from revision 7 as a regression test.

Prepared with OpenAI Codex in ChatGPT in December 2026.
