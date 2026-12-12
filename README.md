# Quantifier Polymorphism over Mathematical Scopes

**Lean companion for manuscript revision 9**  
*When Does a Change of Quantifiers Preserve Truth?* · Avraham Yair Negozio · 12 December 2026

The companion formalizes ordered scopes and the preservation problem. It constructs a first-order separator, proves its least guaranteed support, and checks the algorithm that returns a marked tree on failure. For final-value predicates it classifies finite relational encodings, importing the Lean proof that Set Splitting is NP-complete. A separate proof on bit strings derives hardness from machine computations and verifies the reduction, the two upper bounds and the input conversions in a costed list language.

## Verification record

Lean 4.36.0 and Lean4Lean accepted 493 named project results in 45 proof modules. Three designated imported theorems were also checked. The proof terms reach 20,069 declarations, including constructors and recursors. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The [build](results/CleanBuild.log), [summary](results/Summary.txt), [dependency paths](results/Dependencies.txt), [fresh replay](results/Fresh.log) and [second checker](results/Closure.log) record the run. These checks concern the formal statements under their precise definitions. The paper-to-code comparison is internal.

## Run the proofs

Run these commands at the repository root with elan and the pinned Lean 4.36.0 toolchain.

```sh
lake build
lake env lean Examples.lean
lake env lean audit/Contract.lean
lake env lean audit/AllAxioms.lean
```

Lake resolves the pinned dependencies on first use. If Mathlib is missing its build cache, run `lake exe cache get`. The full project needs Mathlib and the descriptive-complexity library described by [Senellart and Gnatenko](https://doi.org/10.48550/arXiv.2609.18261). The separate file `Standalone.lean` needs only the pinned Lean distribution. Run `lean Standalone.lean` to check its 215 theorems, including Proposition 10. The new proofs require the full project. The standalone file covers the same subset as in version 8.

## The three additions in version 9

The earlier snapshot is [b5767c28](https://github.com/Avraham33333/quantifier-polymorphism/tree/b5767c28805dd215b96b554219100662a59603eb). Version 9 keeps all 32 previous proof modules byte-for-byte. The new work adds 13 modules. The correspondence review is internal. A separate mathematician has yet to assess it.

| Paper claim | Start here | What to inspect |
|---|---|---|
| Size with sharing, p. 5 | [Shared](Paper/Shared.lean) | `Sharing.shared_formulas` supplies a program with four constant-test outputs, a decision output and a witness output at each stage. Expansion gives the actual syntax of D and W. The bound is 23 times the input weight. |
| Deletion, pp. 7-8 | [Erase](Paper/Erase.lean) | `Deletion.delete_unused` requires seriality only where deletion takes place. It checks the free variables of each subsequent guard and the target, removes a slot and renumbers the larger indices. The prefix and suffix may have any quantifier roles. |
| Theorem 11 on bit strings, pp. 10-11 | [BitTheorem](Paper/BitTheorem.lean) | `BitModel.binary_theorem` gives the dichotomy, the minimum length and the promise. `BitModel.from_tape` states machine hardness directly with time and output bounds. |
| Changing representations, pp. 13-14 | [Conversion](Paper/Conversion.lean) and [Bridge](Paper/Bridge.lean) | `BitModel.Graph.conversions` gives programs for both directions. `validity_bits` and `tree_to_structure` identify the query with the finite structures of the original development. |

### What is counted

For a nonempty word the root carries a dummy identifier. A node stores its incoming identifier, then one field for each child, recursively. Each bit in a field is escaped by a leading 1, and 0 ends the field. An identifier is a finite bit string. Prefixing a 1 and subtracting one gives a bijection with the nonnegative integers. The algorithm tests equality directly. Repeated identifiers at different parents share a bit in the final predicate. Repeated siblings, incomplete frames and extra data at the final depth are invalid. The parser checks canonical re-encoding as well as the sibling condition. With fixed depth, escape nesting has constant depth. The proof charges the actual encoded lengths, including delimiters.

`BitModel.Runs` gives a first-order program model for deterministic transformations. A program is built using only the enumerated operations in [Programs](Paper/Programs.lean), composition, pairing and traversal of explicit lists. Intermediate data are ordinary finite trees and lists. Numbers used in the programs are unary. The input identifiers stay in binary. The bounded operations include structural comparisons, field scans, list concatenation, duplicate removal, unary arithmetic and fixed record constructors or selectors. They have a conservative cubic charge in the structural size of their arguments, plus output size. Traversal adds the charge for every call, including its context. There is no arbitrary function-call rule. A fixed constant can be built into the program, independently of the input.

`Fast` requires a derivation in that calculus and a single polynomial bounding both charge and output. The operator proofs in [Operators](Paper/Operators.lean) and the traversal proof in [Programs](Paper/Programs.lean) establish the bounds compositionally. `bit_time` uses the exact size of a bit list to give a bound in its bit length. The primitive charges define the cost model. The project does not include a compiler with a proof of simulation of this calculus on Mathlib's FinTM2. No such compiler or capture theorem is an assumption of a Lean declaration.

### Membership, hardness and their relationship

[Bits](Paper/Bits.lean) proves parser correctness, rejection of malformed strings and polynomial time for the easy cases. Its direct verifier takes an input and a polynomially bounded binary certificate for failure. A malformed string is outside the language of valid inputs and its rejection can be certified by the empty string.

[Tableau](Paper/Tableau.lean) uses a nondeterministic single-tape machine. A machine is a finite table with source state, read symbol, destination state, write symbol and movement direction. States 0 and 1 are initial and accepting. At the left boundary a left move stays in place. The input symbols are 1 and 2, with 0 as blank. A run reads the most recently written symbol at the head. The convention checks acceptance after exactly p(n)+1 steps. An accepting state that should persist can have a loop for every symbol. The transition table may be empty. The two directions of `Tape.cook` relate runs and satisfying assignments. Each time requires a chosen action. The constraints permit more than one, but the decoding proof shows that choosing one at each time still gives a legal accepting run.

[Uniform](Paper/Uniform.lean) proves polynomial cost for generating those clauses. [Clauses](Paper/Clauses.lean) implements a reduction using a common false vertex, opposite polarities and an edge for each clause. This includes an empty clause or an empty conjunction. [TreeReduction](Paper/TreeReduction.lean) serializes Set Splitting families and the tree gadgets. It preserves the one-dead-end promise on every output of the EUEC reduction.

[Verifier](Paper/Verifier.lean) gives a common verifier formulation. For input x a fixed program emits clauses on named certificate bits. Membership means that some assignment satisfies all clauses. Every clocked tape language above has such a verifier. Every such verifier has a binary certificate of polynomial length and a deterministic checker of polynomial cost. The proof includes both membership and universal hardness for this same class, and also states hardness directly for every clocked machine. It makes no assumption equating all possible machine formalisms. Neither the definition of the binary classification nor its proof uses an unproved Set Splitting premise.

### Extra checks

Run `bash audit/extended.sh` after `lake build` with Python 3.10 or newer and assertions enabled. The script checks the new statements, executes the binary examples, runs the finite Theorem 5 enumeration and traces references in compiled terms. The saved logs include both the finite regression results and the 73,707-case enumeration. Those test sets overlap. Their sizes should not be added.

## Where to start

| Manuscript | Entry points | What to check |
|---|---|---|
| Definitions 1 and 2, pp. 2–3 | QP.Scope, Legal, Phi, run, mode | A guard can inspect only the past and the current value. Positions start at zero. |
| Example 3, p. 3 | Illustrations.placement | Two scopes agree on length-two legal histories and disagree on the mixed claim. |
| Lemma 4, p. 3 | QP.allExists, allForall, duality, mono | Boundary cases, complements and monotonicity. |
| Theorem 5, pp. 4–5 | QP.fixed_pair, width_bound, d_size, w_size, Sharing.shared_formulas, GuardLanguage.uniformFO | Ordinary formulas for the decision and the separator are fixed before the structure. |
| Lemma 6, p. 6 | QP.constants, depth_pos | A zero threshold suffices for a constant separator. |
| Theorem 7, p. 6 | QP.least_support, least_upper, clash, depth_start | Every necessary position can be forced on a two-element carrier even if all others are visible. |
| Corollary 8, p. 7 | QP.local_preservation, uniform_preservation | Only legal histories require extensions. |
| Section 5, pp. 7–9 | Deletion.delete_unused, QP.reuse, deletion, conditioned, conditional, planning | Scope reuse, deletion, conditional targets and the unrestricted planning comparison. |
| Proposition 9, p. 8 | QP.scenario_full | The replacement decision may depend on the original decision. |
| Illustrations, pp. 7–9 | Illustrations.intermediate, extremes, Clustering.change_only_X | Both calculus claims and both sides of the clustering example with a fixed target. |
| Proposition 10, pp. 9–10 | QP.Cost.returned, linear_witness, solve_cost | The returned bit reports failure. Reading the marked prefix set itself yields a separating predicate exactly on failure. |
| Theorem 11, pp. 10–11, 13–14 | BitModel.binary_theorem, Verification.finalValues, machineBounds, tableMeaning, decoded_one | All fixed words, the two upper bounds, the hardness promise, minimum length and the EUEC restriction. |
| Corollary 12, p. 12 | QP.positive, Game.negative, finite_boundary | Direct finite-frame proof without a complexity separation. |
| Theorem 13, p. 15 | QP.constant_uniform, Small.obstruction, unary_boundary | Uniform upper bound for all scopes and a three-element binary-guard counterexample. |

The project indexes all 493 explicitly named proof declarations, including auxiliary lemmas, by file and line in `audit/names.tsv`. The number counts named results in the proof modules. It excludes automatically generated declarations, the companion test scripts and imported results.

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

Here NP uses existential second-order definitions and PTIME uses ordered second-order Horn definitions. Hardness uses the dependency's relativized ordered first-order reductions. The explicit gadget uses an ordered first-order interpretation. In the checked acceptance problems the output structures encode both a machine and its unary time bound. The bit-string proof proceeds directly with an explicit serialization. The two proofs meet at the semantic comparison of the tree representations. The binary proof never invokes a general equivalence of the descriptive and machine-based complexity classes.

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
| Manuscript | Quantifier-Polymorphism-v9.pdf |
| Public v7 Lean snapshot | [f25463a](https://github.com/Avraham33333/quantifier-polymorphism/tree/f25463a89f73f60f1d2e1a599c30ec965ce473d2) |
| Toolchain | leanprover/lean4 v4.36.0 |
| Mathlib | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 |

`audit/Signatures.lean` exports the 204 earlier theorem types as de Bruijn expressions. Run it with the corresponding project on its Lean search path, from the directory containing that project's root module. The old result from Lean 4.19.0 is in `audit/v7.types`. The new types agree after one generated proof is renamed in QP.unroll. The check compares that proof's type separately. This regression check does not by itself compare the bodies of all referenced definitions. The source manifest identifies the checked files. Run `python3 audit/check.py results` to check the recorded results against the project. The finite enumeration in `audit/Checks.py` was retained from revision 7 as a regression test.

Prepared with OpenAI Codex in ChatGPT in December 2026.
