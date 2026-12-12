# Quantifier Polymorphism over Mathematical Scopes

**Lean companion for manuscript revision 11**

*When Does a Change of Quantifiers Preserve Truth?* · Avraham Yair Negozio · 13 December 2026

The Lean proofs cover Lemma 4 through Theorem 13. For Proposition 10, [`QP.RAM.packed`](Paper/WordBounds.lean#L157) proves a linear bound in word-machine instructions, including the marked output. Its only hypotheses are that the explicit prefix tree is proper and the cutoff is legal. For Theorem 11 start at [`ClassicalTM.theorem11`](Paper/Completeness.lean#L113). On binary inputs it proves the coNP-complete cases, the polynomial-time cases, the length-four threshold and hardness with a single dead end. Both the verifier and the reductions use polynomially many transitions of finite-control multitape Turing machines. The [expanded statements](audit/EndToEnd.lean) expose these quantifiers directly. The binary proof derives NP-completeness of Set Splitting from the verifier definition of NP. The older proof for finite relational structures uses the imported Set Splitting theorem.

## Verification record

Lean 4.36.0 and Lean4Lean accepted 737 named project results in 65 project modules. Three designated imported theorems were also checked. The proof terms reach 21,141 declarations, including constructors and recursors. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The [build](results/CleanBuild.log), [summary](results/Summary.txt), [dependency paths](results/Dependencies.txt), [fresh replay](results/Fresh.log) and [second checker](results/Closure.log) record the run. These checks concern the formal statements under their precise definitions. The paper-to-code comparison is internal.

## Run the proofs

Run these commands at the repository root with elan and the pinned Lean 4.36.0 toolchain.

```sh
lake build
lake env lean Examples.lean
lake env lean audit/Contract.lean
lake env lean audit/WordTime.lean
lake env lean audit/EndToEnd.lean
lake env lean audit/AllAxioms.lean
```

Lake resolves the pinned dependencies on first use. If Mathlib is missing its build cache, run `lake exe cache get`. The full project needs Mathlib and the descriptive-complexity library described by [Senellart and Gnatenko](https://doi.org/10.48550/arXiv.2609.18261). The separate file `Standalone.lean` needs only the pinned Lean distribution. Run `lean Standalone.lean` to check its 266 theorems, including the entire instruction-level proof of Proposition 10. Theorem 11 requires the full project.

## Proposition 10 in word operations

The input consists of an ordered word of quantifier roles, a cutoff and a supplied explicit prefix tree. N is the word length plus the numbers of nodes and edges. An identifier is one opaque word. Pointers and counters are word-sized as in the paper. The program never inspects the contents of an identifier.

| Part of the proof | Formal statement |
|---|---|
| Machine | [`tick`](Paper/WordMachine.lean#L129) executes one instruction of a fixed program. It accesses at most one heap word. A pair takes two writes. Boolean operations use a fixed finite table. |
| Compilation | [`emit_ok`](Paper/WordMachine.lean#L246) and `simulate` prove that emitted instructions implement field access, allocation, branching and each block of the program. The number of instructions is derived from the code. |
| Traversals | [`passes`](Paper/PrefixProgram.lean#L265) constructs the same decision and marked tree as `Cost.algorithm`. The machine folds six Boolean summaries together, stores pending calls on the heap and traverses the table again to mark the output. |
| Time | [`instruction_bound`](Paper/PrefixTime.lean#L98) proves that the machine reaches the encoded answer within 330 times the evaluator's tick count. There are at most six program blocks per tick in aggregate and at most 55 instructions per block. [`solve_cost`](Paper/Cost.lean#L138) bounds the count by 12N. |
| Conclusion | [`proposition10`](Paper/PrefixTime.lean#L123) proves a bound of 3960N instructions on every representing heap. The first output bit is false exactly when all prefix predicates preserve truth. When true, the marks give a separating predicate. |
| Representation | [`input_size`](Paper/PrefixTime.lean#L67) constructs a layout with 2N + 4 heap words. [`width`](Paper/WordBounds.lean#L128) bounds each intermediate address and counter by 3962N + 4 on that layout. The temporary stack uses at most 55 slots. |

The multiplier 330 bounds the whole execution relative to the evaluator. The program may fuse several traversals. The theorem measures the abstract word machine from the given tree through construction of the output. Parsing an external file and timing the Lean runtime are outside this claim. [WordTime](audit/WordTime.lean) restates the result directly using iteration of the transition function and the two formulas.

Run `lake exe prefixTrials` for [73,720 machine tests](results/RunPrefix.log). They compare the bit and the entire tree read from the final heap with `QP.solve`. The tests cover all 73,707 ordered binary cases of lengths one to three, the empty word and twelve additional cases with early dead ends, wider branching or depth four. They supplement the general proof.

## Theorem 11 in machine steps

The previous [v9 revision](https://github.com/Avraham33333/quantifier-polymorphism/tree/d422774c5d1221747cfe39cd70c8db893ea1523e) bounded deterministic list programs by structural costs. Version 10 proves machine bounds for every algorithm used in the binary classification and both conversions. The original 32 modules from [v8](https://github.com/Avraham33333/quantifier-polymorphism/tree/b5767c28805dd215b96b554219100662a59603eb) remain unchanged. Version 10 added 193 named results. Version 11 adds 51 for Proposition 10.

[Turing](Paper/Turing.lean) defines a finite state set, finite tape alphabet and a fixed finite set of two-way tapes, each with one head. A step reads the scanned symbols, writes one symbol per tape and moves each head by at most one cell. Halted configurations remain fixed. An input and its certificate begin on separate tapes, with all other cells blank. Output is the binary word at the main head followed by a blank. The clock is a polynomial in input bit length. [`Bound`](Paper/Programs.lean) builds these polynomials from the variable, natural constants, addition and multiplication.

`ClassicalTM.NP` permits certificates of every length up to a polynomial bound, including zero. The verifier must halt on every such pair. `ClassicalTM.lengths_equivalent` proves that requiring a fixed polynomial certificate length gives the same class. A many-one reduction is a single total transducer preserving the yes/no answer. The final hardness quantifier ranges over every language whose complement has such a verifier, with arbitrary finite machine parameters. No time bound for an abstract list operation is a hypothesis.

| Proof stage | Main declarations | Evidence |
|---|---|---|
| Computation on encoded values | `Physical.Poly`, `Physical.Real`, `BitModel.Fast` | [Stacks](Paper/Stacks.lean), [streams](Paper/Streams.lean), [scan](Paper/Scan.lean), [fields](Paper/Fields.lean), [encodings](Paper/Wires.lean), [list routines](Paper/ListMachine.lean) and [certificates](Paper/Certified.lean) give finite programs and time bounds over actual encodings. |
| Finite control and simulation | `Physical.finite_control`, `two_steps`, `Walk.sim`, `launch` | [Control](Paper/Control.lean) and [simulation](Paper/Simulation.lean) convert a program to a three-tape machine. One instruction is simulated by two transitions. |
| Upper bounds | `Physical.decide`, `Physical.verifier`, `ClassicalTM.member` | [Direct](Paper/Direct.lean) verifies the certificate convention. The machine for the easy cases halts on every binary string, including malformed input. |
| Arbitrary verifiers | `Machine.tableau_iff`, `Spec.bounded`, `clauses_of_NP` | [Constraints](Paper/Constraints.lean), [tableau](Paper/TableMachine.lean) and [clause generation](Paper/PrintTable.lean) encode every run through the deadline. An accepting run gives a satisfying assignment and conversely. The clauses for different certificate lengths have separate selection bits. |
| Final reductions | `ClassicalTM.splitting_complete`, `universal`, `theorem11` | [Completeness](Paper/Completeness.lean) proves the binary Set Splitting result and the classification. Verifier acceptance corresponds to **failure** of the implication, so validity receives the complement. |
| Encodings and examples | `ClassicalTM.representations`, `outcomes`, `promised_both` | Both transducers run in polynomial time. Each hard word has well-formed yes and no instances. For EUEC both answers also occur with exactly one dead end. |

The separately written machine statement checks are in [EndToEnd.lean](audit/EndToEnd.lean). The [dependency paths](results/Dependencies.txt) traverse the proofs of simulation, generation of clauses, both tableau directions, the binary reduction and the one-dead-end result. The binary classification has no reachable declaration in the DescriptiveComplexity namespace.

### Related results

| Paper claim | Start here | What to inspect |
|---|---|---|
| Size with sharing, p. 5 | [Shared](Paper/Shared.lean) | `Sharing.shared_formulas` supplies a program with four constant-test outputs, a decision output and a witness output at each stage. Expansion gives the actual syntax of D and W. The bound is 23 times the input weight. |
| Deletion, pp. 7-8 | [Erase](Paper/Erase.lean) | `Deletion.delete_unused` requires seriality only where deletion takes place. It checks the free variables of each subsequent guard and the target, removes a slot and renumbers the larger indices. The prefix and suffix may have any quantifier roles. |
| Theorem 11 on bit strings, pp. 10-11 | [BitTheorem](Paper/BitTheorem.lean) | `BitModel.binary_theorem` gives the dichotomy, the minimum length and the promise. `BitModel.from_tape` states machine hardness directly with time and output bounds. |
| Changing representations, pp. 13-14 | [Conversion](Paper/Conversion.lean) and [Bridge](Paper/Bridge.lean) | `BitModel.Graph.conversions` gives programs for both directions. `validity_bits` and `tree_to_structure` identify the query with the finite structures of the original development. |

### What is counted

For a nonempty word the root carries a dummy identifier. A node stores its incoming identifier, then one field for each child, recursively. Each bit in a field is escaped by a leading 1, and 0 ends the field. An identifier is a finite bit string. Prefixing a 1 and subtracting one gives a bijection with the nonnegative integers. The algorithm tests equality directly. Repeated identifiers at different parents share a bit in the final predicate. Repeated siblings, incomplete frames and extra data at the final depth are invalid. The parser checks canonical re-encoding as well as the sibling condition. With fixed depth, escape nesting has constant depth. The proof charges the actual encoded lengths, including delimiters.

The structural charges of `BitModel.Runs` are retained as auxiliary bounds. In [Certified](Paper/Certified.lean), `Fast f` also requires a polynomially bounded implementation of `f` on serialized values. For instance, `Fast.op` requires an implementation as well as a size estimate. Composition and traversal propagate the implementation proof. [Simulation](Paper/Simulation.lean) derives machine time directly from the implementation.

### Membership, hardness and their relationship

[Bits](Paper/Bits.lean) proves parser correctness, rejection of malformed strings and polynomial time for the easy cases. Its direct verifier takes an input and a polynomially bounded binary certificate for failure. A malformed string is outside the language of valid inputs and its rejection can be certified by the empty string.

[Tableau](Paper/Tableau.lean) uses a nondeterministic single-tape machine. A machine is a finite table with source state, read symbol, destination state, write symbol and movement direction. States 0 and 1 are initial and accepting. At the left boundary a left move stays in place. The input symbols are 1 and 2, with 0 as blank. A run reads the most recently written symbol at the head. The convention checks acceptance after exactly p(n)+1 steps. An accepting state that should persist can have a loop for every symbol. The transition table may be empty. The two directions of `Tape.cook` relate runs and satisfying assignments. Each time requires a chosen action. The constraints permit more than one, but the decoding proof shows that choosing one at each time still gives a legal accepting run.

[Uniform](Paper/Uniform.lean) proves polynomial cost for generating those clauses. [Clauses](Paper/Clauses.lean) implements a reduction using a common false vertex, opposite polarities and an edge for each clause. This includes an empty clause or an empty conjunction. [TreeReduction](Paper/TreeReduction.lean) serializes Set Splitting families and the tree gadgets. It preserves the one-dead-end promise on every output of the EUEC reduction.

[Verifier](Paper/Verifier.lean) connects clause generators with deterministic certificate checkers. The previous single-tape source is covered by `ClassicalTM.tape_source` and `ClassicalTM.tape_reduction`. The general proof starts with an arbitrary multitape verifier. `ClassicalTM.verifier_equivalence` and `ClassicalTM.certificate_equivalence` identify the clause and certificate formulations with multitape NP.

### Extra checks

Run `bash audit/extended.sh` after `lake build` with Python 3.10 or newer and assertions enabled. It checks the [explicit statements](results/EndToEnd.log), exercises the [two-input framing routine](results/Hardware.log) on 3,969 ordered pairs, checks [2,047 binary strings](results/RunBinary.log), enumerates [73,707 prefix cases](results/Prefix.txt), and traces dependencies. The hardware test materializes the three tapes after each step. It proves that this evaluation gives exactly the formal run. These finite tests are separate from the mathematical proofs.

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
| Proposition 10, pp. 9–10 | QP.RAM.packed, proposition10, instruction_bound, QP.Cost.returned | The machine halts in at most 3960N instructions. The returned marks separate precisely on failure. |
| Theorem 11, pp. 10–11, 13–14 | ClassicalTM.theorem11, representations, Verification.finalValues, machineBounds, tableMeaning, decoded_one | All fixed words, the two upper bounds, the hardness promise, minimum length and the EUEC restriction. |
| Corollary 12, p. 12 | QP.positive, Game.negative, finite_boundary | Direct finite-frame proof without a complexity separation. |
| Theorem 13, p. 15 | QP.constant_uniform, Small.obstruction, unary_boundary | Uniform upper bound for all scopes and a three-element binary-guard counterexample. |

The project indexes all 737 explicitly named proof declarations, including auxiliary lemmas, by file and line in `audit/names.tsv`. The number counts named results in the proof modules. It excludes automatically generated declarations, the companion test scripts and imported results.

## What the definitions mean

A history is a list in declaration order. A word uses U for two universals, E for two existentials, and C for a universal on the left and an existential on the right. A true first bit of the solver means that the implication **fails**. The core semantics work even on an empty carrier. The support test quantifies over nonempty carriers, and the complexity framework uses finite nonempty structures. The depth cutoff concerns all subsets of positions, including sets with gaps.

In `Paper/Guards.lean`, the guard at zero-based position n is an ordinary formula with n + 1 variable slots. The preceding n slots read the past, and the last reads the proposed value. A sequence of guards supplies formulas at every depth. Evaluation of the word uses its finite initial segment. The returned witness has variable type `Fin r`. The size estimates charge the original restricted syntax and given guard weights. They do not measure the implementation overhead of Mathlib's internal representation.

The 12N bound in [Cost](Paper/Cost.lean) measures an instrumented evaluator. The machine in [WordMachine](Paper/WordMachine.lean) has no such field. Its running time counts iterations of a single instruction. The proofs above connect the two measures.

## The relational proof of Theorem 11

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

Each module is replayed in its own process to avoid cross-module memory sharing. The pinned source build of Lean4Lean also avoids an incompatible object header observed with the bundled executable. The replay script checks each module against its imports. The separate `Closure.lean` executable uses Lean4Lean's recursive proof checker starting from an empty kernel environment and follows the dependencies of every audited root. It checks postponed constructors and recursors. The distribution's `leanchecker --fresh Paper` checks the whole import graph with Lean's kernel. The two kernel implementations have a shared lineage. These are mechanical checks, independent of whether the formal statements express the intended mathematics.

The recorded build used the pinned Git revisions with compiled dependencies cached. The project build directory began empty. To reuse already staged packages, set `PACKAGE_OVERRIDES` to the absolute path of a Lake package override file. The included manifest uses the original Git URLs and exact revisions. No local paths are required for a standard checkout.

`audit/Statements.lean` relates a separate growing-history evaluator to Phi. `audit/Contract.lean` restates the new results and connects the two restricted examples to the decoded trees. Both were written alongside the formalization. `audit/WordTime.lean` expands Proposition 10 and checks the word-machine output and time bound. These are internal consistency checks. They cannot establish that every natural-language statement has been faithfully translated. No independent review of the correspondence is claimed.

## Version identity

| Item | Identity |
|---|---|
| Manuscript | Quantifier-Polymorphism-v11.pdf |
| Public v7 Lean snapshot | [f25463a](https://github.com/Avraham33333/quantifier-polymorphism/tree/f25463a89f73f60f1d2e1a599c30ec965ce473d2) |
| Toolchain | leanprover/lean4 v4.36.0 |
| Mathlib | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 |

`audit/Signatures.lean` exports the 204 earlier theorem types as de Bruijn expressions. Run it with the corresponding project on its Lean search path, from the directory containing that project's root module. The old result from Lean 4.19.0 is in `audit/v7.types`. The new types agree after one generated proof is renamed in QP.unroll. The check compares that proof's type separately. This regression check does not by itself compare the bodies of all referenced definitions. The source manifest identifies the checked files. Run `python3 audit/validate.py results` to check the standard and supplementary results against the project. The finite enumeration in `audit/Checks.py` was retained from revision 7 as a regression test.

Prepared with OpenAI Codex in ChatGPT in December 2026.
