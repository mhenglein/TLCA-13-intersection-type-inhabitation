# Closed inhabitation

With Lean and Lake 4.33.1 on PATH and Python 3.11 or later, run from the root.

```sh
python3.12 scripts/check_formal.py
```

Only Lean core is required. This builds the modules, compares the declaring module and axiom set from [the Lean environment](AxiomAudit.lean) with [the exact inventory](audit.json) and checks all project declarations against a fixed axiom ceiling. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The checker then replays the public root and its dependencies in a fresh kernel. For a new Git checkout and the repository checks together, choose an unused output directory outside the repository.

```sh
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-13-check)/receipt"
```

The inventory now names 1,081 declarations across 137 modules. Read the separate formal and infrastructure fields. The experimental suite has no registered runs, so the summary can say INFRASTRUCTURE_ONLY even when formal is PASS.

| Declaration | What it checks |
| --- | --- |
| [Rules.Inhab and Rules.positive](FrontierResearch/Rules.lean) | Explicit closure, empty context, identity at ω → ω in each system |
| [HR.tower_scoped, HR.tower_has, HR.hr_all](FrontierResearch/HR.lean) | Closure at every depth, typing at every sufficient depth, all finite HR inputs |
| [Control.monotone, Control.sound, Control.negative](FrontierResearch/Control.lean) | Truth preservation, soundness of typing, no inhabitant of ω outside HR |
| [omega_iff](FrontierResearch.lean) | Exact classification of the single query ω |

The enclosing namespace is FrontierResearch. Among these eight, only tower_scoped uses no axioms. The other seven report just Lean's propositional extensionality (propext). The system rules are inductive constructors. No decision result for the other four systems follows from the control.

To rebuild the [paper](../output/pdf/hr.pdf), use `tectonic -o output/pdf paper/hr.tex` from the root. The reviewed rendering used Tectonic 0.17.0.

## Reading the finite proofs

The [claim table](../README.md) gives focused commands. From the repository root, `sh scripts/replay.sh Family.Reduction` builds the named module and rechecks its source with warnings as errors. Each of the following imports works without any of the recursive theories, including their syntax.

* HR uses one sufficient depth in both branches of a meet. For Sc, [Refinement](FrontierResearch/Boolean/Test.lean) composes the row maps for runs and frame chains without assuming surjectivity. [Local](FrontierResearch/Tarski/Support.lean) supplies the same split tests to the model proof and [executable pruning](FrontierResearch/Tarski/Validity.lean). The guard stays inside the sentence.
* [Translation](FrontierResearch/Family/Translation.lean) specifies the Ω-free input. [Reduction](FrontierResearch/Family/Reduction.lean) gives `valid_plain`, `reduction` and `common_witness` for closed graph sentences. Only the converse from full typing to validity needs the full path argument. [FiniteTypes](FrontierResearch/Computability/FiniteTypes.lean) proves equality of the emitted trees after universal closure.
* [Programs](FrontierResearch/Computability/Programs.lean) transfers impossibility of negative recognition through a total translation. In [Finite](FrontierResearch/Computability/Finite.lean), `family_program` only compares the judgments **on translated inputs**. Its consequences cover both a total decision machine and a partial recogniser for the complement. [FiniteResults](FrontierResearch/Compiler/FiniteResults.lean) also exhibits one fixed positive machine for all three renderings on this image.
* [Synchronized](FrontierResearch/Family/Synchronized.lean) proves `fixed_iff` for arbitrary mask formulas. [Boundary](FrontierResearch/Family/Boundary.lean) and [Reverse](FrontierResearch/Family/Reverse.lean) test the limits. See [C027](../research/claims/C027.md) for the exact two prefixes, the strict inclusion and the two Ω-free separators. The stream criterion quantifies over infinitely many predicates.

The [new entry points and comparison](../research/approaches/A057.md) retain earlier theorem names. The papers link to the sources used for their edition. Current defining modules are recorded in [audit.json](audit.json).

## Recognition

Use [the exact statements](Contracts.lean) as checks on the public claims. These consumers spell out closed typing, assignment validity, the machine quantifiers and the two recursive inputs. They test the interfaces. The mathematical correspondence of primitive rules with [the source](../sources/README.md) still needs review.

- [Finite](FrontierResearch/Computability/Finite.lean) excludes a tape machine that accepts exactly the negative instances on the promised domain. The table is finite with ordered lookup and distinct accepting and rejecting states. No termination assumption occurs. [Tape](FrontierResearch/Computability/Tape.lean) proves both implications for a successful simulation. [Negative](FrontierResearch/Computability/Negative.lean) gives the recursive cases.
- [Typing](FrontierResearch/Recognition/Typing.lean) proves `attempts_iff` for every subject and type in full and six-rule mode. [Search](FrontierResearch/Recognition/Search.lean) verifies the unbounded loop by least fixed point induction. A stage can miss. On an uninhabited input the loop diverges. [Controls](FrontierResearch/Recognition/Controls.lean) check identity at stage 2246, closure, subsumption and the same-subject requirement.
- [Curry](FrontierResearch/Recognition/Curry.lean) checks alphabets throughout. [Ground](FrontierResearch/Recognition/Ground.lean) checks finite congruence proofs. [RecursiveRegular](FrontierResearch/Recognition/RecursiveRegular.lean) decides ordered unfolding equality. [Results](FrontierResearch/Recognition/Results.lean) connects the searches to the original judgments. [Extended](FrontierResearch/Recognition/Extended.lean) handles the five enlarged signatures separately.

### Compiler and exact input words

[The proof](../output/pdf/compiler.pdf) follows the construction. Each file imports Lean core and project sources only.

1. [Indexed](FrontierResearch/Compiler/Indexed.lean), [Curry](FrontierResearch/Compiler/Curry.lean) and [Extension](FrontierResearch/Compiler/Extension.lean) preserve every possible closed witness. [Bisimulation](FrontierResearch/Compiler/Bisimulation.lean) checks a guessed finite relation against the provided table.
2. [Linearize](FrontierResearch/Compiler/Linearize.lean) serializes a finite proof into choices. [Loop](FrontierResearch/Compiler/Loop.lean) checks `engine_iff` for every finite list of first-order tree clauses. Truncated guesses cannot bypass the head, premise or closure checks.
3. [Simulate](FrontierResearch/Compiler/Simulate.lean) proves `machine_iff` for every stack program and every bit word. [Controls](FrontierResearch/Compiler/Controls.lean) includes a direct, kernel-evaluated run through the emitted rows of a small example.
4. [Finite](FrontierResearch/Compiler/Finite.lean) proves `compile_iff` for every system and mode. [FiniteResults](FrontierResearch/Compiler/FiniteResults.lean) pairs recognition with the lower bounds. [Compile](FrontierResearch/Compiler/Compile.lean) adds the recursive statements including `ground_search` and `tree_search`. Each joint machine is independent of the particular theory and type. [Classification](FrontierResearch/Compiler/Classification.lean) pairs the positive and negative statements on identical domains.

The compiler specializes the rules behind the search. It proves equality of the success sets. It need not return the same first witness. A general Lean program, an arbitrary decidable alphabet and an opaque conversion procedure are outside this compiler's input language. The finite table is a proof of computability. For practical examples run the syntax search inside `formal/` after the build.

```sh
lake env lean --stdin <<'LEAN'
import FrontierResearch
open FrontierResearch
#eval (Recognition.search .full (s := .CDZ) (.arr .w .w)).isSome
#eval Recognition.RecursiveRegular.equal Regular.twins (.atom 0) (.atom 1)
LEAN
```

Both checks return `true`.

## End-to-end theorems

The [appendix](../output/pdf/internal.pdf) proves the two decision-theoretic results used here. They are known results. The formalization supplies direct proofs of their required conclusions. Lean checks the reductions and the proofs without imported mathematical libraries. The executable syntax functions never query a model or an oracle.

* [Tarski.Validity](FrontierResearch/Tarski/Validity.lean) gives `valid_iff` for every first-order Boolean algebra sentence and every universe. The [realization theorem](FrontierResearch/Tarski/Realize.lean) constructs an actual algebra for every surviving profile, including the trivial algebra. `sc_iff` states `sc A = true ↔ Rules.Inhab A`. `decideSc` provides a `Decidable` value. The implementation enumerates function tables and is intended for the decision theorem. The Python invariant evaluator uses a different algorithm.
* [Finite](FrontierResearch/Computability/Finite.lean) proves `dyadic_undecidable`, `inhabitation_undecidable` and `restricted_undecidable`. [Standard](FrontierResearch/Computability/Standard.lean) adds `recursive_undecidable`. `NoMachine code P` rules out every finite deterministic two-sided tape machine with distinct yes and no states that always answers correctly on the prefix words of legal inputs. State 0 starts on the first symbol. Bits use symbols 1 and 2. Natural state and symbol labels allow any finite table. Unwritten cells expose the chosen blank. Requiring bounds on labels and determinism does not require totality of the table. A stuck nonhalting run gives no answer. The statements `joint_ground` and `joint_trees` allow a theory header paired with the type code. They use a constant header for the fixed two-name example. The statement `joint_inputs` supplies concrete encodings. The ground header is injective. The table code stores the bound and exactly its observable rows. Equal headers induce the same unfolding equality.
* [Tape](FrontierResearch/Computability/Tape.lean) checks that prefix words decode uniquely. [Simulation](FrontierResearch/Computability/Simulation.lean) constructs the input loader and implements every finite transition table. The exact iff `realizes` includes absence of a result when the table has no next step. Hence `Hard.noMachine` converts each lower bound below into a machine statement without extra simulation hypotheses.
* [Programs](FrontierResearch/Computability/Programs.lean) proves the diagonal. [Horn](FrontierResearch/Computability/Horn.lean) gives the thirteen clauses, [Validity](FrontierResearch/Computability/Validity.lean) their graph proof and [Query](FrontierResearch/Computability/Query.lean) the actual program emitting the formula. [Syntax](FrontierResearch/Computability/Syntax.lean) and [FiniteTypes](FrontierResearch/Computability/FiniteTypes.lean) compute the universal prefix and finite type translation. [Types](FrontierResearch/Computability/Types.lean) handles the recursive alphabet.
* [Lower](FrontierResearch/Computability/Lower.lean) covers one and two labels, and each of the five extended systems. `HardOn` uses a subtype, so machines need only answer inside the promise. For example, `(extended_trees .Sc).noMachine` applies to legal Sc inputs with the two extra recursive names.

After building in `formal/`, the following small checks run the algorithm. They should return true, false, true, false. Avoid evaluating depth two even on a small type. The set of candidate profiles already has 32 times 2^1024 elements. Deeper controls use correctness proofs.

```sh
lake env lean --stdin <<'LEAN'
import FrontierResearch.Tarski.Validity
open FrontierResearch.Tarski
#eval valid .truth
#eval valid (.equal .zero .one)
#eval valid (.all (.equal (.var 0) (.var 0)))
#eval valid (.all (.equal (.var 0) .zero))
LEAN
```

## Finite ground equations in D

The [recursive note](../output/pdf/recursive.pdf) uses [Syntax](FrontierResearch/Recursive/Syntax.lean) for congruence and ordinary assignment, [Machine](FrontierResearch/Recursive/Machine.lean) for deterministic readback, [Model](FrontierResearch/Recursive/Model.lean) for the interpretation and [Conversion](FrontierResearch/Recursive/Conversion.lean) for recovery. The target [Reduction.reduction](FrontierResearch/Recursive/Reduction.lean) computes an index shift past a finite equation list and proves both directions of the closed-inhabitation equivalence. It does not import an undecidability axiom. The older proof’s cited theorem and ACI convention are discussed [separately](../sources/recursive.md).

Among the 15 additional audited declarations, deterministic and read_function use no axioms. The others use propext. Five also report Quot.sound, as listed in the inventory. Rebuild the note with `tectonic -o output/pdf paper/recursive.tex`.

## Fixed tables and equality by unfolding

[Regular.lean](FrontierResearch/Regular.lean) uses the same recovery theorem with a different conversion relation. The [corollary](../output/pdf/regular.pdf) explains why finite paths suffice. The six further exact audits cover old_transfer and twins_equal (none), mixed_different (propext), and compatible_tree, tree_conservative and tree_reduction (propext, Classical.choice and Quot.sound). No external undecidability theorem enters the Lean environment. Rebuild with `tectonic -o output/pdf paper/regular.tex`.

## Opposite projections

[Projections.lean](FrontierResearch/Projections.lean) checks two derivations of one term. The eight additional audits cover mono, paired, incompatible and four (propext and Quot.sound), plus separate, truth, pair_from_source and source_meet (propext). The [proof](../research/claims/C004.md) explains why this rules out a complete decision procedure based only on the first truth test.

## An executable test in four systems

[Stacks.lean](FrontierResearch/Stacks.lean) proves the [common-position algorithm](../output/pdf/stacks.pdf). The audited declarations are unique (no axioms), then mono, sound, forced, build, criterion, decide_tests and three_fail (propext and Quot.sound). It imports the closure syntax from the D work. It does not use a normalization or decidability assumption. The stack is a function from natural numbers to computations. The Boolean decision procedure has no infinite data argument.

## Signature changes

[Transfer](FrontierResearch/Transfer.lean) proves order_iff, typing_iff and inhab_iff for Sc inside DHM. The identity_loss control checks both failure for identity and success for a different closed witness.

[Reflection](FrontierResearch/Reflection.lean) proves both negative cases and checks the original and changed inputs. Run `tectonic -o output/pdf paper/reflection.tex` to rebuild the [proof](../output/pdf/reflection.pdf).

## Unrestricted Scott input

[Sentence.reduction](FrontierResearch/Boolean/Sentence.lean) in namespace FrontierResearch.Boolean proves the exact equivalence of closed Sc inhabitation and validity of a computed partition formula on all towers of finite nonempty sets. The proof depends only on the repository rules and Lean core. The allowed sets use only propext, Classical.choice and Quot.sound as listed for each declaration.

* [Paths](FrontierResearch/Boolean/Paths.lean) and [Test](FrontierResearch/Boolean/Test.lean) define path choices, rank and row maps.
* [Sound](FrontierResearch/Boolean/Sound.lean) handles arbitrary intermediate types and the actual subject, without a normalization premise.
* [Witness](FrontierResearch/Boolean/Witness.lean), [Finite](FrontierResearch/Boolean/Finite.lean) and [Matrix](FrontierResearch/Boolean/Matrix.lean) justify expansion and processing all moves in a finite round.
* [Complete](FrontierResearch/Boolean/Complete.lean) constructs an infinite counterexample sequence. [Controls](FrontierResearch/Boolean/Controls.lean) tests four sequents.
* [Algebra](FrontierResearch/Boolean/Algebra.lean) uses the eight identities of Jeřábek’s Definition 1. It checks the overlap formulation of a split against the grouped joins in [the paper](../output/pdf/boolean.pdf).
* [Limit](FrontierResearch/Boolean/Limit.lean) turns any tower into a nontrivial algebra. The proof handles cells that vanish. [Refine](FrontierResearch/Boolean/Refine.lean) schedules a finite list of requests for every stage of an arbitrary algebra. [Comparison](FrontierResearch/Boolean/Comparison.lean) proves `Formula.valid_iff` and `algebra_reduction`. The tower can depend on the test. Algebra carriers and the thread model may be in any universe.
* [FirstOrder](FrontierResearch/Boolean/FirstOrder.lean) quantifies over individual elements. [Decision](FrontierResearch/Boolean/Decision.lean) gives `first_order_reduction` for the closed guarded output and `viaValidity_correct` for any supplied validity checker. [Tarski’s theorem](../sources/boolean.md) is proved in the Tarski modules above.

Rebuild the paper with `tectonic -o output/pdf paper/boolean.tex`.

## Mixed outputs and adding Ω

[Kripke.three](FrontierResearch/Kripke.lean) rules out one common witness in three systems. Its declarations single_w and single_p give the individual witnesses.

[Conserve.equivalence](FrontierResearch/Conserve/Transfer.lean) gives the existence equivalence for HL types in CDZ. [Drop](FrontierResearch/Conserve/Drop.lean) handles deletion of a fresh level. [Candidates](FrontierResearch/Conserve/Candidates.lean) proves the arrow and intersection cases. [Fixed](FrontierResearch/Conserve/Fixed.lean) builds the two predicates needed for the atomic laws. The proof uses [Machine](FrontierResearch/Recursive/Machine.lean) for deterministic readback. Run `tectonic -o output/pdf paper/conserve.tex` for the [paper](../output/pdf/conserve.pdf).

[Chain](FrontierResearch/Chain.lean) gives one uninhabited ordinary type and a closed witness at the intersection of all eight assignments of its three atoms to ω or φ.

## One unused atom

[Tag](FrontierResearch/OneAtom/Tag.lean) codes an ordinary atom as a meet of a bare label and a distinguishing arrow. [Decode](FrontierResearch/OneAtom/Decode.lean) reflects typing of a normal witness and composes that argument with C002 and C003. [Alphabet](FrontierResearch/OneAtom/Alphabet.lean) checks the allowed labels throughout a derivation.

The declarations `OneAtom.singleton`, `OneAtom.ground_singleton` and `OneAtom.trees_singleton` use one label in every typing judgment. The latter two require that label to be outside the fixed theory. The finite variants allow other labels as well. The controls include the encoded types 0, 0 → 0 and 0 → 1. Of the 30 new declarations only the three tree reductions report Classical.choice. The original note uses [the ordinary lower bound and syntax comparison](../sources/recursive.md). The direct proof above eliminates both dependencies. Rebuild the [paper](../output/pdf/oneatom.pdf) with `tectonic -o output/pdf paper/oneatom.tex`.

## HL, CDZ and DHM

[Family.Reduction](FrontierResearch/Family/Reduction.lean) proves three closed equivalences. For every sentence A in the syntax [Dyad 0](FrontierResearch/Family/Graph.lean), the statements `Family.hl_iff`, `Family.cdz_iff` and `Family.dhm_iff` equate unrestricted validity of A and closed inhabitation of `Family.problem` for that system. The original closed syntax uses Lean's first data universe. [Carriers](FrontierResearch/Family/Carriers.lean) proves the same result for assignment validity at every universe level. There is no cardinality, degree, well-foundedness or symmetry condition. The paper uses the ordinary unrestricted Tarski validity theorem. Only the syntactic map is computed. The proof uses classical reasoning to choose witnesses and construct countermodels.

| Stage | Declarations and scope |
| --- | --- |
| Interpret a directed graph | [Sets](FrontierResearch/Family/Sets.lean) fixes the two models. [Markers](FrontierResearch/Family/Markers.lean) proves self-duality, downward closure and surjective representation, including the edge equivalence. |
| Test a typing | [Paths](FrontierResearch/Family/Paths.lean) compares each rule. [Test](FrontierResearch/Family/Test.lean) proves stability, the arrow law and row-wise selection for meets. [Sound](FrontierResearch/Family/Sound.lean) extracts a uniform bound from one derivation and proves soundness on arbitrarily many rows. |
| Recover witnesses | [Columns](FrontierResearch/Family/Columns.lean) enumerates expressions. [Matrix](FrontierResearch/Family/Matrix.lean) proves weakening, fresh extension and projection. [Saturate](FrontierResearch/Family/Saturate.lean) establishes the universal NAND law in the limit. |
| Compile and compare | [Logic](FrontierResearch/Family/Logic.lean) specifies masks and binders. [Compile](FrontierResearch/Family/Compile.lean) matches the translation to both models. [Graph](FrontierResearch/Family/Graph.lean) handles de Bruijn slots, existential parameters, nonempty domains and surjections. |

The controls include the closed witness in the worked example, a universally valid self-implication and a symmetry sentence falsified by a directed edge. `Family.gap` proves an uninhabited HL type passes every test in the full-powerset family. The converse in the reduction uses only the image of the compiler.

[Assignment](FrontierResearch/Family/Assignment.lean) starts with natural-number indices and total assignments. In `Family.Closure.NatDyad`, `valid_closed_at` works on each carrier, even an empty one. The theorem `valid_iff_closed` connects it to the closed language. The more general [`any_closed`](FrontierResearch/Family/Carriers.lean) handles domains in every universe. It uses a model of finite terms with witnesses to failed universals. Use `hl_iff`, `cdz_iff` and `dhm_iff` in that namespace for the full reductions. [Reduction](FrontierResearch/Family/Reduction.lean) also proves `viaInhab_correct` for any proposed inhabitation checker. [Dyadic undecidability](../sources/families.md) is proved in the Computability modules above. Rebuild the [paper and appendices](../output/pdf/families.pdf) with `tectonic -o output/pdf paper/families.tex`.

## The two fixed names and a direct corollary

[Bare](FrontierResearch/Family/Bare.lean) strips the positive proof down to the six raw rules. The strengthened `saturate_plain` and `extract_plain` imply the previous saturation and extraction statements. [Equations](FrontierResearch/TwoNames/Equations.lean) checks the actual ordered pair of definitions in TLCA 11. It proves finite conversion and the extra descent needed for equality by unfolding. [Curry](FrontierResearch/TwoNames/Curry.lean) gives `TwoNames.ground_iff` and `TwoNames.trees_iff`. These require just the original two labels in all typing judgments.

[Corollary](FrontierResearch/TwoNames/Corollary.lean) composes literal D typing with the one-atom proofs. This alternative avoids both the external ordinary D lower bound and the comparison of intersection syntax. [Closure](FrontierResearch/Family/Closure.lean) covers both fixed equations and both unrestricted one-label statements. [Applications](FrontierResearch/Family/Applications.lean) covers raw D and the restricted one-label statements. The direct proof starts at [the diagonal](FrontierResearch/Computability/Programs.lean). The controls check identity and failure of a closed term at the first name. Rebuild the [paper](../output/pdf/twonames.pdf) with `tectonic -o output/pdf paper/twonames.tex`.

## The five systems with two fresh recursive names

[Extensions](FrontierResearch/Extensions.lean) codes a and b as 0 and 1. The original ω, φ, Ω have numbers 2, 3 and 4 when present. The predicate `letter` restricts this alphabet by system. `Order.legal` and `Has.legal` check that the judgment conclusions use only allowed types. The least preorder includes all old instances and the structural rules at the enlarged types. Conversion applies to the result of a typing.

`Extensions.ground_iff` and `Extensions.trees_iff` check the equivalence for every system and every closed dyadic input. For open input see `extensions_ground_iff` and `extensions_trees_iff` in [Closure](FrontierResearch/Family/Closure.lean). The CDZ interpretation handles old types by `high_old` and `order`. A variable binding and a conversion both respect the enlarged alphabet. `positive` and `negative` check the identity example and failure at the first new name. The [source and scope](../sources/extensions.md) distinguish the special pair from other recursive readings. Rebuild the [paper](../output/pdf/extensions.pdf) with `tectonic -o output/pdf paper/extensions.tex`.
