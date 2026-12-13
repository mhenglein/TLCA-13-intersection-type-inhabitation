# Closed inhabitation

With Lean and Lake 4.33.1 on PATH and Python 3.11 or later, run from the root.

```sh
python3.12 scripts/check_formal.py
```

Only Lean core is required. This builds the modules, compares the declaring module and axiom set from [the Lean environment](AxiomAudit.lean) with [the exact inventory](audit.json) and replays each inventory module with leanchecker. For a new Git checkout and the repository checks together, choose an unused output directory outside the repository.

```sh
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-13-check)/receipt"
```

Read the separate formal and infrastructure fields. The experimental suite has no registered runs, so the summary can say INFRASTRUCTURE_ONLY even when formal is PASS.

| Declaration | What it checks |
| --- | --- |
| [Rules.Inhab and Rules.positive](FrontierResearch/Rules.lean) | Explicit closure, empty context, identity at ω → ω in each system |
| [HR.tower_scoped, HR.tower_has, HR.hr_all](FrontierResearch/HR.lean) | Closure at every depth, typing at every sufficient depth, all finite HR inputs |
| [Control.monotone, Control.sound, Control.negative](FrontierResearch/Control.lean) | Truth preservation, soundness of typing, no inhabitant of ω outside HR |
| [omega_iff](FrontierResearch.lean) | Exact classification of the single query ω |

The enclosing namespace is FrontierResearch. Among these eight, only tower_scoped uses no axioms. The other seven report just Lean's propositional extensionality (propext). The system rules are inductive constructors. No decision result for the other four systems follows from the control.

To rebuild the [two-page paper](../output/pdf/hr.pdf), use `tectonic -o output/pdf paper/hr.tex` from the root. The reviewed rendering used Tectonic 0.17.0.

## Finite ground equations in D

The [recursive note](../output/pdf/recursive.pdf) uses [Syntax](FrontierResearch/Recursive/Syntax.lean) for congruence and ordinary assignment, [Machine](FrontierResearch/Recursive/Machine.lean) for deterministic readback, [Model](FrontierResearch/Recursive/Model.lean) for the interpretation and [Conversion](FrontierResearch/Recursive/Conversion.lean) for recovery. The target [Reduction.reduction](FrontierResearch/Recursive/Reduction.lean) computes an index shift past a finite equation list and proves both directions of the closed-inhabitation equivalence. It does not import an undecidability axiom. The external theorem and ACI convention are discussed [separately](../sources/recursive.md).

Among the 15 additional audited declarations, deterministic and read_function use no axioms. The others use propext. Five also report Quot.sound, as listed in the inventory. Rebuild the note with `tectonic -o output/pdf paper/recursive.tex`.

## Fixed tables and equality by unfolding

[Regular.lean](FrontierResearch/Regular.lean) uses the same recovery theorem with a different conversion relation. The [corollary](../output/pdf/regular.pdf) explains why finite paths suffice. The six further exact audits cover old_transfer and twins_equal (none), mixed_different (propext), and compatible_tree, tree_conservative and tree_reduction (propext, Classical.choice and Quot.sound). No external undecidability theorem enters the Lean environment. Rebuild with `tectonic -o output/pdf paper/regular.tex`.

## Opposite projections

[Projections.lean](FrontierResearch/Projections.lean) checks two derivations of one term. The eight additional audits cover mono, paired, incompatible and four (propext and Quot.sound), plus separate, truth, pair_from_source and source_meet (propext). The [proof](../research/claims/C004.md) explains why this rules out a complete decision procedure based only on the first truth test.

## An executable test in four systems

[Stacks.lean](FrontierResearch/Stacks.lean) proves the [common-position algorithm](../output/pdf/stacks.pdf). The audited declarations are unique (no axioms), then mono, sound, forced, build, criterion, decide_tests and three_fail (propext and Quot.sound). It imports the closure syntax from the D work. It does not use a normalization or decidability assumption. The stack is a function from natural numbers to computations. The Boolean decision procedure has no infinite data argument.

## Signature changes

[Transfer](FrontierResearch/Transfer.lean) proves order_iff, typing_iff and inhab_iff for Sc inside DHM. The identity_loss control checks both failure for identity and success for a different closed witness.

[Reflection](FrontierResearch/Reflection.lean) proves both negative cases and checks the original and changed inputs. Run `tectonic -o output/pdf paper/reflection.tex` to rebuild the [two-page proof](../output/pdf/reflection.pdf).

## Unrestricted Scott input

[Sentence.reduction](FrontierResearch/Boolean/Sentence.lean) in namespace FrontierResearch.Boolean proves the exact equivalence of closed Sc inhabitation and validity of a computed partition formula on all towers of finite nonempty sets. The proof depends only on the repository rules and Lean core. The axiom audit includes all nine modules of this development and names 21 declarations. The allowed sets use only propext, Classical.choice and Quot.sound as listed for each declaration.

* [Paths](FrontierResearch/Boolean/Paths.lean) and [Test](FrontierResearch/Boolean/Test.lean) define path choices, rank and row maps.
* [Sound](FrontierResearch/Boolean/Sound.lean) handles arbitrary intermediate types and the actual subject, without a normalization premise.
* [Witness](FrontierResearch/Boolean/Witness.lean), [Finite](FrontierResearch/Boolean/Finite.lean) and [Matrix](FrontierResearch/Boolean/Matrix.lean) justify expansion and processing all moves in a finite round.
* [Complete](FrontierResearch/Boolean/Complete.lean) constructs an infinite counterexample sequence. [Controls](FrontierResearch/Boolean/Controls.lean) tests four sequents.
* [The paper](../output/pdf/boolean.pdf) supplies the direct-limit and countable-model argument for interpreting the syntax over all Boolean algebras. Tarski's theorem is an external mathematical result. Neither that theorem nor a decision oracle occurs in Lean.

Rebuild the paper with `tectonic -o output/pdf paper/boolean.tex`.

## Mixed outputs and adding Ω

[Kripke.three](FrontierResearch/Kripke.lean) rules out one common witness in three systems. Its declarations single_w and single_p give the individual witnesses.

[Conserve.equivalence](FrontierResearch/Conserve/Transfer.lean) gives the existence equivalence for HL types in CDZ. [Drop](FrontierResearch/Conserve/Drop.lean) handles deletion of a fresh level. [Candidates](FrontierResearch/Conserve/Candidates.lean) proves the arrow and intersection cases. [Fixed](FrontierResearch/Conserve/Fixed.lean) builds the two predicates needed for the atomic laws. The proof uses [Machine](FrontierResearch/Recursive/Machine.lean) for deterministic readback. Run `tectonic -o output/pdf paper/conserve.tex` for the [three-page paper](../output/pdf/conserve.pdf).

[Chain](FrontierResearch/Chain.lean) gives one uninhabited ordinary type and a closed witness at the intersection of all eight assignments of its three atoms to ω or φ.

## One unused atom

[Tag](FrontierResearch/OneAtom/Tag.lean) codes an ordinary atom as a meet of a bare label and a distinguishing arrow. [Decode](FrontierResearch/OneAtom/Decode.lean) reflects typing of a normal witness and composes that argument with C002 and C003. [Alphabet](FrontierResearch/OneAtom/Alphabet.lean) checks the allowed labels throughout a derivation.

The declarations `OneAtom.singleton`, `OneAtom.ground_singleton` and `OneAtom.trees_singleton` use one label in every typing judgment. The latter two require that label to be outside the fixed theory. The finite variants allow other labels as well. The controls include the encoded types 0, 0 → 0 and 0 → 1. Of the 30 new declarations only the three tree reductions report Classical.choice. The [ordinary lower bound and the source syntax comparison](../sources/recursive.md) remain mathematical inputs. Rebuild the [paper](../output/pdf/oneatom.pdf) with `tectonic -o output/pdf paper/oneatom.tex`.
