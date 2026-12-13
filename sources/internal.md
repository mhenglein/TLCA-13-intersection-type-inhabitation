# The two published conclusions

Checked 13 December 2026. These are known results. This project supplies direct proofs of the statements used by the [TLCA 13 classification](../research/problem.md). The Lean files depend only on this repository and Lean 4.33.1 core. See [the new appendix](../output/pdf/internal.pdf).

## Decision for Boolean algebras

[Emil Jeřábek, Boolean algebras](https://users.math.cas.cz/~jerabek/teaching/decidable/boolean.pdf), NMAG570, 27 April 2026, Definition 1 p. 1 and Theorems 17–18 p. 8. [Comparison and file hash](boolean.md). Theorem 18 gives Tarski’s decision theorem. The eight laws are fields of [BA](../formal/FrontierResearch/Boolean/Algebra.lean). The one-element algebra is allowed. Variables range over elements, and the language has equality, both constants, the Boolean operations and first-order logic. Existential quantification is expressible using negation and universal quantification. The Sc translation places its nontriviality guard inside the sentence.

The [Lean proof](../formal/FrontierResearch/Tarski/Validity.lean) uses finite profiles of how a cell can split. Its completeness proof builds the algebra of finite observations on paths. This proves the decision conclusion for arbitrary algebras. It does not formalize Jeřábek’s invariant classification, a complexity bound, or correctness of [the independent Python implementation](invariants.md).

## Undecidability of assignment validity

[Hostert, Dudenhefner and Kirst, Undecidability of Dyadic First-Order Logic in Coq](https://doi.org/10.4230/LIPIcs.ITP.2022.19), ITP 2022, [final text](https://drops.dagstuhl.de/storage/00lipics/lipics-vol237-itp2022/LIPIcs.ITP.2022.19/LIPIcs.ITP.2022.19.pdf). Definition 5 and Problem 6, p. 19:4, specify all structures and assignments. Section 4 fixes a single binary predicate. Theorem 36, p. 19:11, gives the reduction from UDPC. Theorem 58, p. 19:16, gives the undecidability conclusion for unrestricted classical validity. [Version and hash](families.md).

We prove precisely the needed conclusion by a separate reduction from finite tree execution, without invoking UDPC or importing the Coq development. [Syntax and semantics](../formal/FrontierResearch/Family/Closure.lean) admit natural-number indices, implication and universal quantification. The formula has five free marker slots. The expression for falsity is a sentence using the sole relation. It behaves as false in graphs missing a loop, while the outer double negation makes the fully reflexive case automatic. The [countermodel](../formal/FrontierResearch/Computability/Graph.lean) is infinite. There is no finite-model, intuitionistic or Kripke conclusion here.

[The machine theorem](../formal/FrontierResearch/Computability/Standard.lean) quantifies over all deterministic finite tables in the stated presentation. It concerns correctness on serialized inputs. The direct simulation implements the entire table, input serialization and both halts. No equivalence with every other coding of computation is required or asserted.
