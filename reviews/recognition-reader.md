# Paper review of the recognition results

13 December 2026. [Issue 75](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/75). The integrator summarizes the initial read-only check below.

## Reading before formal comparison

The first reader read [TLCA 13](https://tlca.di.unito.it/opltlca/problem13.pdf), the [recognition paper](../paper/recognition.tex), overview, graph and decision papers, Alessi et al., TLCA 11 and Hostert et al. before comparing the Lean interfaces. The reader recovered the five unrestricted problems, the strengthened lower bound on the three hard systems and their two restricted judgments, and the two recursive readings. The rank questions were already settled. The reviewer judged the formal architecture sound but initially recommended withholding publication pending clarification.

| Objection | Response |
| --- | --- |
| Enlarged languages could be confused with the old systems. | Page 35 specifies each base extended by exactly two fresh names, the old-order embedding, structural laws on legal types, top and conversion. The proof uses induction on the enlarged rules. It needs no general conservativity theorem. |
| The input models differ. | Page 34 separates uniform search on syntax from the word model for each fixed or joint input. Page 35 states their quantifiers. |
| The overview might imply an equivalence of conversions. | Page 2 now states only the needed implication for the two TLCA 11 equations. [tree_ground](../formal/FrontierResearch/TwoNames/Equations.lean) takes equal ordered trees to finite ground congruence. No general implication for other tables is claimed. |
| A positive search could sound like a decider. | Page 33 explicitly allows divergence on negative inputs. |
| The image grammar and rank hypotheses should be visible at the point of use. | Page 33 gives the gate induction and the two bounds on the level of the path test. The proof-dependent bound cannot be used to terminate search. |

The reader checked the revised files again (Git blobs `e1ba266f9f69` for the overview and `2ff44d27a440` for the note) and found all five objections resolved. The path bound and enlarged compiler remain important points for future changes. See [compile_sets and refute](../formal/FrontierResearch/Family/Compile.lean), [restricted](../formal/FrontierResearch/Family/Reduction.lean) and [the two extended reductions](../formal/FrontierResearch/Extensions.lean).
