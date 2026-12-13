# Sc decision argument

Checked 13 December 2026. [TLCA 13](https://tlca.di.unito.it/opltlca/problem13.pdf), p. 1, asks for existence of a closed term. It lists Sc separately from the BCD, rank and recursive cases. [Alessi, Barbanera and Dezani-Ciancaglini](https://www.di.unito.it/~dezani/papers/abdtcs.pdf), pp. 4-7, Figures 1-3, and pp. 10-12, Figure 4 and Definition 14, fix the Sc constants, order and ordinary λ∩_Ω assignment. There are no fresh atoms. See the [source guide](README.md) for versions and checksums.

* [Emil Jeřábek, Boolean algebras](https://users.math.cas.cz/~jerabek/teaching/decidable/boolean.pdf), NMAG570, 27 April 2026, Definition 1 on p. 1, Theorems 17 and 18 on p. 8. This is Tarski's first-order theory of **all** Boolean algebras. Guard validity by 0 ≠ 1. No named subalgebra or quantification over arbitrary subsets of an algebra occurs. SHA-256 893ad8d844a4294f0f6574b5cfa4cc5daed3e1d828e2311f8ef94ce71efde739.
* [Handbook of Boolean Algebras, vol. 1](https://euclid.colorado.edu/~monkd/monk47.pdf#page=316), ch. 7, §18.3, pp. 297-299. Contrast the change of signature in §19, which would invalidate this invocation of the theorem. The subalgebras on page 4 of the Sc paper are used only in the model comparison.
* [Plotkin, Lambda-definability and logical relations](https://www.cst.cam.ac.uk/~nk480/plotkin-logical-relations.pdf#page=2), October 1973, §2, Theorem 1, is related background. It gives a necessary condition on interpretations of closed terms. Denoting a specified model element and asking for an inhabitant of a type are different questions.

## Search limits

Repeated searches on 13 December 2026 for Scott D-infinity definability, logical relations, Boolean algebra, intersection type inhabitation, the system names and the problem number in preprints, on GitHub and in general mathematical sources supplemented the [earlier search](README.md). [OpenTCS](https://www.opentcs.cc/problems/inhabitation-for-intersection-type-systems/) repeats an earlier problem list. Its status alone cannot establish priority. No exact prior Sc decision proof was identified in the bounded sources examined. There is no claim of novelty.

## Boundaries of the evidence

The formal endpoint is a finite syntax with explicit semantics on sequences of finite nonempty row sets and arbitrary connecting maps. The proof relating this class to first-order Boolean algebra validity is on page 4 of the paper. Tarski's theorem is used there and is not a Lean axiom. The results do not imply decidability of all DHM inputs. They do transfer to its φ-free inputs by [C007](../research/claims/C007.md).
