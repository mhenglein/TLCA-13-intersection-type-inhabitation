# Tarski invariant evaluator

Checked 13 December 2026. [Emil Jeřábek, Boolean algebras](https://users.math.cas.cz/~jerabek/teaching/decidable/boolean.pdf), NMAG570, 27 April 2026. SHA-256 893ad8d844a4294f0f6574b5cfa4cc5daed3e1d828e2311f8ef94ce71efde739.

* Pages 3-4, Definition 7 and Example 8, give the ideal filtration, the last level, atom count and non-atomic flag. The flag detects a nonzero atomless part. It is compatible with also having atoms.
* Pages 5-7, Lemma 9, Definition 10 and Lemmas 12-14, give invariance under elementary extension, the addition law, splitting in elementary extensions and finite product preservation. Theorem 15 and Theorem 17 on pp. 7-8 relate the invariants to elementary equivalence. An elementary extension is a larger model preserving first-order statements about the old elements. Arbitrary decompositions need not be witnessed in the original algebra.
* Page 8, Theorem 18 supplies the general decision result. Page 9, Theorem 19 allows raising the level of any nontrivial finite-level representative. Start at level zero with a finite powerset, a nontrivial atomless algebra or their product. This realizes the finite representatives enumerated here. Corollary 20 on p. 9 supplies all invariants, including infinite counts and infinite level. The zero cell is represented separately in the program.

The bounds in [the appendix](../output/pdf/invariants.pdf) apply to the particular split syntax of #21. They are derived in the appendix, not attributed to the cited theorems. The Python code and its finite comparison tests are separate from the Lean reduction. No priority claim.
