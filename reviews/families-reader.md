# First reading of the three-system proof

13 December 2026. [Issue 36](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/36). A fresh reader reconstructed [e6bf128](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/blob/e6bf1281febb0068efee9f25bded4eee4694e67a/output/pdf/families.pdf) from TLCA 13, Alessi et al., the published validity paper and the manuscript before consulting any Lean. A [separate reviewer](families-source.md) read the formal definitions. Both reviews were read-only.

The first reader accepted the three signatures and preorder differences, the scope of the first-order source and the four-marker representation. They checked the two padding choices, complement symmetry, extraction of the matching vertex and the fresh-coordinate argument. They found no counterexample but judged the first draft insufficient as a self-contained proof. Four points needed work.

1. Derive path simulation for every preorder generator, including arrow variance, distribution, both top cases and all padding equations.
2. Give the stability and typing inductions with one level above the compiler depth and all input ranks in the original derivation.
3. Define the common term, stage invariant, weakening, finite support, enumeration and persistence of solutions.
4. Treat universal closure, relativization of the new binders and empty domains explicitly.

At [45db32f](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/blob/45db32fbb8441ff9b68d25527208ce84298abf01/output/pdf/families.pdf) the same reader rechecked Appendix A on paths, Appendix B on the bound and stages, and the universal closure on page 2. They judged the mathematical account adequate, with no substantive counterexample left. They requested two small clarifications. The [final text](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/blob/de48a127c772c50e75b7a0f3e2a2b6202159f224/output/pdf/families.pdf) now names the canonical padded path and says explicitly that the witnesses for a never-solved gate persist by weakening. These changes affect no Lean statement.

This review concerns the written argument. It does not prove the external [dyadic theorem](../sources/families.md) or establish priority.
