# C002 source comparison, 13 December 2026

[Issue 5](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/5). A separate Codex reviewer statically inspected 4434c427ee2ce58cba7535595c1e8dd28c1461f8 against TLCA 11, TLCA 13 and Dudenhefner and Rehof. This is the integrator's summary. The reviewer ran no builds.

The reviewer accepted the shift and recovery argument for the raw calculus. They checked the neutral and closure cases, fresh-variable test, synchronization, ground congruence and the controls. They noted that the model systems, substitution of types into equation schemes and the ACI quotient are absent from Lean.

**Objection.** Meet introduction and projections do not authorize arbitrary replacement of a meet inside an arrow. The reviewer questioned whether canonicalization still works for a ground equation applied in such a position, and asked to keep the hardness corollary separate from the Lean theorem.

**Resolution and limit.** That replacement would indeed need a proof in a different target with both ACI conversion and equations. We do not assert it. The reduction has two distinct interfaces:

1. Ordinary D modulo ACI to ordinary raw D by canonicalizing the whole input. Here there are no ground equations. Every ACI step anywhere in an arrow preserves the literal canonical tree because normalization recurses through both children. The appendix proves the judgment translation, including introduction, projections and contexts.
2. Ordinary raw D to raw D with E by shifting. The reverse direction first eliminates *all* uses of E by recovery, including underneath arrows. Only after recovery and unshifting do we return to the ordinary ACI quotient.

For instance A → (B ∩ C) and A → (C ∩ B) have identical canonical representatives before shifting. There is no need to coerce one raw arrow into the other. The [source note](../sources/recursive.md) gives the comparison. The lower bound remains a mathematical corollary relying on the published ordinary result, not a Lean undecidability declaration. The repository makes no claim for simultaneous ACI and ground conversion in the extended type equality.

A [further fresh reader](regular-reader.md) reconstructed the composition including the revised appendix. They agreed that canonicalizing ordinary inputs first and shifting second is valid. The stronger recursive ACI question remains outside this proof.
