# Reading the recursive question across the five alphabets

Checked on 13 December 2026. [TLCA 13, p. 1](https://tlca.di.unito.it/opltlca/problem13.pdf) asks for five separate decisions and points to [TLCA 11, p. 1](https://tlca.di.unito.it/opltlca/problem11.pdf) for recursive intersection types. Its [online version](https://tlca.di.unito.it/opltlca/opltlcasu20.html) makes the same distinction. Both PDFs are dated 4 February 2014. See the [source guide](README.md) for checksums. TLCA 11 specifies a finite equation set, its generated congruence and conversion of a typing, then asks about normalization. It does not require the fresh-name interpretation.

[OpenTCS](https://www.opentcs.cc/problems/inhabitation-for-intersection-type-systems/), first paragraph and Background and progress, includes the corresponding recursive extensions of the named systems. It flags its entry as unverified and bases its status on a July 2014 snapshot. It specifies neither the available constants nor the exact new equality. It motivates the following extra case, independently of any claim about current open status.

## Precise choice

Start with [Alessi, Barbanera and Dezani-Ciancaglini](https://www.di.unito.it/~dezani/papers/abdtcs.pdf), author PDF pp. 4-7 and 10-12, Definition 2, Figures 1-4 and Definition 14. Use [the original rows](../research/problem.md) unchanged as the base. Adjoin **two fresh names**. Keep their distinction from all old constants. Use every old special law and the full structural rules, including greatest when the base has Ω. Retain ordinary pure lambda terms. A closed witness must also be scoped at zero. Add the two exact equations of TLCA 11 on the fresh names. Conversion changes the result type of a judgment. The first reading uses the generated ground congruence. The [second reading](regular.md) uses equality of ordered unfoldings, leaving the old constants as extra leaves. The [two-name proof](twonames.md) applies with those leaves present.

The [source theorem](families.md) has a [direct Lean proof](internal.md). [Closure](../formal/FrontierResearch/Family/Closure.lean) checks universal closure and both extension results starting with open formulas. Only the positive six-rule lemma and the CDZ part of the [previous equivalence](../research/claims/C015.md) are needed. No result about normalization, coinductive subtyping, schematic equations, or priority follows.

## Boundary

The fixed pair is enough for a lower bound on the uniform problem where the equation list or guarded table and the type are input. It says nothing universal about every individual fixed extension. For example, adding only conversions on the original HR alphabet preserves its existing witnesses for all inputs. In the new alphabet the input a itself has no witness. The original five classifications, [Curry D with no extra names in the two-label example](../research/claims/C016.md) and [the fresh-name extension](../research/claims/C018.md) are different assertions.
