# Finite equations and ordinary hardness

Inspected 13 December 2026. See [the main guide](README.md) for the original PDFs, provenance and SHA-256 values.

* [Problem 13, p. 1](https://tlca.di.unito.it/opltlca/problem13.pdf) asks about recursive intersection types and points to [Problem 11, p. 1](https://tlca.di.unito.it/opltlca/problem11.pdf). The latter gives a finite set of equations, least congruence and a conversion rule. It leaves the base system implicit. [C002](../research/claims/C002.md) uses pure Curry D. It does not transfer to the five finite alphabets by adding new atoms.
* [Dudenhefner and Rehof, v2, 21 August 2017](https://arxiv.org/pdf/1705.06070v2), pp. 2 and 6, Definitions 1-3, Problem 1, Theorem 1. Their lower bound is for ordinary terms, countably many atoms, arrow and intersection, no top, and empty-basis inhabitation. In projections they use commutativity. We use both projections. The lower bound for rank and order three suffices for unrestricted ordinary hardness. It is external prior work. The Rocq CD judgment linked in the main guide has a different input convention.
* [van Bakel, Strict Intersection Types for the Lambda Calculus](https://www.doc.ic.ac.uk/~svb/Research/Papers/Survey.pdf), author version of ACM Computing Surveys 43(3), 2011, pp. 31-32. Theorem 6.14 is conservativity of BCD over essential assignment on its language. Lemma 6.16 and Theorem 6.17 relate top-free typing to normalization. These results motivated a comparison, but do not state C002 for arbitrary ground equations. SHA-256 `77b898b0f7ce6f2745e4f26ba99697a64cef362801dea2ee3421e0625dfdb6b2`.
* [Coppo, Recursive Types: the syntactic and semantic approaches](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1023-2.pdf), 1998, Definitions 2, 3 and 11, separates least congruence from equality of unfolded trees for simple types. Its typability question fixes the term, whereas here the input specifies a type. SHA-256 `e17edc4ccada498244bec710fa6633e1085dd46f984c036e70359ce924bb6c7a`.

## The exact interface

Dudenhefner and Rehof use meet modulo associativity, commutativity and idempotence (ACI). To translate, fix a computable order on raw finite trees. Normalize recursively. A normalized arrow has normalized children. At a meet flatten its top-level factors after normalization, sort and remove duplicates, and right-associate. A singleton is its sole factor. There are no empty meets. This respects each generating ACI equation and replacement inside a constructor.

Translate a context pointwise. Lookup, abstraction and application then translate literally because normalization commutes with arrow. To introduce a meet, project the two normalized types to the required factors, then rebuild their normalized union on the same term. To eliminate, project all the desired factors from that union and rebuild the selected side. Thus each ordinary source witness yields a raw witness at the canonical type. In reverse, every raw proof projects to a source proof modulo ACI. The canonical type represents the original one. This proves equivalence on the reduction inputs without postulating contextual conversion in the raw calculus. De Bruijn numbering of terms is independent of normalization of types.

## Limits of the search

Targeted queries on recursive intersection inhabitation, conservativity and BCD normalization led to the above comparisons. No exhaustive search of all unpublished work was possible. The argument here is independent of an assertion about who first found it.
