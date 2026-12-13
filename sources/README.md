# Source guide

Read on 13 December 2026. Page numbers refer to linked copies. No priority claim.

[Two decision results](internal.md) matches the original statements to the self-contained Lean proofs. The [Boolean model comparison](boolean.md) and [dyadic reduction](families.md) retain the earlier source and notation checks.

* [Dezani-Ciancaglini, TLCA 13](https://tlca.di.unito.it/opltlca/problem13.pdf), p. 1, PDF updated 4 February 2014, and [web entry](https://tlca.di.unito.it/opltlca/opltlcasu20.html). It credits Urzyczyn (1999) for BCD and records the rank 3 and rank 2 results of 2009. The [OpenTCS record](https://www.opentcs.cc/problems/inhabitation-for-intersection-type-systems/) explicitly uses the July 2014 snapshot. It supplies no independent status check.
* [Alessi, Barbanera and Dezani-Ciancaglini, Intersection types and lambda models](https://www.di.unito.it/~dezani/papers/abdtcs.pdf), [TCS 355 (2006), 108-126](https://doi.org/10.1016/j.tcs.2006.01.004). Author PDF pp. 4-7, Definition 2 and Figs. 1-3 specify constants and generated orders. Fig. 1 gives meet introduction via idempotence and monotonicity. Conversely meet introduction and projections imply both rules. The infinity symbol belongs only to rows explicitly listing it. HR includes the ω → φ law as well as (I). CDZ inherits the BCD rules but uses its own three constants. Definitions 11, 12 and 14, Fig. 4 and notation after Example 17, pp. 10-12, determine the typing rules. The example on p. 12 uses a vacuous binder. The λI statement on p. 27 concerns models. Keep it distinct from a restriction on witnesses.
* [Urzyczyn, TLCA 11](https://tlca.di.unito.it/opltlca/problem11.pdf), p. 1, February 2014. Its finite E uses congruence and conversion. It asks about normalization. It does not define a decision problem for recursive inhabitation or stipulate subtyping. [David and Nour](https://arxiv.org/abs/0905.1032), §6, discuss the example in a normalization context.
* [Dudenhefner and Rehof, 2017, v2](https://arxiv.org/pdf/1705.06070v2), Definitions 1-2 and §4, Lemmas 3-4. The simple semi-Thue construction uses independent atoms to track neighboring positions and symbols. Its typing rules lack the five special theories. [Dudenhefner's Rocq proof](https://github.com/uds-psl/coq-library-undecidability/blob/c7257b736763d7b2bc3bd25ac47d5fb7ce749c9c/theories/IntersectionTypes/CD_undec.v) proves CD_INH_undec. [CD.v](https://github.com/uds-psl/coq-library-undecidability/blob/c7257b736763d7b2bc3bd25ac47d5fb7ce749c9c/theories/IntersectionTypes/CD.v) takes a context and a strict type with natural-number atoms. Neither is a proof for a row here.
* [Kobayashi and Igarashi, ESOP 2013](https://www.kb.is.s.u-tokyo.ac.jp/~koba/papers/esop13.pdf) study higher-order programs and recursive types. Checking a program and synthesizing a closed pure term are different quantifiers.

## Search and limits

Inspected the author bibliography entry 123, the paper, TLCA PDFs and HTML, OpenTCS, the 29 returned [OpenAlex citing titles](https://api.openalex.org/works?filter=cites:W2139609129&per_page=50) (work metadata said 30), and targeted web searches on the five labels, Scott models, ranks and inhabitation. Hexagon API queries for “inhabitation” and “intersection types” returned zero and one unrelated hit respectively. GitHub README search for “intersection type” and “inhabitation” returned 16 hits, first ten screened, with the Rocq reduction inspected. Separate TLCA and Lean searches did not identify a matching proof. This is a bounded literature check. Other terminology, unindexed work and later revisions remain possible.

SHA-256 of the downloaded PDFs, in order TLCA 13, Alessi author copy, TLCA 11 and Dudenhefner-Rehof v2:

```text
4a3ccd0b171bb9b4c346be7efc52ede330135e605b369bdee1cdf173d0e4d447
235efd668d30991e1c3dd87269bd0e7b645afaedca18b80e33cb16c36e14fd10
3da0d589e0514624fc074fff9f080f96c87c6a4831a09b4a96ee949e21b6c935
65d141768bb12012ecec231d54cd236d2932ada7d669cc58791b23308d314d41
```

[Salvati, Manzonetto, Gehrke and Barendregt, Loader and Urzyczyn are Logically Related](https://www.cs.ru.nl/~henk/BGMS.pdf), pp. 2-3, 11-12, Proposition 3. A bound of two atoms suffices in ordinary CDV. Their ground encoding distinguishes two free atoms. In HR, mapping one to ω already gives identity a ground type. The uniform inversion argument needs a new reflection proof in each row. SHA-256 `931fbed73ad225bb26d091f162ebe69680a91dca2ff2ac209b96c306aded189c`.
