# Source and method for the common-position criterion

13 December 2026. Use [the five-row source comparison](README.md), in particular Alessi Figs. 1-4 and Definition 14. The [projection note](projections.md) distinguishes related results for sequentiality in PCF.

The head evaluation uses the push and pop operations of call-by-name machines. See [Terui, Semantic Evaluation, Intersection Types and Complexity of Simply Typed Lambda Calculus](https://doi.org/10.4230/LIPIcs.RTA.2012.323), §4.1, Theorem 9 and reference 15 (Krivine, 2007). That algorithm evaluates a supplied simply typed term. Here the argument stream is infinite and the interpretation tests arbitrary pure terms. The stream permanently supplies the next argument. Requiring termination at a designated label on every stream gives exactly the property needed for the ω equations. This use is proved directly in [C005](../research/claims/C005.md).

The criterion concerns unboundedly many atomic-domain tests, not a general rank-based result. The literature search covered intersection types with Krivine machines, sequentiality, parallel or and TLCA 13. No priority claim.
