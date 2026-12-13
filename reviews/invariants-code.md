# Independent review of the reference evaluator

[Issue 24](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/24), 13 December 2026. A second reader checked [the program](../scripts/scott.py) from 76d5aaa against both papers, the invariant definition and the test suite. Their verdict was PASS for this scope. They found no discrepancy in parsing, path expansion, recursion, zero or missing pieces, atomless flags or mixed cutoffs. They also compared mixed columns with small finite powersets and tested dropping information at high and infinite levels. Their additional ad hoc checks have no role in the proof.

The reproducible check is `python3.12 -B -m unittest -v tests.test_scott`. The reviewer obtained 7/7 passes, including the 2,142 direct comparisons through four leaves. The atom-existence example returns the atomless triple (0, 0, 1). These tests do not validate every infinite algebra. The model argument has a [separate review](invariants-math.md).
