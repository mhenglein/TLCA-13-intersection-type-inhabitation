# Source and Lean review of the two-label reduction

13 December 2026. [Issue 45](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/45). A separate read-only reviewer checked the [source assumptions](../sources/twonames.md), the six-rule strengthening and both conversions through [e248b4c](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/commit/e248b4c5523c4da442cfad0f2ac63fff4dcdbe03). They found the bare rules admissible and the previous three-system reduction intact. They confirmed the ground and literal cases, the restriction on all intermediate judgments and the direct compositions. In particular, the designated unused label must lie outside the bounded ground equations or the guarded table. Unrestricted and local conclusions are distinct.

## Objection on strict descent

The reviewer initially rejected the tree part. In the comparison of a with a meet of two leaves, both children of the exposed a weigh one and the other side weighs two. They read the recursive pair as those two weight-one children, which would not decrease the sum. They suggested increasing the cost of a meet.

The integrator queried Lean 4.33.1 with `#check @Regular.Layer.meet` and `#check @Regular.Layer.arr`. The binder order is A, C, B, D. The constructor has premises R A C and R B D for parents built from A, B and from C, D. Thus [the match](../formal/FrontierResearch/TwoNames/Equations.lean) with names P, R, Q, S compares P with R and Q with S. The exposed left parent has children P and Q. Each comparison pairs a child of one parent with a child of the other. In the example each sum is one. In general the extra one is strictly less than the two lost on the opposite side.

After rechecking [Layer](../formal/FrontierResearch/Regular.lean) the reviewer withdrew the objection, including the proposed change. They reported no remaining issue with the two tree and ground conclusions. The proof is unchanged. The direct query `#print axioms TwoNames.tree_ground` reports only propext, Classical.choice and Quot.sound. The consolidated verification also checks the declaring module and replays it from source.

These results concern raw binary meets and the specified ordered unfolding interpretation. The [published lower bound](../sources/families.md) is external. The reviewer ran no builds. See [issue 42](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/42) for the combined verification.
