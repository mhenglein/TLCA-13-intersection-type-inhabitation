# Independent reconstruction before reading Lean

13 December 2026. Read-only agent `bridge_reader` for [issue 55](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/55). Integrator summary of the initial reading and reply to revisions. The reader used [TLCA 13](https://tlca.di.unito.it/opltlca/problem13.pdf) and the [Sc](../paper/boolean.tex) and [graph](../paper/families.tex) papers only. The reader did not open Lean or earlier reviews. The [source audit](bridges-source.md) was separate.

## First reading

For a tower, take threads of compatible rows. A row with arbitrarily late descendants lies on a thread. At each fixed level finitely many other rows eventually vanish. Thus two descriptions of the same set of threads agree on all rows sufficiently far ahead. A finite list of pieces can be moved to one stage, followed by a stage where the grouped joins and disjointness hold literally. This gives a selection.

The reader tried early selections on rows lost later. The attack fails if induction compares every coloring at every stage, because the children quantify over all later stages too. For the reverse construction list all subtests at all current colorings. Choose one counterexample for each false test and refine by their nonzero intersections. Each later selection groups the rows into a split. Each failure already has a selection at the next stage.

For an open formula bind slot zero first so it is the innermost new binder. For n slots the new prefix from outside in is n−1 down to 0. Old binders prepend the same entry on each side. Every tuple extends to a total assignment by repeating its first entry. A positive length makes this work even with gaps and leaves neither tuples nor assignments on an empty domain. The reader also checked the induction replacing a guarded graph by its represented vertices.

## Objections and disposition

The reader found both arguments sound, but considered the first drafts too compressed. The revisions spell out live successors, the maximum stage, induction over all stages and colorings, empty cells, and finiteness of the list of requests. A zero cell retains its split variables and forces each to zero. In the graph proof the positive prefix precedes extraction, including guards on the new binders. The vertex v has representative {v_L,v_R}.

The reader checked the revisions and reported no remaining mathematical objection. Two optional wording points were to keep the atom claim within the language without falsity, and to specify which level contains the live rows. The proof fixes that language in its first sentence and projects to the common earlier stage. No new assumption was added.
