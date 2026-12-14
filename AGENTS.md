# Research operating rules

The repository is the shared memory of the project. A chat, notebook, local
branch, or issue comment may contain useful context, but an important result is
not part of the project until it is recorded here.

## Before starting

Read these files in order:

1. `research/problem.md` for the exact question and notation.
2. `STATE.md` for the current frontier and active ownership.
3. `research/INDEX.md` and `research/registry.json` for existing records.
4. The relevant approach, claim, experiment, or conjecture record.

Search open issues and recent pull requests before repeating an approach. Use a
scoped issue claim for non-trivial research, review, formalization, tooling, or
documentation work. An unassigned record or a quiet branch is not free work.

## Established problem statement

Once the user approves the problem statement, `research/problem.md` is read-only
for agents unless the user explicitly authorizes a change. Record ambiguities
and proposed corrections in a GitHub Issue. Explore variants in separate
research records, clearly distinguishing them from the approved problem.

Update `STATE.md` and research records within your assigned scope as knowledge
changes. New findings do not authorize changes to the approved research target.

## Scientific method

- Take one precise question at a time. State the target, assumptions, and acceptable outcomes.
- Write an end-to-end route before substantial implementation or formalization.
- Define every object, constructor, transition, quantifier, and boundary case.
- Test the weakest statement that would answer the question. Do not replace a missing global argument with a growing list of local lemmas.
- Try targeted falsification early. Keep a direct independent predicate or checker for important witnesses and counterexamples.
- Separate conjectures, proof sketches, ordinary proofs, formal proofs, and bounded computation.
- A bounded or interrupted search is `UNKNOWN`, not `NO`.
- Record failed, repaired, and inconclusive attempts. Preserve the old argument and link the repair.
- Finish each investigation with result, evidence, confidence or status, limitations, implications, and one next question.
- If a claim changes, inspect its dependents and record which uses were rechecked. Do not silently leave an old claim at a known entry point.

## Canonical records

`research/registry.json` is the source for record metadata. `research/INDEX.md`
is generated. Stable IDs are never reused:

- `Axxx`: approach or workstream.
- `Cxxx`: exact mathematical claim.
- `Exxx`: reproducible experiment.
- `Qxxx`: open conjecture or structural hypothesis.

Each record has `id`, `title`, `status`, `path`, `owner`, `next_step`,
`depends_on`, `evidence`, and `reviews`. Evidence and review paths are
repository-relative. The checker enforces the record shape and status rules; it
does not prove mathematics. A `C` record marked `established` or `refuted` must
name both evidence and review paths.

Keep source papers in `sources/` with provenance and checksums. Keep dated
working notes in `notes/`. Keep compact, reproducible outputs in `results/`.
Never commit credentials, scratch exports, or extracted private data.

## Collaboration and integration

Exploration may be parallel. Integration is serialized and reviewed.

- Use a named branch and separate worktree for each implementation or proof attempt, branched from current `origin/main` rather than from another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, and if a speculative multi-step route is not yet ready for `main`, keep pushing to the same branch instead of stacking new branch names. If a repo already has more than 5 unmerged worker branches, integrate and retire ready branches before opening new ones.
- Give each worker a base commit, exact question, allowed paths, dependencies, limits, and required evidence.
- Use one writer per path. Shared ledgers, generated indexes, import aggregators, and workflows need an explicit integrator.
- Research workers do not publish directly to `main`. An owner-authorized integrator reviews and validates the combined tree.
- Record a visible issue claim with session, base SHA, branch, write paths, excluded paths, validation plan, and local-only work.
- Release file ownership explicitly when stopping, completing, or handing off. A timestamp, missing assignee, or queued task does not release a path.
- Preserve disagreements and competing results until evidence resolves them. Do not overwrite a worker's branch or use force updates.

Before integration, re-read the current `main`, issue comments, and branch
heads. Check the actual patch and declarations, then run the relevant checks on
the combined tree. Record exact revisions and distinguish `PASS`, `FAIL`,
`PENDING`, `SKIPPED`, and `NOT RUN`. A skipped check is not a pass.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.

## Formalization and review

Use formalization when it resolves a named semantic risk, disputed implication,
or stable critical dependency. Keep existing proof interfaces stable while an
argument is still being explored. A compiled theorem is not a complete result
until its ordinary meaning, hypotheses, imported definitions, and dependency
scope have been read back.

Independent review should check definitions, quantifiers, both directions of a
reduction, imported theorem hypotheses, and coverage or termination. A second
implementation that repeats the same optimization is not independent evidence.

## Reproducibility

Record commands, inputs, seeds, limits, tool versions, source hashes, and the
commit used. Run the repository checks after organizational changes and the
experiment commands relevant to changed files. Run `scripts/reproduce.py` from
a clean committed checkout before calling a result reproducible.

## Publication standard for all manuscripts

This standard applies to the main article, every companion and appendix, and
all later revisions. Editable LaTeX in `paper/` is authoritative. Maintain the
existing public PDF paths, especially `output/pdf/inhabitation.pdf`, and the
standalone source archive. Do not maintain an alternate Markdown paper.

- Use the standard single-column 11pt A4 article class and the common style.
  Use Latin Modern or Computer Modern with matching mathematics, black text on
  white, margins near 3 cm, justified indented paragraphs, simple page numbers
  and unobtrusive clickable links. Let LaTeX paginate. No banners, coloured
  panels, decorative rules, page quotas or manually laid out pages.
- Use a conventional title, existing byline if present, date and abstract.
  State the problem, principal result and central idea early. Give the context,
  assumptions, notation, argument, examples and limitations in academic English.
  Use numbered sections, semantic theorem and proof environments, aligned maths,
  automatic labels and references, and the shared BibTeX database. Keep lengthy
  supporting constructions in appendices or companion articles.
- Preserve quantifiers, definitions, intermediate proof obligations, controls,
  counterexamples, qualifications, citations, attribution and authorship. Separate
  prior results, proved claims, conjectures and open questions. State the scope
  of machine verification and any paper-only arguments. Keep declaration links,
  toolchain, reproduction instructions and the AI disclosure together, without
  repeating the disclosure throughout a collection. Preserve axiom audits.
- Follow the issue, worktree and review rules above. Compare with the last
  published edition and formal statements. Have an independent reader assess
  readability and mathematical fidelity. Record concerns and their resolution.
  Rebuild every paper from clean source and the standalone archive. Include
  required styles, references, figures and a documented command. Check the logs
  for glyphs, overflow, missing citations, broken references and other material
  warnings. Render and inspect every page, including equations and transitions.
- Refresh live references, the README links to the primary PDF, source and ZIP,
  and matching public PDFs. Run repository checks, compare the distributed
  artifacts with the clean builds and verify the published files, links and
  commit on GitHub. Preserve dated evidence as history. Publication here means
  the authorized repository only. External submission needs separate authority.
