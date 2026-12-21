# Review and formal acceptance

Apply this standard in LeanGeometry and forks. Read it before committing
to a proof strategy. Authors self-check. A different reviewer, human or
agent, examines the original source or requested statement and the final
Lean code independently. A complete PR form establishes reporting coverage
only. A successful build establishes what Lean proved.

## One standard for both readers

- **Meaning.** Locate the exact edition, tag or requested claim. Compare
  the definitions, domains, implicit and typeclass arguments, quantifiers,
  dependencies of constants, signs, normalization and conclusion. Test
  nontrivial examples and boundary cases. Check for vacuity and hidden
  conclusions, including defaults for undefined integrals.
- **Assumptions.** If an assumption cannot be removed from a proof, only
  that proof is known to use it. Derive the assumption, justify it from
  the source or identify a gap. A counterexample should specify what fails.
  A corrected or conditional theorem may qualify under its own explicit
  target. Leave the stronger claim open.
- **Proof and reuse.** Inspect the proof, test the advertised import at
  the intended type and check transitive axioms. Cite the typed client or
  give its exact use in the comparison. Apply the
  [generality principles](../AGENTS.md#mathematical-generality). To object
  to duplication, name a replacement and show how it applies. Give a
  source passage, failed client or mathematical reason for each objection.

Get an independent statement check and author confirmation before freezing
key source claims. Revisit affected decisions when definitions, assumptions
or sources change. Final review covers the actual delivered revision.

## Choosing milestones

Include every explicitly requested deliverable. Within a larger proof,
mark an intermediate lemma, proposition or theorem as a separate milestone
when its mathematical significance or independent reuse value warrants
review in its own right. Give it a precise statement and a way to check it.
Bundle routine estimates and proof helpers with the result they support.
File boundaries, commit counts and the end of a session carry no
mathematical significance.

A major source theorem can also be a milestone. Give that result one
independent verdict for the reviewed revision. Keep its parent open until
the entire parent statement is proved. A milestone does not force a PR
or end a longer assignment. See the [Ilmanen example](../roadmap/README.md#ilmanen-milestones).

## Issue the result automatically

At every completed formalization milestone or explicitly assigned result,
including a standalone lemma, the delivering agent obtains the independent
verdict, runs the checks and returns the certificate with the result. Group
internal steps in their milestone. Skip this process for prose, tooling
and exploratory attempts. A request to review alone does not authorize edits.

In a single-agent session, use an independent human review or a later
independent review session. If neither is available, report **NOT READY**
with the missing review. A helper who authored the result cannot issue
its independent verdict, even in a parallel session.

The reviewer returns one small record per public import. Use existing
review evidence and a temporary file outside the checkout. The agent
handles the file. The contributor need not fill out another form.

```json
{
  "revision": "<full commit reviewed>",
  "claim": "<exact claim and limits>",
  "source": "<revision and passage or precise requested specification>",
  "module": "LeanGeometry.GMT.Rectifiable.Density",
  "declarations": ["LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt"],
  "author": "<proof author>",
  "reviewer": "<independent reviewer>",
  "comparison": "<source comparison, proof and client evidence, remaining limits>",
  "verdict": "pending"
}
```

Use `pass` only for a positive independent verdict on this exact scope.
On a trusted, clean checkout run from the root

```sh
python3 scripts/acceptance.py "$review" > "$report" 2> "$log"
```

Use fresh output paths outside the checkout. Return the report and link the
log if needed. The [script](../scripts/acceptance.py) checks the revision,
builds and tests the main package with warnings fatal, runs the library
audit and probes the listed declarations from the advertised import. It
checks for a recorded verdict and distinct names. It cannot authenticate
identities or decide mathematical fidelity. Never compose a review on
someone else's behalf. Only a zero exit with a complete certificate counts.

If the review, revision or checks are unavailable, interrupted or fail,
report **NOT READY**, the exact claim, missing evidence and next step.
Do not commit just to issue a certificate without authorization. For a
separate package or a client outside the main library, use the same review
standard and issue the report with its own revision, strict build, tests,
client and axiom audit. The root script covers only the main library.
A certificate grants no merge authority and leaves required CI in force.

## Before merging into main

Every PR into `main` needs a verification certificate in the required
`check` job, including contributions from maintainers, agents and forks.
This job records the PR head, the base and the tested merge commit.
For documentation, tests and tooling alone the CI record suffices.
It carries no verdict on mathematical fidelity.

Use the [local contribution checks](../CONTRIBUTING.md) when planning a
change and before publishing a PR. They reuse the CI scope and certificate
checks. The upstream CI run remains necessary, as does independent
review of every mathematical contribution.

1. **The independent reviewer** compares each delivered result with its
   source at this revision. One report can cover several declarations
   under one import. Preserve the limits of partial or corrected results.
   Use a pending report for unfinished work. It cannot clear the check.
2. **The author or lead agent** gathers the independent reviews and runs
   the issuer above on the clean PR head. Post each complete main-library
   certificate as the sole text of a comment on this PR. Use the PR's
   head SHA, even when working on a fork. Keep evidence outside the Git
   tree so attaching it leaves the reviewed commit unchanged. An agent
   needs the user's authorization to publish comments or edit a PR.
3. **The lead** links each comment once in the
   [PR description](../.github/PULL_REQUEST_TEMPLATE.md) on a plain line
   in this format, replacing the example with the actual URL.

   ```text
   Certificate: https://github.com/OWNER/REPOSITORY/pull/NUMBER#issuecomment-ID
   ```

4. **CI** runs Lean on the proposed merge. On a separate read-only runner
   the [collector](../scripts/pr_certificate.py) reads the live PR and
   checks revision, comment origin, report structure and package coverage.
   For the main library the issuer and collector both require one library
   audit and a printed type and axiom list for each named declaration in
   order. They reject reported extra axioms. The collector checks the
   submitted text. It does not replay the client or compare its type
   with the source theorem.
   Its summary links the submitted evidence. The run artifact preserves the
   checked text and its digest. Retargeting the PR or editing its description
   restarts CI. Add all links in one edit. Editing a comment alone does not
   trigger CI, so rerun the check after changing evidence. A push requires
   review and reports for the new head.
5. **The maintainer** checks the head, the CI artifact and the actual diff
   before merging. Verify who supplied the independent judgment and that
   every delivered claim is covered. Compare the review trail with the
   archived evidence if a comment changed. Require fresh evidence when the
   comparison changes. Withhold the merge on any discrepancy.

The path check sets a minimum. A matching report for one theorem cannot
establish coverage of another theorem in the same package. Include all
mathematical contributions even in paths classified as tools. Keep durable
links to the reviews, since Actions artifacts expire. The records are
unsigned. A digest identifies the checked text and cannot establish
the reviewer's identity. No contributor signing key is required.

### Separate packages

For each affected subproject use a separate comment containing just one
`json` code block. Reuse the independent review's `revision`, `claim`,
`source`, `author`, `reviewer`, `comparison` and `verdict` fields. Give the
repository-relative `package` directory and four strings with passing
evidence for `client`, `build`, `tests` and `axioms`. Include commands,
results and stable log references. The maintainer verifies those logs.
The main build only covers its own targets.

The checker distinguishes `papers/Tosatti-KAWA` and its `QinBridge`
subproject, `examples/starter`, and each generated library under `compat/`.
Check both paths of a move. For a new package, confirm the scope mapping
before relying on the check.

### Repository setup

Require a PR and GitHub Actions status `check` for everyone, including
maintainers. Keep deletion and force pushes to `main` blocked and allow
no bypass. Set required GitHub approvals to zero and leave last-push
approval off. The maintainer can merge their own PR after the checks and
scope review. A mathematical contribution still needs an independent
verdict on that revision. Permission to run CI for an unfamiliar fork is
a separate GitHub permission.

The [workflow](../.github/workflows/lean.yml) uses the base branch's
checker once present. On first installation, review the proposed checker
itself and verify the rollout PR manually. Treat
changes to the workflow and its trust settings as requiring special review.
The job uses `pull_request` with read permissions. No signing keys or
write token are supplied. A passing check alone cannot authenticate a
human or agent.

If we sign verification records, a protected LeanGeometry workflow will
attest to the checked artifact and its head, base and tested merge.
Keep signing authority out of jobs running contributor code. A signature
would establish provenance of the machine record. The mathematical verdict
still belongs to the independent reviewer. Signing is not enabled.

## Reading a certificate alongside a proof

The optional [reader](../examples/proof-view/README.md) helps a reviewer
inspect the argument. Its links are editorial. The certificate records
the independent verdict on a specific claim, source and commit, together
with the program checks. Only the stated scope carries that verdict.
For example, a review of the disappearing plane through the origin with
multiplicity one leaves translations and larger multiplicities open.
Sharing a declaration with a reviewed result cannot transfer its verdict.

Use the existing comparison to explain limits. If a reader is helpful,
attach that same certificate without issuing a second one. A changed
reading note needs its own correspondence check. It cannot amend an
earlier verdict. Acceptance never requires a reader page.
