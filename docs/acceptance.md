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
Link evidence in the [PR](../.github/PULL_REQUEST_TEMPLATE.md) once.
A certificate grants no merge authority and leaves required CI in force.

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
