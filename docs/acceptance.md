# Review and formal acceptance

For ordinary mathematics, [check the branch](../CONTRIBUTING.md#before-opening-a-pr)
and give the independent mathematical judgment alongside the work.
A paragraph in the PR or an existing source comparison is enough.
The required CI job records the tested revisions and automated checks.
[Package and migration reports](#issue-the-result-automatically) are
a separate procedure for changes that cross those boundaries.

## One standard for both readers

### Independent source review

The lead or solo prover arranges early independent review under
[the project rules](../AGENTS.md#mathematical-generality). Reassess
on expansion. Keep required human review and author confirmation.
Without independent review leave the affected freeze and delivery
**NOT READY** and continue other authorized work.

1. **Expectation.** Start without inherited chat (`fork_turns="none"`
   in Codex). Use only standing instructions, the request, primary source,
   applicable errata and agreed decisions. Keep the roadmap, searches,
   proposed types and opinions out. Preserve the edition, passage, inputs,
   quantifiers, shared choices, conclusion and intended client before
   exposure. With read-only access return this record to the lead for
   preservation. Continue with the same reviewer once recorded.
2. **Initial judgment.** Now receive the exact revision, candidate paths,
   checks and local commands. Apply [the comparison](#comparing-the-statement-and-proof)
   to the independently specified client. Record the initial judgment
   before opening previous reviews, author reports or mixed handoffs.
   Keep the review read-only with respect to the proof.
3. **Reconciliation.** Compare previous findings and resolve each material
   objection. Link the first expectation, decision, evidence and actual
   revision in the existing comparison. Disclose participation. Replace any
   reviewer exposed too early or involved in proving, integrating or
   repairing this result or its helpers. A new session cannot cure that.

After compression recover the saved stage and only its permitted inputs.
Where authorized separate records exist, continue from them without
requesting acknowledgments. Group related helpers with the claim.

### Comparing the statement and proof

For a fresh review, [reconstruct the target independently](../.agents/skills/lean-statement-audit/SKILL.md#reconstruct-the-mathematics-independently).
Use the source passage and applicable errata or the user's specification.
Determine what a caller can assume and must obtain before consulting the
submission or earlier reviews. Reserve the full LeanAFskills audit for
frozen claims with a manifest.

1. **Fidelity.** Compare that target with the Lean statement. Check
   domains, endpoints, signs, normalization and the entire conclusion.
   Preserve quantifier order and which parameters a constant or shared
   witness may depend on.
2. **Definitions and assumptions.** Trace definitions, bundled fields and
   predicates to their bodies or a matching review. Check implicit and
   instance arguments for hidden restrictions or a disguised conclusion.
   Can all premises hold together? If doubtful, seek a nondegenerate joint
   example or derive them from the source inputs. Failure to find a
   witness alone does not establish inconsistency. Check integrability,
   finiteness, differentiability and nonzero denominators where Lean's
   default values could change the meaning.
3. **Proof.** Inspect the argument. Respect any required proof method.
   Otherwise a different proof can suffice. Require shared witnesses in
   one conclusion. Run a client at the independently
   expected type through the advertised import. Cite it or give its exact
   use in the comparison. Use the automated build, tests, placeholder
   checks and transitive axiom audit for the reviewed revision.
4. **Library value.** Check the [generality](../AGENTS.md#mathematical-generality),
   intended use and compatibility with existing definitions. To object to
   duplication, name a replacement and show how it applies. When the
   existing call already meets the intended use, prefer direct reuse.
   Judge [the value of a public name](architecture.md#when-a-public-name-helps)
   by what the caller gains, regardless of proof length. See the
   [restriction example](../roadmap/mathematical-review.md#restricting-a-varifold).

Compare earlier findings before giving a verdict. Locate each material
objection, give a passage, failed use or mathematical reason and explain
what would resolve it. Group consequences of the same issue.

Get an independent statement check and author confirmation before freezing
key source claims. Revisit affected decisions when definitions, assumptions
or sources change. Final review covers the actual delivered revision.

## When to start acceptance

Infer the intended use from the request, the ongoing goal and any agreed
deliverables. Use the same rule in a fork. Carry that purpose through
“continue” and related lemmas. A successful check, a new file or the end
of a session alone does not trigger acceptance.

- **Exploring.** For a conjecture, trial proof, exercise or intermediate
  lemma, run [focused checks](agent-feedback.md#choosing-a-check).
  Report what was checked, under which hypotheses and what remains open.
  A locally verified result can support further work. No certificate,
  pending report or separate reviewer is needed for each experiment.
- **Delivering.** When the user wants a final formal result, an agreed
  delivery milestone, certification or a contribution, start the
  [delivery checks](#before-merging-into-main) automatically for
  the promised scope, even for one lemma. Include its earlier exploratory
  steps and affected callers. Group internal lemmas with their result.
- **Reviewing.** Give feedback on a requested argument without changing
  files. For a formal verdict apply the full standard to the exact revision.

For a bare “prove this lemma” with no delivery context, do the proof and
report the local checks. Reassess when its use changes. Ask only when a
material ambiguity affects scope or a commitment. A request to defer
review can leave work in draft. Every mathematical contribution to
[main](#before-merging-into-main) still needs current independent review
and evidence. No inferred purpose authorizes delegation or publication.

## Choosing milestones

Review new public foundations first. Match the intended meaning against
an existing characterization, uniqueness theorem or equivalence with an
established definition. Check the hypotheses and the direction needed by
callers. If that settles the question, stop. Otherwise reuse a
[distinguishing example](../roadmap/mathematical-review.md#what-does-an-executable-property-check)
or add the smallest useful property for the remaining doubt. An example
only rules out the alternatives it separates. There is no example quota.

For formal delivery independently review changes to mathematical meaning,
including affected uses of public interfaces and substantive revisions
of accepted results. Pure prose and tooling require no new mathematical
analysis. Check changed mathematical claims regardless of file location.

Cover every promised result, standalone contribution, major source
result, correction and delivery milestone. Within a larger proof,
mark an intermediate result as a milestone when its mathematical importance
or independent reuse value warrants a verdict of its own. Give it a precise
statement and a way to check it. Bundle routine helpers with their caller.
One verdict per scope and revision suffices even if several categories
apply. A planning milestone alone does not turn a trial into a delivery.
See the [Ilmanen example](../roadmap/README.md#ilmanen-milestones).

## Limits of a result

- Keep unfinished proofs and placeholders in isolated drafts. Review
  completed parts on their merits and leave missing conclusions open.
- Derive extra premises or justify them from the source. A failed rebuild
  after removing a premise shows only that the current proof uses it.
  A useful conditional result can qualify under its own explicit target.
- For a correction, link the source statement and counterexample in the
  source index. State exactly what fails and what the correction proves.
  A counterexample to the original range need not prove sharpness.
- For a generalization, check that specialization recovers the full source
  result with the original assumptions. Keep the parent open until all
  conclusions hold together with the required shared choices.

## Reusing a review

Reuse a complete independent verdict for the same commit, source and
scope if its evidence still holds. Reopen disputed points and their
consequences. For a new head, cite the original reviewed revision and the
analysis still applicable in the review. If a blocking
change is in progress, defer repeat work on unaffected points until the
fix is ready. Keep the result pending. Check the changes since the
reviewed revision. Confirm the verdict still applies and rerun affected
checks. Reissue required migration reports for the exact new head.

| Change | Focus of the new review |
| --- | --- |
| Unrelated edits or a file move | Confirm the mathematics is unchanged. Retest moved imports and callers. |
| Proof rewrite | Verify the statement and its definitions still agree. Inspect the changed argument. |
| Assumptions, source version or errata | Reconstruct the affected claims and check their uses. |
| Definition, instance or dependency pin | Follow the change into downstream results and clients, even when printed statements match. |

### Locating a changed definition

Start with the diff from the **reviewed commit** and the existing client.
If the meaning of a familiar statement is in doubt, compare its inputs
on two trusted, clean builds. For a definition choose a theorem whose
statement uses it. For example, on each revision run

```sh
python3 -B scripts/review_inputs.py LeanGeometry.GMT.Varifold.Basic \
  LeanGeometry.GMT.Varifold.weight_apply > "$out"
```

Set `out` to a different temporary path outside the checkout each time.
After both commands succeed, compare the files with `diff -u "$old" "$new"`.
Each file lists the revision, import, pins, a digest of the theorem type
and digests of the local declarations reached through it. A changed row
locates a comparison to make. Use `python3 scripts/check_imports.py MODULE`
to find potentially affected clients. Skip this step if the diff and the
existing evidence already settle the question.

The [local helper](../scripts/review_inputs.py) reuses the
[LeanAFskills driver](../.agents/skills/lean-orchestrator/scripts/StmtCheckDriver.lean).
It hashes normalized expressions, including local definition bodies and
constructor types. It ignores proof terms, metadata and binder names.
External references stop at names and owning modules. Check actual
dependencies, changes to the proof, public visibility, intended use and
source revisions separately. A match grants no approval. A difference
can be mathematically harmless. See the [projection example](../roadmap/mathematical-review.md#what-does-an-executable-property-check).
For a frozen challenge, `lake comparator` compares selected declarations
and their dependencies. Entries in `definition_names` are solution holes,
so leave fixed definitions out of that list. For independent replay,
`leanexport` and `lake check` (optionally `--paranoid`) can check selected
exports. The library audit also catches unused local axioms. These tools
are optional diagnostics. No snapshot is required for a PR.

## Before merging into main

Start with the [whole branch](../CONTRIBUTING.md#before-opening-a-pr).
A contributor should be able to answer three questions.

1. **What was proved?** Compare every promised conclusion with the source
   or specification. Explain corrections, missing conclusions and extra
   assumptions. A conditional result can be valuable on its own terms.
2. **Who used and checked it?** Show a working downstream call through the
   advertised import. Cite the independent reviewer, revision, source and
   judgment, including any limits. Keep this in the review itself or link
   the existing record. Revisit the affected decisions after changes.
   Keep the result pending if independent review is unavailable.
3. **What did CI test?** Confirm the submitted head, base and tested merge.
   Require the `check` job on that combination. For library changes the
   [project runner](../scripts/ci_project.sh) builds the library and
   registered tests together with warnings as errors. It exercises
   independent clients, both Starter routes and the knowledge map.
   CI checks pins, external sources and licenses and current imports.
   For routine changes the worker runs the base revision's
   [transitive axiom audit](architecture.md#import-checks-and-verification)
   on the current library and vendor inventory, including private
   declarations. A documentation-only run records when Lean was skipped.

For an ordinary main-library change this completes the submission.
No mandatory claim list, certificate issuance, report comments or replay.
CI can check a real application while missing a weaker mathematical
statement. The maintainer checks the review and the scope before merging.
For local delivery without a PR, run the applicable strict checks on the
actual revision and report the results and any gaps. Publication always
requires separate authorization.

### How CI reads the whole PR

The local `--base` check and CI use the same
[Git comparison](../scripts/ci_scope.py). GitHub's
[PR files endpoint](https://docs.github.com/en/rest/pulls/pulls#list-pull-requests-files)
stops at 3,000 files. Neither the endpoint nor its file count controls
audit coverage. Use the full Git history for large and small contributions.

- **Evidence** follows every change from the unique merge base of the
  destination and PR head to that head. Advancing the destination alone
  does not add claims to the PR. Renames are deletions and additions, so
  moving across projects requires checking both owners. A deleted paper
  configuration still counts for evidence. Only a surviving configuration
  can justify registering a new runner.
- **Build coverage** also includes the diff from the destination to the
  exact tested merge. The collector verifies both parents in order and
  checks the union against the projects actually selected for testing.
- **Completeness** requires full commit IDs, reachable Git objects and a
  single merge base. Git must finish both NUL-delimited comparisons
  successfully. The raw status and path records must agree with the
  complete name list, including spaces, tabs and newlines. A missing
  object, ambiguous base, empty proposal or malformed stream blocks
  acceptance. Fetch the full history and resolve any ambiguity before
  rerunning the check.

The required job checks out the trusted base and fetches
`refs/pull/<number>/merge` from the destination repository. This supplies
the head history for a fork without checking out its files or running its
checker. The merge ref must still match the workflow SHA. Before and after
collecting evidence the GitHub API must identify the same open PR, base
repository, `main` branch, base SHA, head SHA, test merge and PR body.
Ordinary changes need no comment access. For required reports,
the collector checks that each linked comment belongs to that PR,
then rereads its origin and text.
A later edit to a comment alone may leave an old green result visible.
Before merge, compare the live body and every linked comment with the
archived receipt at the actual head, destination and tested merge. If
these change, refresh the affected verification and have the required
check run on the current combination. The deployed base governs a PR
that changes its own checks. Test the proposed reader separately.
For a large receipt, use the full `verification.md` artifact and verify
its digest when only a summary fits in Actions.

### Receiving a contribution

Use the same standard for a fork and for the maintainers' own work.
Start with the promised mathematics and actual diff, including changes
outside the named claims. Match them to the reviewed source, assumptions,
conclusions, working client and CI evidence at this head. An independent
review supplied by the contributor can satisfy the review requirement.
When it covers the contribution and the evidence checks out, reuse it
directly. The maintainer decides if the result fits the public library.

The contributor can relay the review. Identify the author and reviewer
and give the mathematical grounds for the decision. A reviewer must have had no part in producing the
result and must form their own judgment. A fresh
agent can do this under the same account, subscription and model. Use
the concrete comparison and review trail. Do not request legal identity,
private transcripts, separate accounts or an independence label.

For a new or changed public foundation, check its mathematical meaning
first. For a dispute, isolate the decisive question and follow its effects
into callers. If independence is in doubt, keep the result pending until
clarification or a fresh independent review resolves it. Pointing out
a gap is review work. Writing the fix makes that reviewer a contributor
to the revised result. For a failed check, scope mismatch or missing evidence,
keep acceptance pending. Point to the affected declaration or log, the
failed use or mathematical gap and what would resolve it. Ask the
contributor to repair, verify and update the same PR. Recheck affected
points under the [reuse rules](#reusing-a-review). See the
[restriction example](../roadmap/mathematical-review.md#restricting-a-varifold).

Keep durable review links since Actions artifacts expire. Reuse a sound
review directly. The scope decision belongs to the receiving team.
Neither paths nor names can detect an omitted conclusion. Include changes
to mathematics even in files classified as tooling. Never run Lean or
Lake on untrusted contributions in a privileged job.

## Issue the result automatically

**Only when the branch check requests reports.** This includes new
project retirements, changes to independent projects or vendored Lean
and mixed contributions affecting those packages. It also covers main
results changed with the root build inputs, upstream inventory or
retirement manifest. Check public effects of a changed lock even if
there is no new declaration. The trusted destination controls rollout.
The combined P7 and P8 migration needs full evidence under both readers.

For each requested scope collect its independent judgment. Use the
[separate package procedure](#separate-packages) for package logs and
[retirement procedure](package-retirement.md) for transfers. For main
certificates use the issuer below. Return **NOT READY** and state the
missing evidence if a required check or verdict is unavailable.

For [direct upstream reuse](knowledge-map.md#varifold-restriction), cite the
pinned theorem, import, checked application and axiom evidence in the existing
source or milestone record. Include the match to the source in the independent
review at delivery. Distinguish what the library proves or translates from
what it makes available through a public import. Credit the defining
project. Never create an alias just to obtain a certificate. An anonymous
example documents the application and still needs the independent review
and evidence for the named result.

Check [review independence and order](#independent-source-review).
A report can cover related results together. A reviewer's name alone
cannot establish independence.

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

### Who provides the result?

`module` is the public LeanGeometry import a client will use. List exact
Lean names in `declarations`. Add a `providers` entry for every upstream
result and every name outside `LeanGeometry.*`, including local instances.
Each value is the **defining module**. An omitted entry requires a local
definition. For example, these fields describe a mixed review.

```json
{
  "module": "LeanGeometry.Imports.Bundles",
  "declarations": ["CovariantDerivative.trivial_contMDiff", "CovariantDerivative.trivial_apply"],
  "providers": {
    "CovariantDerivative.trivial_contMDiff": "LeanGeometry.Imports.Bundles",
    "CovariantDerivative.trivial_apply": "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial"
  }
}
```

The issuer checks public visibility and reads the defining module from
Lean's environment. A declaration visible only through the private audit
helper fails. Compare the actual signature, hypotheses and a meaningful
application independently. The module name alone cannot establish fidelity
or dependency provenance. Reissue older reports lacking provider evidence
after [confirming the review](#reusing-a-review) at the current revision.

### Build provenance

A clean Git status does not establish the origin of ignored build products.
[Beam checkpoints](https://github.com/leanprover/lean-beam/blob/10c7238efd7915bba2a7cca951c32b8485b8fa2e/docs/SYNC_AND_DIAGNOSTICS.md#L337-L366)
and restored artifacts can leave `lake build --wfail` without the original
warning log. Even byte-identical `.olean` files can differ in this respect.
For pinned upstream products, check the producer, exact inputs, toolchain
distribution, strict job result and corresponding logs. Even a failed
strict build can leave a usable archive. A successful transfer or signature
alone cannot establish that the build passed.

For [GitHub attestations](https://cli.github.com/manual/gh_attestation_verify),
verify the exact file before unpacking. Match its digest, repository, source
commit and signer workflow to the expected release. Compare the signed
run and attempt with the successful production job and its strict logs.
A signing job can run on a different machine. A signature on a CLI release
does not cover a package cache from the same run unless that file is
also a verified subject. For a Lake export cover both the mapping and
the archives. A restored trace can omit the original inputs and command.
Keep the producer's diagnostics and successful result independently.

For main-library issuance, record a strict build at the clean head.
Use a trusted checkout with the pinned Git sources at their locked
commits. Start with empty Lake build and config directories for the
root and all dependencies. If they have uncertain origin, leave them in
place for exploration and use a separate checkout. Do not seed it with
downloaded Mathlib products. Keep the output in a new directory
outside Git. Here `$work` is a private directory outside the checkout.

```sh
python3 scripts/build_provenance.py "$work/run"
```

Review the commit, tree, Lean distribution and commit, toolchain and
lock digests in `record.json`. Inspect `0.log`, `1.log` and `2.log` for the
actual strict build, test and external checks. Confirm the inputs and
producer, including any earlier records, and the absence of unexpected
restores or warnings. Check the exit of each command. A successful
incremental test can have no output. A log from another build cannot
supply a missing exit. If satisfied, bind that decision to these bytes.

```sh
sha256sum "$work/run/record.json" | cut -d' ' -f1 > "$work/run/approved.sha256"
```

The digest cannot authenticate the producer or establish mathematical
review. Keep the whole directory with the issuance log. To reuse a
verified build for a later clean commit on the same pins, run
`python3 scripts/build_provenance.py "$work/next" --reuse "$work/run"`
before other builds change the outputs. Review and approve the new
record separately. Retain the sibling directories. If a product lacks
a verified origin, rebuild in isolation. A failed run authorizes no reuse.

Issue against the approved build. The recorder and issuer use private
cache directories with automatic restoration disabled. The issuer
checks producer logs and product digests before and after the shared
checks and all clients. Keep the checkout and outputs idle throughout.

```sh
python3 scripts/acceptance.py --provenance "$work/run" "$review" > "$report" 2> "$log"
```

Use fresh output paths outside the checkout. Return the report and link the
log if needed. The [script](../scripts/acceptance.py) checks the revision,
builds and tests the main package with warnings fatal, runs the library
audit and probes the listed declarations from the advertised import. It
checks for a recorded verdict and distinct names. When two agents share
an account, identify the actual author and reviewer by their distinct
agent or session labels. The script cannot authenticate identities or
decide mathematical fidelity. Never compose a review on
someone else's behalf. Only a zero exit with a complete certificate counts.

The issuer and root CI share the [independent client list](../scripts/check_independent.py).
Routine CI runs both Kähler applications. It omits the historical
helper inventory and transfer tables. The migration path checks the
helpers and compares both tables, running the applications during
table generation. An older selector with no mode signal keeps this
full path.
Both verify the installed Lean commit against [the pin](upstreams.json)
before building and again in the Lake environment. Every Lean file under
`test/independent/` must be accounted for. The library audit uses `--run`
separately so the issuer can record its summary. The two Gaussian public
clients test the advertised interfaces. The two Gaussian axiom clients
must retain the independent target sets in `GAUSSIAN_TARGETS` (57 for
`GaussianAxioms.lean` and 28 for `InitialGaussianAxioms.lean`). Each
requested name must occur once and the output must follow the client
order, including any new checks. The first client checks
`LeanGeometry.GMT.MeanCurvatureFlow.continuousAt_chart_normalProjection`
from its own module. To repeat the client checks after a strict build, run

```sh
lake env python3 scripts/check_independent.py
lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean
```

Retain the issuance log with each report. It records the compiler and
additional checks outside the existing Markdown certificate format.
Root CI also tests Starter in both configurations, verifies the knowledge
map and checks the manifest for changes. Other packages have their own
runners. A certificate by itself cannot establish those CI results.

If the review, revision or checks are unavailable, interrupted or fail,
report **NOT READY**, the exact claim, missing evidence and next step.
Do not commit just to issue a certificate without authorization. For a
separate package or a client outside the main library, use the same review
standard and issue the report with its own revision, strict build, tests,
client and axiom audit. The root script covers only the main library.
A certificate grants no merge authority and leaves required CI in force.

### Several reviews at one revision

Group declarations with the same scope, review and public import in one
record. For separate ready records at one clean main-library commit,
the lead can run the shared checks once. Use a new output directory
outside the checkout, with an existing parent. For example, with two
review files and a private working directory outside the repository,

```sh
python3 scripts/acceptance.py --provenance "$work/run" --batch "$work/reports" "$review1" "$review2" 2> "$work/checks.log"
```

Each input keeps its independent judgment and runs its own Lean client.
The command checks the head and clean tree before shared verification,
between clients and before publication. Keep the checkout idle throughout.
On success, `1.md` and `2.md` follow input order and work individually
with `--report`, the proof reader and the PR collector. Keep one comment
per certificate. A failed run publishes no batch. Correct the problem
and rerun, or issue ready records separately. No cached approval carries
over to another run, commit or package.

### Submitting migration evidence

1. **The independent reviewer** compares each delivered result with its
   source at this revision. One report can cover several declarations
   under one import. Preserve the limits of partial or corrected results.
   Use a pending report for unfinished work. It cannot clear the check.
2. **The author or lead agent** gathers the independent reviews and runs
   the issuer above on the clean PR head. Post each complete main-library
   certificate as the sole text of a comment on this PR. Use the PR's
   head SHA, even when working on a fork. Keep evidence outside the Git
   tree so attaching it leaves the reviewed commit unchanged. Record
   closure in the PR or delivery report for that revision. An agent needs
   the user's authorization to publish comments or edit a PR.
3. **The lead** lists each delivered main declaration and links each
   certificate comment once in the [PR description](../.github/PULL_REQUEST_TEMPLATE.md).
   Copy the plain `Claim:` lines from the local check. Choose the names
   from the task and diff before comparing reports. Include public
   definitions delivered in their own right. Keep ordinary helpers in
   the review of their caller. Use the exact name for a local result in
   any namespace. For upstream reuse, identify the public import and name
   together. Each advertised reuse path needs its own matching evidence.

   ```text
   Claim: CovariantDerivative.trivial_contMDiff
   Claim: LeanGeometry.Imports.Bundles::CovariantDerivative.trivial_apply
   Certificate: https://github.com/OWNER/REPOSITORY/pull/NUMBER#issuecomment-ID
   ```

4. **CI** runs the [ordinary checks](#before-merging-into-main) and all
   [new replacement obligations](package-retirement.md). For the KAWA
   transition the root runner executes the independent lecture clients,
   checks the helper declarations, reruns the original 202 tests as
   individual text clients and compares the [axiom](kawa-audits/axioms.tsv)
   and [dependency](kawa-audits/edges.tsv) tables byte for byte. Keep
   [kernel replay](../scripts/kawa/README.md) and each timeout review as
   migration evidence. Later ordinary changes retain current registered
   applications and safety checks. The old tables describe the migration.

   On a separate read-only runner the [collector](../scripts/pr_certificate.py)
   checks the live PR revision, comment origin, report structure and package
   coverage. It rejects any untested project required by either diff. A downstream
   CI test does not by itself add a claim to the contributed package report.
   A required main report needs named targets. Each must appear in a
   current main certificate. The issuer and collector require one library
   audit and a defining module, printed type and axiom list for each declaration in
   order. Only standard axioms are allowed. Private counts cannot
   exceed totals. Every main report for the same revision in a batch or
   PR must give the same total, private and module counts and the same
   library axiom set. The nonprivate count must cover all certified local
   definitions. Count each defining module and name pair once across
   imports and exclude pure upstream re-exports.
   Each locally defined target's axioms must occur in the
   library audit. An upstream declaration
   re-exported without a local use may have other standard axioms.
   Repeated reports in a batch or PR must agree on the defining module,
   printed signature and axiom set for each revision, import and name.
   Replay apparent formatting discrepancies in the same trusted Lean
   environment and reissue consistent evidence. The collector checks the
   submitted text. It does not replay the client or compare its type
   with the source theorem.
   Its summary links each report to covered local names or upstream
   import/name pairs, or to the package and reported log digest. The run
   artifact preserves the checked text and its digest. Editing the PR
   description or retargeting the PR restarts CI. Add all links in one
   edit. Editing a comment alone does not
   trigger CI, so rerun the check after changing evidence. A push requires
   review and reports for the new head.
5. **The maintainer** [checks the actual scope](#receiving-a-contribution)
   against the diff and evidence at the current head. Compare the review
   trail with the archived evidence if a comment changed. Require fresh
   evidence when the comparison changes. Withhold the merge on any
   unresolved discrepancy.

For supplied certificates [local replay](../CONTRIBUTING.md#packages-and-migrations)
compares complete printed types and axiom lists against a trusted build.
Rebuild stale imports first. A matching type alone cannot detect every
change to a definition.

### Separate packages

For each affected subproject use a separate comment containing just one
`json` code block. Reuse the independent review's `revision`, `claim`,
`source`, `author`, `reviewer`, `comparison` and `verdict` fields. Give the
repository-relative `package` directory. Have the agent capture the actual
commands and integer exit codes for `build`, `tests`, `client` and `axioms`.
Each field is an object like `{"command":"lake build --wfail","exit":0}`.
For `axioms` include `"used"` with the exact list of reported axiom names.
Only successful checks and standard axioms qualify. Use an independent
probe if there is no package test driver. For Starter changes, build and
check the client in its [downstream project](../examples/starter/lakefile.toml).
Also run the [Mathlib-only example](../examples/starter/README.md) from the
repository root with `-f examples/starter/mathlib.toml`, including for
configuration-only changes. The root check alone cannot cover both entries.

Keep one combined log of the four checks per report, including the package
and revision. Record `log_sha256` as the lowercase digest of its original
bytes (`sha256sum "$log"`). Supply the file to `--log` locally and link the
same evidence in the PR. Earlier free-text package summaries need these
details before submission. The collector validates the record without
running commands or fetching files. The reviewer checks the linked log,
digest, revision, commands and actual results. A matching digest alone
does not prove that any command ran.

The checker distinguishes the historical paper and adapter scopes
from `examples/starter` and the five maintained external packages.
After retirement, new library changes are covered by the main review.
Check both paths of a move and changes to package configuration and pins.
For a new package, confirm the scope mapping
before relying on the check.

For a [Lake project retirement](package-retirement.md), keep this report
format and add the retirement digest. The named package identifies the
historical obligation. Its commands must exercise the live successor.
The deployment policy checks both scopes and preserves the root build
and the remaining active runners. The read-only collector also checks
the full matrix. Each selected project has its own runner.
External Lean sources, package inputs and source maps require a report
for the corresponding external package.

### Repository setup

Require a PR and GitHub Actions status `check` for everyone, including
maintainers. Keep deletion and force pushes to `main` blocked and allow
no bypass. Set required GitHub approvals to zero and leave last-push
approval off. The maintainer can merge their own PR after the checks and
scope review. A mathematical contribution still needs an independent
verdict on that revision. Permission to run CI for an unfamiliar fork is
a separate GitHub permission.

The [workflow](../.github/workflows/lean.yml) uses the base branch's
checker. A missing checker fails the job. A PR changing the checker
is evaluated by the previous policy. Test the proposed
implementation directly with `python3 -B -m unittest discover -s scripts -p 'test_*.py'`
and review workflow changes separately. Before relying on the new policy
for a large PR, verify that it is present on the merged destination branch.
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
