# Building geometric knowledge with agents

[Research roadmap](README.md) · [Starter prompts](../examples/starter/README.md#working-with-an-agent) · [Project instructions](../AGENTS.md)

## Choosing the next proof step

The user's own words may be enough. For a larger goal, plan only as far
as the [first useful test](research-planning.md#how-much-to-plan). Respect
the requested order, methods and coverage. Continue within that scope
until the agreed endpoint, a limit, a decision for the researcher or an
evidenced impasse. A shortcut to the last theorem can leave other
assigned results open.

For example, the [unit component limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean)
leave the common subsequence and global assembly in Ilmanen Theorem 1
open. Try the existing result at its intended use to see what remains.
For repeated steps, try composing pinned results before
[extracting a new interface](../docs/architecture.md#when-a-public-name-helps).
Keep source coverage and credit for a reused proof.

### When a newer dependency might help

At the start, after a long break or before an expensive proof, a fresh
search can reveal a solution even on current pins. Newer upstream work
such as the [first variation decomposition](gmt-and-mcf.md#first-variation)
can guide research. Cite the revision and expected use if it changes the
plan. Count it as available only after verifying it on the project pins.

**Upgrade memo.** Revisit upgrades after the repository refactor, in a
separate authorized task with a clear mathematical or maintenance benefit.
Try candidate versions in isolation and carry verified fixes to the selected
Lean and library pins. Retire local workarounds
when the upstream replacement passes the original regression and public
client checks. Preserve geometry interfaces, isolate [build products](../docs/toolchain-migration-v4.36.0.md),
check [joint imports](../test/independent/PaperLibImports.lean), clients,
[CI](../.github/workflows/lean.yml) and [affected results](../docs/acceptance.md#reusing-a-review).
Keep the working revision available for rollback.

Follow [Tau Ceti’s RC migration](https://github.com/TauCetiProject/TauCeti/commit/9bc04eba2fc4248303d6f111f401d70a2af8c23c)
by carrying source fixes forward from a candidate checkout. Use separate build
and artifact directories per toolchain. Compare `lean --githash` with the
chosen revision, then try [the starter](../examples/starter/README.md)
against a matching Mathlib lock. This can expose import and deprecation
changes before all geometry upstreams are ready. Recheck actual package
paths in the [PaperLib tree](../docs/paperlib-integration.md#依赖与复现)
and run the full projects at their respective pins before switching.

Lean [4.38.0-rc2](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/Lean/Util/CollectAxioms.lean#L228-L270)
can reject `assert_no_sorry` when ordinary module imports omit proof bodies.
First retest the pinned Mathlib command. If it still fails, preserve narrow
client imports and check the same names independently with their full proofs
loaded. Exercise a failing control and keep the [library audit](../test/independent/LibraryAxioms.lean).
Ignoring unresolved declarations or accepting a printed axiom list can lose a
proof dependency. Keep the checks in the original clients on 4.36.

## P2.4 Coordinate around mathematical statements

When the user opts in, honor their preferred team size within available
resources. If they leave it open, choose based on independent tasks and
budget. Use [LeanAFskills](../.agents/skills/lean-orchestrator/references/packets.md#cutting-a-packet)
for assignments. Check overlap with work in progress by mathematical
content. Keep shared choices such as a common subsequence together.

Assign one owner per shared result or rebuild. Share checked imports,
examples, assumptions and blockers promptly with those who need them.
The lead coordinates interface changes and checks the combined claim
with its callers. [Lean concurrency](../docs/agent-feedback.md#parallel-work)
depends on compiler resources independently of team size.

## P2.6 Leave a short, usable handoff

For work that needs a handoff, update the topic in place. A paragraph
with the goal, checked scope, links and next open question often suffices.
Keep a failed route only while its reason and retry condition could change
that decision. Retiring a stale note leaves open goals and drafts intact.

### Returning to a topic

Compare the handoff with the source, checkout, pins and ongoing work.
Replay the closest relevant use or blocker if needed. A past search miss
may reflect the representation or a missing build artifact. See the
[fixed-time slice](research-planning.md#fixed-time-slice). Resume at the
first actual gap or point to still-valid evidence for a completed goal.

### P2.6.7 Recover interrupted work

Keep a local pointer to ignored or external drafts in a stable topic
folder. Check whether the previous job is active before taking over.
Inspect local work without overwriting it.

```sh
git status --short --untracked-files=all
git diff
git diff --cached
```

Also follow the draft pointers. For example,
`git ls-files --others --ignored --exclude-standard -- drafts/least-squares/` finds ignored
files there. `git show :path/to/File.lean` reads the staged version.
Verify completed parts separately from unfinished goals. Interrupted
checks are pending. See the [recovery exercise](research-planning.md#p267-interrupted-work).

For a requested transfer, include the base, pins, relevant edits, selected
new drafts, the last check and the remaining goal. For a standalone draft,
include the cold-start command too. For example, build its import with
`lake build --wfail +LeanGeometry.GMT.Rectifiable.TangentPlane` before
replaying `lake env lean`. When importing a draft compiled in the project
root, append `.` after Lake's search paths so the source directory cannot
shadow built modules.

`git diff HEAD` misses untracked files. Exclude private data, unrelated
files and caches. Use an authorized durable destination and test the
restored work. A local commit alone cannot survive loss of the machine.
For an offline transfer, `git bundle` can carry committed work.
A truncated pack can pass `git bundle verify`.
Check a separately retained digest, clone into a fresh directory, run
`git fsck --full --strict`, match the expected commit and base, and replay
the last mathematical check. Uncommitted edits require separate transfer.
See the [reviewed source and evidence pair](README.md#p6-integration-and-recovery).

### P2.6.8 Share and revise methods

Within scope, update or retire project advice on verified evidence.
Keep local tricks near the proof. For a hard-to-find connection, link
the checked use, hypotheses and limits in the [knowledge map](../docs/knowledge-map.md).
See [moving projections](research-planning.md#p268-sharing-mathematical-methods).
Keep project-specific engineering notes with the tooling. Propose changes
to [shared skills](../.agents/AGENTS.md) separately for review.

### Closing a roadmap

Link the scope and results before final verification. Record
[acceptance](../docs/acceptance.md) and closure in the PR or delivery
report for that exact revision. Close only when all agreed goals have
passed. Link new goals separately. Reopen affected claims if evidence
changes.

## Measuring the 100× goal

Use available milestone records to compare the same mathematical result
under the same acceptance standard. Distinguish elapsed time, agent work,
verification waits and rework. Compare like hardware, pins, compiler
limits and cache states. Leave unavailable usage unknown.

### P6.4 unit tangent transfer trial

**One same-host feasibility pair completed.** Both restored proofs passed
blind pilot review. The independent-machine trial remains open. For the
original protocol see [2173b9e](https://github.com/FilSid/LeanGeometry/blob/2173b9e75bf482a6f8d441514309a97cc5674baa/roadmap/agent-workflow.md#p64-unit-tangent-transfer-trial).
Read the [pilot results](README.md#p6-integration-and-recovery) only outside a blinded run.

Use the [transfer lemma](gmt-and-mcf.md#resuming-the-tangent-plane-problem),
a project question motivated by [GMT-stack](../papers/GMT-stack/README.md#local-gmt).
The exact type is recorded as `protocol/Target.lean` in the P6.2 recovery
archive under the source commit. Its SHA-256 is
`4337d1c53bafd17075085d616ff13280723e3ff8c8a2013268f67be1783fcb90`.
The common mathematical baseline is `f919e7f61f1fae4f7d07147ffc618a57dd9202ae`.
Keep its source, docs (including the existing hint), dependency pins and
Lean 4.36.0 fixed. Before timing, record the approved question, test
criteria, protocol revision and both environment identities outside the
working copies. If a matching result is already available, flag reuse
and reassess novelty before interpreting this as proof discovery.

**Statement.** Use the [existing predicate](../LeanGeometry/GMT/Rectifiable/TangentPlane.lean)
in any finite-dimensional real inner product space with its Borel structure.
For any natural `m`, Borel sets `N ⊆ M`, point `x` and given `m`-plane `P`,
assume `μHE[m]` restricted to `M` is finite on some neighbourhood of `x`
and `HasUnitTangentAt N x P`. The last hypothesis is convergence to zero
in `ℝ≥0∞` of the area of `(M ∖ N) ∩ Metric.ball x r` divided by
`(ENNReal.ofReal r) ^ m` as real `r` tends to zero from above.
Require `HasUnitTangentAt M x P`. Include `m = 0`. No membership at
the centre, global local finiteness, rectifiability or subsequence
assumption. Do not turn infinite area into zero by premature conversion.
Borel measurability matches the intended carrier application. The source
definition allows Hausdorff-measurable sets and assumes local finiteness
throughout. Here only finiteness near the centre is required.

**One paired pilot.** Randomize order and record the draw. Use separate fresh
contexts of the same model, reasoning effort and network policy, one
researcher per arm at a time. Both get the same question, local sources,
references, restrictions and acceptance criteria. A uses ordinary Lean,
Lake and text search. B may also use the research skills, Beam and shared
checker. Both may read the same index and documents. Record actual tool use. Keep all
services private to their arm and terminate them on interruption. No
cross-arm files, answers, caches or messages. Use identical independent
4-vCPU, 16-GiB Linux instances, three Lean threads and empty project caches,
with the same toolchain and pinned upstream inputs preinstalled. Allow 120
minutes per arm from task receipt through
independent pilot review and rework, including restart. Record initial
provisioning and later repository release checks outside this window.
Record outages, retries and deviations. If conditions differ, report a feasibility run only.

**One interruption per arm.** Stop after the first strictly checked
nontrivial estimate controlling the omitted term for compactly supported
tests, before the final limiting argument. An alternative route may stop
at its first checked substantive intermediate result used in the proof,
with the main result still open. Record the exact gap. An import, restatement
or already solved example does not count. If no such checkpoint occurs,
record no recovery observation. Count a paired recovery only when
both arms use a substantive pre-interruption result in the final proof
and add a new step after restart. Transfer only the base, pins, selected
tracked and untracked work, last check and open goal via a verified Git
snapshot or bundle. Test a stale base and a truncated copy separately.
Start a new context on another machine from durable inputs, without old
tool sessions. Recheck the prefix and require a new checked step in the
final argument. Include abandoned attempts and report both timeouts and completions.

**Blind acceptance.** Independent reviewers first reconstruct the goal, then
receive anonymized results and the same rubric. Require strict Lean
clients for the general type, transfer to a linear plane enlarged by a
nonempty set at positive distance, and a dimension-zero application.
Require written mathematical checks of why adding a distant closed disk
to a line can destroy global local finiteness of one-dimensional area,
and of the failure of dropping inclusion (line to ray at its endpoint)
and of replacing little-o by
big-O (two crossing lines). A failed tactic alone proves neither.
Require independent mathematical review, strict build, direct import,
`assert_no_sorry`, transitive axiom and source checks at the recorded
revision, and [formal acceptance](../docs/acceptance.md) for delivery.
Do not give the second arm feedback from the first.

Time first localization, setup, first successful check, proof, blocked
verification, recovery, repeated work and acceptance. Report wall time
without double-counting overlaps, CPU seconds, available model usage and
failed attempts separately. Divide A's time to equal acceptance by B's
only for comparable completions. Report censored runs as such. If only
B succeeds, the A cutoff divided by B’s time gives a lower bound under
the same fixed conditions. Neither a tool microbenchmark nor one pair
establishes a general 100× gain.

### First parallel proof trial

At [508ac15](https://github.com/FilSid/LeanGeometry/commit/508ac1576473d212e32b95106320dfc66216407e)
we tested three independent pairs of lemmas over
[varifold weight and local finiteness](../LeanGeometry/GMT/Varifold/Basic.lean).
Show how weight behaves under restriction to a smaller open set,
addition, and mapping a finite measure to positions and planes. For
each operation prove the corresponding `IsOn` property. The one shared
client adds the mapped measure to a local varifold, then restricts the
sum. Its position and plane maps are almost everywhere measurable,
and positions lie in the original open set almost everywhere.

One fresh agent solved all three pairs first. Then three fresh agents
each solved one pair without reading other solutions. The arms used the
same signatures, prebuilt imports, two compilation slots and final
client. Independent review reran both files with warnings fatal and
checked the seven statements and standard axioms. Neither trial entered
the main library.

| One warm run per arm | One prover | Three provers |
| --- | ---: | ---: |
| First worker start to passing joint client | 61.68 s | 56.37 s |
| Sum of worker windows before joint check | 60.16 s | 110.85 s |
| Joint check including assembly | 1.49 s | 1.54 s |
| Lean invocations including retries and client | 6 | 7 |
| Failed invocations | 2 | 3 |
| Total gate wait | 0.006 s | 0.007 s |
| Total compiler CPU time | 10.30 s | 11.34 s |

Workers started 16.40 s apart from first to last. With only 0.007 s of
gate wait, there was little time to recover by adding compile slots.
All three workers repaired the same unused `BorelSpace E` warning.

We replayed those proofs separately from the timing experiment. Using
`measurable_fst` with the original section variables reproduced three
warnings. One common proof via `continuous_fst.measurable` preserved the
fixed signatures. With the interface open to revision, the three weight
formulas and addition of local varifolds needed only `MeasurableSpace E`
for the ambient measurable structure. The other three results used
`OpensMeasurableSpace E`. The original Borel client still passed. This
shows why [sharing a checked use](#p24-coordinate-around-mathematical-statements)
can also prompt a review of the assumptions. We did not time that change.

These times exclude common setup, dispatch before first start, separate
review and formal delivery. Worker windows include waiting and are not
billed usage. The single observation, fixed order and warm caches leave
the effect of varying agent count uncertain. Repeat in alternating order
on larger independent tasks before choosing a higher concurrency limit.

### First local observations

At [5d58514](https://github.com/FilSid/LeanGeometry/commit/5d58514a86dbfcc08eda4eb906f0dc36d5e5fd1f)
with Lean 4.36.0 and warm dependencies, we ran
`lake env lean -DautoImplicit=false -DwarningAsError=true <file>`
three times per unchanged file in the same workspace.

| File | Median | Range |
| --- | --- | --- |
| [Starter example](../examples/starter/GeometryStarter.lean) | 4.05 s | 3.90–6.36 s |
| [Tangent-plane client](../test/LeanGeometryTests/TangentConeCompat.lean) | 4.53 s | 4.28–5.52 s |

These runs measure local feedback only. The [follow-up](../docs/agent-feedback.md)
includes edits to actual proofs and controls for diagnostic failures. A first
handoff trial found the half-plane obstruction and the next lemma from
the roadmap without the original conversation. It also exposed the need to
separate almost-everywhere existence from measurable choice.

## Sources for the workflow

- **LeanAutoformalizationSkills by Scott Armstrong.** [Proof tasks and handoffs](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-orchestrator/references/packets.md#L7-L59)
  give each worker a bounded problem. [Interface amendments](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-orchestrator/references/packets.md#L61-L71)
  go back to the producer with the missing conclusion. The [build pipeline](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-orchestrator/references/build-and-landing-pipeline.md#L289-L365)
  needs separate setup. Our [CI](../.github/workflows/lean.yml) checks the
  skill collection. It does not deploy a scheduler or a shared compiler.
- **DeepMind Formal Papers and PaperLib.** [Search and separation of reusable results](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/AGENTS.md#L13-L30)
  support handing off a standalone mathematical statement. A [worked source index](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2407.14091/README.md#L55-L81)
  connects one paper to both shared and paper-specific proofs. The
  [overlap check](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/pre_commit.py#L1899-L1921)
  warns about paths in a snapshot of open PRs. [Name and file matches](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/open_claims.py#L262-L278)
  suggest where to check the mathematics for overlap.
  The
  [formalization skill](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/.agents/skills/formalize/SKILL.md#L39-L64)
  checks for vacuous hypotheses and default values. The [annotation validator](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/scripts/check_annotations.py#L16-L25)
  checks references and declaration locations. Mathematical agreement still
  needs review.
- **Tau Ceti.** The [worker prompt](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/prompts/roadmap.md#L3-L26)
  connects prerequisites to a milestone. Its [target claims](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/prompts/roadmap.md#L28-L40)
  avoid duplicate work. In one session the lead can assign each gap directly.
  Its optional [target selection](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/tauceti_worker/targets.py#L470-L477)
  requires completed prerequisites and [excludes partial work](https://github.com/TauCetiProject/TauCetiWorker/blob/0a537b46fbb44056370a0534cfc8ecfa13920c15/tauceti_worker/targets.py#L253-L280)
  from completion. The [review rubric](https://github.com/TauCetiProject/TauCetiReview/blob/eeddcfde3c314377cd57a589244165f45d5cb51e/rubrics/reuse.md#L8-L39)
  asks reviewers to find actual substitutes for duplicated work. The
  [progress instructions](https://github.com/TauCetiProject/TauCetiProgress/blob/07b1a6ba97fc8d6b21094c6f9e21d654b6b5cd9c/progress/prompts/status.md#L14-L26)
  call for checking historical gaps against current code.
