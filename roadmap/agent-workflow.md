# Building geometric knowledge with agents

[Research roadmap](README.md) · [Starter prompts](../examples/starter/README.md#working-with-an-agent) · [Project instructions](../AGENTS.md)

## Choosing the next proof step

The user's own words may be enough. For a larger goal, plan only as far
as the [first useful test](research-planning.md#how-much-to-plan). Respect
the requested order, methods and coverage. Continue within that scope
until the agreed endpoint, a limit, a decision for the researcher or an
evidenced impasse. A shortcut to the last theorem can leave other
assigned results open.

One lemma needs no tracking file. For multiple results, link each source
part in the existing index to its assumptions, quantifiers, public import,
expected type, owner, independent reviewer, gap and next use. A reduction
to an open input leaves the goal open. On expansion, reopen affected
claims, flag stale reviews and retest callers. A review of local sheets
cannot cover four main theorems.

Start [independent review](../docs/acceptance.md#independent-source-review)
when delivery intent becomes clear. Review permission alone does not
authorize a proof team or publication.

For example, the [unit component limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean)
leave the common subsequence and global assembly in Ilmanen Theorem 1
open. Try the existing result at its intended use to see what remains.
For repeated steps, try composing pinned results before
[extracting a new interface](../docs/architecture.md#when-a-public-name-helps).
Keep source coverage and credit for a reused proof.

For missing inputs use the [shared index](../docs/premise-search.md#pick-the-next-call).
Coordinate one [upstream search](#when-a-newer-dependency-might-help)
for an expensive unresolved gap.

### When a newer dependency might help

At the start, after a long break or before an expensive proof, a fresh
search can reveal a solution even on current pins. Newer upstream work
such as the [first variation decomposition](gmt-and-mcf.md#first-variation)
can guide research. Cite the revision and expected use if it changes the
plan. Count it as available only after verifying it on the project pins.
For a costly gap beyond the local index, let one worker search public
sources using mathematical terms. Share the repository, revision, source
location, assumptions and toolchain once. Check licensing before reuse.
Keep unverified leads separate from usable premises and leave pins alone.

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
paths in the [PaperLib tree](../docs/paperlib-integration.md#dependencies-and-reproduction)
and run the full projects at their respective pins before switching.

Lean [4.38.0-rc2](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/Lean/Util/CollectAxioms.lean#L228-L270)
can reject `assert_no_sorry` when ordinary module imports omit proof bodies.
First retest the pinned Mathlib command. If it still fails, preserve narrow
client imports and check the same names independently with their full proofs
loaded. Exercise a failing control and keep the [library audit](../test/independent/LibraryAxioms.lean).
Ignoring unresolved declarations or accepting a printed axiom list can lose a
proof dependency. Keep the checks in the original clients on 4.36.

## P2.4 Coordinate around mathematical statements

Before authorized parallel work, try the hardest connection with the
caller's actual inputs. Group tightly dependent lemmas and shared witnesses.
Respect the user's capacity limits. Size the team to ready, disjoint work
and set [Lean concurrency](../docs/agent-feedback.md#parallel-work) separately.

- **Assign** one [bounded result](../.agents/skills/lean-orchestrator/references/packets.md#cutting-a-packet)
  per worker. Lead with the checkout and root instructions. Give the ID,
  difficulty, source and expected type, ready and pending inputs, owned paths,
  caller, checks and stop condition. Link an existing item or checked use
  once. Supply only missing fields. Start independent tasks fresh. For
  related work reuse the worker and send the change alone. Keep the ID
  for repairs and transfers, with separate attempts. New goals get new IDs.
- **Review** in a fresh context. Follow [the three stages](../docs/acceptance.md#independent-source-review).
  First send only the request, primary source, errata and agreed decisions.
  Release the candidate after the recorded expectation. Withhold prior
  judgments and author reports until the reviewer records an initial judgment.
- **Coordinate** by exception. Send a changed interface or checked call once
  to those blocked. Use the worker's final reply directly. Work on another
  dependency or wait for delivery. Inspect status and diffs at handoff,
  suspected conflict or integration.
- **Integrate** through one owner of the roadmap, shared interfaces, exports,
  registration, builds and index refresh. Inspect each diff. For a checked
  dependency, reuse its statement, [actual caller](../docs/premise-search.md#recover-a-known-interface)
  and scoped judgment. Resolve a type question before issuing the dependent
  edit or dispatch. Expand the proof for changed premises, shared
  witnesses, open objections or a required source comparison. Group related
  [strict builds and caller checks](../docs/agent-feedback.md#checking-a-batch)
  on the target pins. Share the ID once. For failure send the first useful
  diagnostic and log location. Link the integrated commit and review scope.

## P2.6 Leave a short, usable handoff

Keep two short peer sections in a topic's `Roadmap.md`. The lead owns both.

- `## Research goal` records the agreed endpoint, binding mathematical
  constraints, acceptance criteria and user limits. Change it only when
  the scope or our understanding of the requirements changes.
- `## Current task` records the active ID, last checked result and revision,
  exact open obligation, next caller or check and what would count as success.
  Include any pending [delivery](../CONTRIBUTING.md), pause condition and
  unfinished work that affects the next decision. Point to saved drafts,
  running jobs or outstanding assignments by path or ID where relevant.

Replace the checkpoint when the next action or its premises change. Save
costly intermediate work as it becomes usable, before a long job, a switch
or a handoff. Keep exact proof terms and diagnostics in their working files.
Aim for about 150 words combined. Above 1,600 UTF-8 bytes the helper warns
and still shows both sections in full. Move history, detailed evidence and
restart instructions to sibling sections. Preserve every binding condition.

For a costly dependency, reuse its source index or a heading named by
its ID under `## Verified interfaces`. Give the qualified name, source
module and revision, decisive hypotheses, order of choices and shared
witnesses. Link one actual application and say what it supplies and
what still has to be proved. Link the batch and scoped review once.
Separate conjectures and failed attempts. When the next step needs this
dependency, put its ID in the checkpoint. Update the entry only when
the interface or decision changes. Remove superseded
instructions and finished assignments instead of appending a running log.
Keep a failed route only while its reason and retry condition could change
that decision. Retiring a stale note leaves open goals and drafts intact.

### Returning to a topic

Read the [root instructions](../AGENTS.md) first. The `--role` shortcuts
there include the current project skill. The lead gets P2.4 and the initial
handoff, a worker gets one assignment and any linked local checks, and
a reviewer gets the independent review rules without any topic content.
Omit the item if the dispatch already supplies it, or the topic entirely
for work without a roadmap. Use a direct command below when only that
part is needed. Recover workers from their assigned item and latest dispatch,
and reviewers only from their permitted [stage](../docs/acceptance.md#independent-source-review).
Do not open a topic during blind review.

**Lead or solo after every compression.** First read both sections in full,
even when the summary looks complete. A small independent read-only check
can share the call, as in this example from the checkout.

```sh
python3 scripts/focus.py --current TOPIC &&
  git --no-optional-locks status --short --branch
```

If either section is missing, incomplete or cut off, recover it before
continuing. Reconcile with the latest user instructions. Check the relevant
revision, files, job or assignment against the checkpoint before editing,
resubmitting or reporting success. If the work has moved on, establish the
last verified result from the artifacts and correct the checkpoint.

Keep a predictable budget for orientation. Spend additional context on
the first unresolved decision. Skip steps already settled by current evidence.

1. If a known dependency matters, fetch its heading with
   `python3 scripts/focus.py TOPIC ID`. Check the relevant revision and
   [batch targets](../docs/agent-feedback.md#checking-a-batch) once.
   Reuse the checked call when the premises, witnesses and pins still fit.
2. If a binder, field or use remains uncertain, inspect the
   [full type and caller](../docs/premise-search.md#recover-a-known-interface).
   Read that result **before** editing or dispatching work that depends on it.
3. For changed code, start with `git diff REV -- PATH` and check untracked
   work separately. Read the proof or primary source as far as needed for
   gaps, objections, changed assumptions and source comparison. No saved
   entry replaces independent review. Keep long logs and unrelated hits
   out of the recovery response.

From the repository root, replace `FILE` with the topic's Markdown path.
A directory selects its `Roadmap.md`. The helper only reads local files.

| Need | Command |
| --- | --- |
| Initial handoff | `python3 scripts/focus.py --resume FILE` |
| Research goal and current task | `python3 scripts/focus.py --current FILE` |
| Checked dependency by exact heading | `python3 scripts/focus.py FILE T12` |
| One assignment or saved proposal | `python3 scripts/focus.py --item T12 FILE` |
| Heading locations | `python3 scripts/focus.py FILE.md` |
| Specific sections | `python3 scripts/focus.py FILE "Title" "Other title"` |
| Introductory paragraphs only | `python3 scripts/focus.py --shallow FILE "Title"` |

The optional links labelled `restart sequence`, `local checks` and
`entry points` in `Current task` select headings in the topic directory.
Keep shared local checks separate from lead-only setup. Give an assignment
its own row with the ID in the first column or a bullet starting with
the ID. Keep the live gap here and link completed evidence elsewhere.
An ID absent from the live section may resolve to a saved proposal under
`entry points`. Verify it before use. The helper cannot confer authorization.

Identify the intended base and head before measuring scope. Compare
them with the actual checkout, source, handoff, pins and ongoing work.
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
git diff --stat
git diff --cached --stat
```

Inspect the relevant changes with `git diff -- path` and
`git diff --cached -- path`. Also follow the draft pointers. For example,
`git ls-files --others --ignored --exclude-standard -- drafts/least-squares/` finds ignored
files there. `git show :path/to/File.lean` reads the staged version.
Verify completed parts separately from unfinished goals. Interrupted
checks are pending. See the [recovery exercise](research-planning.md#p267-interrupted-work).

For an authorized transfer, take the base, head, unpushed commits,
toolchain, locks and cache origin from Git and build records. Include
commands, the last verified object, running, failed or interrupted checks
and how to resume. Identify local-only work. For a standalone draft,
include the cold-start command too. For example, build its import with
`lake build --wfail +LeanGeometry.GMT.Rectifiable.TangentPlane` before
replaying `lake env lean`. When importing a draft compiled in the project
root, append `.` after Lake's search paths so the source directory cannot
shadow built modules.

1. Save committed work at an authorized durable destination or in a
   `git bundle`. Separately save `git diff --cached --binary` and
   `git diff --binary` for the index and working tree. Copy selected
   untracked drafts separately. Exclude credentials, private paths,
   unrelated edits and caches. Keep a separate inventory and digests.
2. Check every item before recovery. A truncated pack can pass
   `git bundle verify`. Report missing or damaged items and preserve
   the originals. Restore in a fresh directory. Run `git fsck --full --strict`
   and match the base and commits. For replayed patches compare each
   tree and map old to new commits. Recheck the new head and any affected
   review. Reissue required migration certificates even for identical trees.
3. Apply nonempty staged changes with `git apply --index`, then unstaged
   changes with `git apply`. Restore drafts. Compare each layer, replay
   the last mathematical check and try the first unfinished use.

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

Compare time to the **same accepted mathematical outcome**, including
restart, rework, review and integration. Use available milestone and
command records. Separate elapsed time, worker time, blocked waits and
CPU use. Account for overlapping checks once. Keep missing usage unknown.

For a series of comparable problems, count independently accepted goals
per wall hour at fixed resources. Include failed attempts, setup and
maintenance. Track which earlier proofs or counterexamples a later client
actually uses. To estimate time saved, look for a comparable task without
that resource. A fast check or a high declaration count cannot establish
a research speedup.

### P6.4 unit tangent transfer trial

Both researchers resumed from committed estimates on one host. Both
passed blind pilot review. Time to submission was 624 seconds each.
Time through review was 957 and 1,097 seconds. Both had the same hints,
library and topic index. Only B used the shared checker. Neither used
Beam. This pair gives no evidence of a 100× end-to-end gain and cannot
price the shared mathematical knowledge.

Keep the [original controls](https://github.com/FilSid/LeanGeometry/blob/2173b9e75bf482a6f8d441514309a97cc5674baa/roadmap/agent-workflow.md#p64-unit-tangent-transfer-trial)
and [actual runs](https://github.com/FilSid/LeanGeometry/tree/5f13d4957be2f9ca9d61eeef247a6edd44f224b4/pilot)
at their frozen revisions. The [transfer theorem](gmt-and-mcf.md#resuming-the-tangent-plane-problem)
is now available to both arms. Use a new unresolved problem for a future
comparison. Fix the target and independent acceptance criteria first.
Separate a replay of a known checkpoint from a blind continuation.
Use fresh contexts on separate machines, the same model and reasoning
effort, identical pins, cache conditions and resource limits, randomized
order and a fixed budget. Include timeouts and deviations.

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
