# How quickly can an agent check a proof edit?

[Research workflow](../roadmap/agent-workflow.md) · [Skill sources](../.agents/UPSTREAM.md)

## Choosing a check

For new research use the [local workflow](research-setup.md#proof-feedback).
Stop the session before a build. The raw Lake examples below assume an
idle standalone checkout. For a shared result see [batch checks](#checking-a-batch).

Start with the mathematical question most likely to change the next step.
For example, the [Brakke endpoint test](../test/LeanGeometryTests/BrakkePlane.lean#L13-L23)
puts positive dimension and codimension one inside the disappearance claim.
This exposes either assumption leaking into the no-creation claim. When in
doubt, try weakening the interface in an isolated copy and see if the
intended client catches it.

If the client is already a test module, a focused build gives early feedback
and lets Lake reuse current work in a later `lake test --wfail`. Group related
`+Module` targets in one build to share dependencies while keeping imports
separate. Skip the extra invocation if the full run already gives timely feedback.

```sh
lake build --wfail +LeanGeometryTests.BrakkePlane
```

When you want both libraries during research, one invocation suffices with
the [current library test driver](../lakefile.toml):
`lake build --wfail LeanGeometry LeanGeometryTests`. If the driver becomes
a script or executable, use `lake test` to run it. The
[project runner](../scripts/ci_project.sh) shares the library and test build.
Reserve recorded issuance for [migrations](acceptance.md#issue-the-result-automatically).

For one saved proof, `lake --no-build lean "$file" -- -DautoImplicit=false -DwarningAsError=true`
checks the source against current imports. If Lake needs a rebuild, refresh the
affected dependencies first. With imports already verified,
`lake env lean -DautoImplicit=false -DwarningAsError=true "$file"` also works.

### Interactive proof alternatives

For alternatives in one proof, reuse an existing [Beam session](https://github.com/leanprover/lean-beam/blob/10c7238efd7915bba2a7cca951c32b8485b8fa2e/skills/lean-beam/SKILL.md).
Use `update` for a document version and scope `todo` to the relevant lines.
Try `run-at` or share a common step with `run-at-handle` and `run-with`.
For a batch, pin the document version from `update` and keep the parent
open. After the last reply, call `update` again in the same session and
check that the file, version and target still match. Discard stale replies
even if every tactic succeeded. After a reopen or a dependency rebuild,
refresh the importer and query the goal again before reusing any conclusions.
Release handles after all branches finish.
A successful tactic may leave goals. Write back the chosen proof, inspect
`sync` diagnostics and check the source strictly, including for unsupported probes.

Optional [Codex CLI setup](https://github.com/leanprover/lean-beam/blob/10c7238efd7915bba2a7cca951c32b8485b8fa2e/docs/SETUP.md#codex)
uses the current Elan toolchain for one session in a trusted checkout.

```sh
beam=$(elan which lean-beam-mcp) &&
  codex -c "mcp_servers.beam.command=\"$beam\"" \
        -c 'mcp_servers.beam.supports_parallel_tool_calls=true' \
        -c 'mcp_servers.beam.disabled_tools=["lean_save","lean_close_save"]'
```

This setup omits explicit checkpoints. Beam can still build imports and
run Lean IO. Parallel calls suit independent branches on a stable parent.
Serialize edits and cleanup. Separate Codex threads may have independent
sessions. Share candidate proofs with the session owner or use one CLI
`serve` instance. Refresh importers after a checkpoint. Before
external builds stop affected owners or drop their MCP workspaces and confirm
cleanup. See [batch evidence](acceptance.md#issue-the-result-automatically).

### Shared strict checker

For repeated strict checks without building imports in a trusted Linux
checkout, agents can use the
[shared checker](../.agents/skills/lean-orchestrator/scripts/pipeline/lean_check.py).
It runs Lean as the operator. Restrict the checkout and mailbox to the
same trusted team. Check for an existing service first.

```sh
checker=.agents/skills/lean-orchestrator/scripts/pipeline/lean_check.py
python3 "$checker" status --root .
# If absent, start once in a separate managed terminal in this checkout.
python3 "$checker" daemon --root . --workers 1 --max-open 2 --idle-timeout 300
```

In the editing terminal, after saving the file, run

```sh
checker=.agents/skills/lean-orchestrator/scripts/pipeline/lean_check.py
file=examples/starter/GeometryStarter.lean
python3 "$checker" check --strict --json --root . "$file"
```

Use `--strict` for shared checks. Require exit 0 and `ok`. Exit 1 includes
warnings and stale imports. Exit 2 means the check was incomplete. Without
a daemon the client falls back to Lake with `--no-build`. For an unavailable
service, use the one-shot command after building current dependencies.
Stop a daemon you started once its users finish with
`python3 "$checker" stop --root .`. Stop it before switching revisions or
changing the toolchain, package layout or dependency pins.

### Where a fresh check matters

- **Editing a proof.** Check small candidate proofs together as independent
  examples when they share imports. Keep failed candidates out of the
  library. Test the intended use. A [distinguishing example](acceptance.md#choosing-milestones)
  can help resolve doubts about a definition.
- **Before another result depends on it.** Build the changed module with
  `lake build --wfail +LeanGeometry.GMT.Rectifiable.Density`, substituting
  the relevant module. Check affected clients against fresh imports.
  For a client already open in the shared checker, use
  `python3 "$checker" restart --strict --json --root . "$file"`.
  The daemon rechecks the text, root configuration and local dependency
  metadata before replying. Retry an interrupted check on stable inputs.
  External packages, unusual layouts and concurrent builds need separate care.
- **Changing an interface or integrating work.** Use the
  [import query](architecture.md#import-checks-and-verification) to locate
  clients and [compare statements and definitions](acceptance.md#locating-a-changed-definition)
  when useful. Rebuild affected users, check narrow and legacy imports and
  revisit reviews that depend on the changed meaning. Stop dependent work
  on a failed check. Continue independent steps.
  At delivery follow [formal acceptance](acceptance.md#when-to-start-acceptance).

This limits propagation at points where an error could spread. Repeating a
local check cannot establish source fidelity or cover other clients.

For slow edits, `lake --no-build lean "$file" -- --profile` separates import
time from proof work. Inspect actual imports with `lean --deps` in the Lake
environment or [query a module](architecture.md#import-checks-and-verification).
Lake already tracks the artifacts relevant to each import. Rewriting a proof
may leave callers untouched, while a `simp` attribute can invalidate them
even with an identical statement.

### Starting with a single topic

On a fresh checkout, the [Gaussian starter](../examples/starter/README.md#try-it-in-a-checkout-or-fork)
can prepare just Mathlib and its dependencies. Reuse that configuration for
the [formula and positivity test](../test/LeanGeometryTests/MCFLegacyGaussian.lean).

```sh
lake -f examples/starter/mathlib.toml build --wfail +LeanGeometryTests.MCFLegacyGaussian
```

If the full workspace is already warm, omit `-f examples/starter/mathlib.toml`
to reuse its local outputs. Use the regular workspace for cross-package work
and acceptance. Keep the package qualifier to select the official Mathlib cache.
[Local PaperLib](paperlib-integration.md) includes no cache executable.
For a different target or pin, inspect its imports with
`lake --json --no-build query +LeanGeometryTests.MCFLegacyGaussian:transImports`,
substituting the actual module. Add the relevant Mathlib roots as needed.
Lake still builds the other required packages. The first invocation can
also build the cache executable itself.

For a larger target with many indirect imports, Lake can supply the list.
For example, to prefetch just the missing Mathlib archives for the starter
test on Linux, run this from the checkout root with Python 3.

```sh
python3 - <<'PYTHON'
import json, subprocess
lake = ["lake", "-f", "examples/starter/mathlib.toml"]
target = "+LeanGeometryTests.MCFLegacyGaussian:transImports"
imports = json.loads(subprocess.check_output([*lake, "--json", "--no-build", "query", target]))
roots = [m for m in imports if m == "Mathlib" or m.startswith("Mathlib.")]
if roots:
    subprocess.run([*lake, "exe", "mathlib/cache", "--cache-from=master", "get-", *roots], check=True)
PYTHON
```

Use `get` in place of `get-` to unpack as well. Keep the nonempty check.
Without arguments, `get` requests the full default cache. When the research
scope grows, query the new client with the same configuration used to build
it. For a client importing Tau Ceti, remove `-f` and its argument from both
commands and use the pinned root workspace. A compatible cache reuses
existing archives. Lake still has to prepare non-Mathlib dependencies.
For very large lists or shells with short command lines, use a few topic
roots as in the starter. Keep the project manifest intact throughout.

### Continuing across several topics

When the next clients are known, let Lake prepare their shared imports
once. For example, after the Gaussian test, a project using Brakke planes,
immersion curvature and Qin metrics can expand in one invocation.

```sh
lake build --wfail +LeanGeometryTests.MCFLegacyGaussian \
  +LeanGeometryTests.BrakkePlane +LeanGeometryTests.ImmersionMeanCurvature \
  +DifferentialGeometry.Geometry.Metric.Basic
```

Each client retains its own imports. Reuse the active proof session for
nearby edits. If several agents depend on the same change, one build can
prepare it for all of them. Refresh affected clients before relying on the
new dependency. For a single lemma start with its own target. Measure
preparation and repeated checks separately before warming a wider set.

Use the [Kähler topic map](kawa-imports.md#qinbridge-imports) for former
QinBridge clients. For example, to work on the polynomial coefficient
and divergence arguments without importing the entire Poisson theory,
run this at the repository root.

```sh
lake build --wfail +LeanGeometry.Analysis.Polynomial.IntegralCoefficient \
  +LeanGeometry.Geometry.Riemannian.Divergence
```

The full entry `LeanGeometry.KahlerRicciFlow.PotentialAndVolume` uses
the same pinned Qin sources as the rest of the library. To check the
lecture and integration clients after a strict root build and test,
run `lake env python3 -B scripts/check_kawa.py`. See
[kernel replay](../scripts/kawa/README.md) for the separate audit.

### Checking a batch

For a single lemma use its existing client. The integrator can check a
shared result once from the repository root. For example,

```sh
python3 scripts/check_batch.py check T12 LeanGeometry.MeanCurvatureFlow.Brakke.Examples.Plane \
  --clients LeanGeometryTests.BrakkePlane --use LeanGeometryTests.BrakkePlane:18
```

The summary distinguishes the starting HEAD, input digest, checks run,
target counts and skipped Lean files. Counts refer to modules or standalone
clients. They do not count proofs or certify mathematical acceptance.
Share the ID and optional `--use CLIENT:LINE` pointer once. Inspect the actual
application. When another caller needs several results,
`python3 scripts/check_batch.py status T12 T3+T7` rechecks their recorded
files and logs in one call without Lean. Add `--details` to that status
command for sample target names and the requested client lines.
For a large batch, ask directly about the targets of the next use.

```sh
python3 scripts/check_batch.py status T12 --covers LeanGeometry.MeanCurvatureFlow.Brakke.Examples.Plane LeanGeometryTests.BrakkePlane
```

`--covers` checks one latest batch. Each exact name must be a targeted
library module included in its audit, a named client or a standalone
client path. A stale batch, build-only check, an import present solely in
the audit or any missing target fails. Membership alone says nothing about
which declaration a client used. Inspect the
[application](premise-search.md#recover-a-known-interface) when relevant.
For full lists read the corresponding field of the attempt's `result.json`.
Use the first diagnostic and its log for failures. Avoid reopening successful
logs merely to reconstruct a handoff. Keep joint IDs distinct from `T37`.

Choose the relevant subcommand of `python3 scripts/check_batch.py`.

| Evidence | Scope |
| --- | --- |
| `check ID MODULE --build-only` | Strict Lake build of named targets only |
| `check ID MODULE ... --clients TEST ...` | Named strict builds, registered importing tests and a transitive axiom audit of the named production modules |
| `affected --base REV` | Static candidates from Lean's header parser and the current Git diff, including untracked sources. Choose `--json` for the full list. No build |
| `verify --base REV` | Strict build of affected modules, their tests and local production dependencies, separate affected independent clients and one joint transitive axiom audit |
| [Mathematical acceptance](acceptance.md) | Separate source judgment, real application, independent review at the candidate revision and all applicable delivery checks |

Review the scope before a potentially large `verify` build. Discovery
shares [the import checker](../scripts/check_imports.py).
It excludes the aggregate test root from focused builds. Changes to pins,
vendored sources, the audit driver or removed local modules prevent a
scoped verification. Review other packages and scripts separately.
Named checks defer unrelated header errors. Whole-graph checks require
all headers and registrations to be valid.
The static graph can miss dynamic callers. Retain the independent client
inventory, joint root checks, full audit and [reviewed build provenance](acceptance.md#build-provenance)
whenever required. A recorded batch check cannot issue a certificate.

For new tests, `python3 scripts/check_batch.py register LeanGeometryTests.MyTest`
previews missing imports. After inspecting the diff use `--write` to append
to a plain test registry. Repeat the import check and test the intended
type and `assert_no_sorry` as usual.

Batch checks run `lake build --wfail` and `lake env lean` with warnings
as errors. They take the same exclusive workspace lock as
`python3 scripts/research.py build`, so stop the session first. Use the
pinned compiler and import parser on PATH. The `--jobs` option on `verify`
limits independent client replays only (default one).

Each attempt has its own `.lake/checks/ID/attempt-N/` with the starting
HEAD, inputs, commands, target lists, output digests and logs. A retry
supersedes earlier passes immediately. On failure read the short diagnostic
first. Changed recorded sources, pins, named products or logs
invalidate the result. Check the revision, new callers, external dependencies
and environment separately. Publication still requires approval.

### Recovering a cached import

For a trusted directory from `lake cache stage`, register the mapping
under the package that produced it. For example, in a fresh local cache
with artifact reads enabled, `lake cache unstage "$dir" TauCeti` makes a
Tau Ceti export available to Lake. Omitting the
[package argument in Lake 4.36](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/lake/Lake/CLI/Main.lean#L806-L817)
registers it under the workspace root. The command can succeed while
the dependency still needs a rebuild. Use the actual package name at
the current pin, currently `FormalPapers` for PaperLib.

For these two dependencies, leave `LAKE_ARTIFACT_CACHE` unset when
consuming staged results. [Lake’s defaults](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/lake/Lake/Config/Monad.lean#L185-L203)
allow reads without opting all other packages into cache writes.
Set `LAKE_RESTORE_ARTIFACTS=true` on the build to materialize files
for direct Lean clients. Even `--no-build` permits unpacking.
Check [strict diagnostics and actual callers](acceptance.md#before-merging-into-main)
at delivery. Verify [producer history](acceptance.md#build-provenance) for migrations.

Keep `.lake/build` and dependency builds between sessions. Lake normally
reuses matching results. If a direct Lean client or the shared checker
reports a missing artifact after a cache hit, first check the module name
and source at the current pin. From the package root restore the affected
import and rerun the client. This example assumes the [tangent test](../test/LeanGeometryTests/TangentConeCompat.lean)
is missing its density dependency. Substitute the actual missing module.

```sh
LAKE_RESTORE_ARTIFACTS=true lake build --wfail +LeanGeometry.GMT.Rectifiable.Density
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/TangentConeCompat.lean
```

With the shared checker, also restart the affected client as above. For
many missing main-library modules, omit the `+Module` target. Lake can
rebuild stale inputs. `lake build --no-build --wfail` checks freshness
without permitting a rebuild. A direct import can still fail until the
artifacts are local. If it fails again, inspect the import path, package
and original diagnostic. If a large combined import reports a read failure
on a file that exists, check process limits including `vm.max_map_count`
on Linux. For a public API probe, put `module` before both `import Mathlib`
and `import LeanGeometry`. At this pin a legacy file loads private data
transitively. Preserve separate legacy compatibility checks and the
[private declaration audit](../test/independent/LibraryAxioms.lean).
Avoid clearing caches or changing pins.

## What we measured

We used [b22f375](https://github.com/FilSid/LeanGeometry/commit/b22f375133528fb309797bba795d33e906e29ebf)
with Lean 4.36.0, built dependencies, a four-CPU quota and 16 GiB of memory.
We ran each method on two temporary clients. The first used the
[Gaussian example](../examples/starter/GeometryStarter.lean). The second
appended a density-one example to the [tangent-plane test](../test/LeanGeometryTests/TangentConeCompat.lean).
Each client had an initial check followed by five changes to its last proof.
Each sequence included one type error and its repair. All four methods
detected both errors and accepted both repairs.

| Check method | Median of ten edits after opening | First checks of the two files | Sum of all twelve check calls |
| --- | ---: | ---: | ---: |
| Start `lake env lean` each time | 3.764 s | 8.26 s, 4.15 s | 50.15 s |
| Resolve `lake env` once, start Lean per check | 1.480 s | 1.36 s, 1.64 s | 17.60 s |
| LeanAFskills `lean_check.py check --json` with a local daemon | 0.105 s | 9.00 s, 6.10 s | 16.28 s |
| Experimental direct calls to the same checker's `Session.check` | 0.0152 s | 8.82 s, 5.46 s | 14.42 s |

The last column sums time from each check request to diagnostics. It
includes opening files, and excludes edits, the outer launcher and
shutdown. The single-environment batch took 20.37 s including its launcher.
The CLI baseline and daemon requests alternated order. The other methods
ran later, so filesystem caches may favor them. The daemon had one worker
slot and kept both files open. Direct calls checked successive document
versions in one Python process, avoiding client startup and mailbox polling.
This internal API is experimental. It does not include agent communication.

Against a fresh `lake env lean` per edit, the daemon reduced median warm
latency by about 36× and the direct prototype by about 248×. Including
both first loads, the ratios of total check time were 3.1× and 3.5×.
Against running Lean in an already resolved Lake environment, the warm
ratios were about 14× and 97×. These samples cover
small edits late in a file. They do not measure a changed public definition,
a proof search, parallel throughput or time to an accepted result.

## Follow-up with strict diagnostics

On the same toolchain with built dependencies, we repeated the two-client
experiment above with `--strict`. Across ten warm edits, the median was
4.756 s for a fresh `lake env lean` and 0.102 s for the shared client
(about 47×). The twelve checks including both first loads took 54.92 s
and 18.15 s respectively (3.0×). Both methods rejected the two type errors,
accepted their repairs and rejected a separate unused-parameter warning.
The earlier client reported success on that warning. The updated import
walk found build traces for all 119 Qin and 7 OpenGA compatibility modules
reachable from the root. Each generated source now uses its owning package.

In a separate 100-edit run on the tangent-plane client, we changed a
definition near the start and a proof at the end. In each block of ten,
edit 5 introduced a type mismatch and edit 8 an unused parameter. The
checker rejected all 20 bad versions and accepted the other 80. Fresh
strict Lean processes agreed on edits 5, 8 and 10 of the first, sixth and
last blocks. This checks recovery in one file. It gives no estimate of
the probability of missing an arbitrary mathematical or cross-file error.

## Parallel work

Choose Lean concurrency independently of [team size](../roadmap/agent-workflow.md#p24-coordinate-around-mathematical-statements).
Serialize dependent checks. For independent files the shared checker can
use `--workers 2` if CPU, memory and load allow it. In the
[varifold trial](../roadmap/agent-workflow.md#first-parallel-proof-trial)
three provers shared two compiler slots with almost no queueing.

**Keep an existing gate in force.** In a standalone checkout leave the
gate off by default. If several helpers need file
checks beyond the compile budget, use the
[compile gate](../.agents/skills/lean-orchestrator/scripts/pipeline/compile_gate.py)
for those checks on Linux. The lead creates one private directory per
session and passes the same absolute path and limits to every participant.
Here is a one-slot example from the checkout root.

```sh
LEAN_GATE_DIR=$(mktemp -d "$PWD/.lake/session-gate.XXXXXXXX") || exit 1
export LEAN_GATE_DIR
export LEAN_GATE_SLOTS=1 LEAN_GATE_PER_WORKTREE=1 LEAN_GATE_INTEGRATOR_RESERVED=0
export LEAN_GATE_CLASS=worker
gate=.agents/skills/lean-orchestrator/scripts/pipeline/compile_gate.py
file=examples/starter/GeometryStarter.lean
lake env python3 "$gate" run --real "$(lean --print-prefix)/bin/lean" -- \
  -DautoImplicit=false -DwarningAsError=true "$file"
```

Only checks sent through this command share its limit. Account for Lake
and language server workers separately. The gate can run unthrottled if
bookkeeping fails. Check the log in `$LEAN_GATE_DIR/log` and serialize
checks at the lead when the gate is unavailable or unreliable.

**Integration in one checkout.** The lead alone edits shared interfaces,
imports and test registrations, runs shared builds and integrates changes.
Inspect each change, rebuild in prerequisite order and retest affected
clients together. On a failure or interface change, pause dependent work
until [fresh checks](#where-a-fresh-check-matters) pass. Revisit reviews
affected by the change. Continue independent work.
Use a [dedicated queue](#integration-rehearsal)
only for independent branches with a separately provisioned and authorized
integration environment. A parallel request alone does not install wrappers,
create worktrees, publish commits or start persistent services.

## Which infrastructure is useful?

| Component | Value and current use |
| --- | --- |
| `lean_check.py` | Use a bounded session for repeated edits. Separate files have separate workers and share the server index. |
| `compile_gate.py` | Limits active compiler processes under contention. It adds overhead to light work and does not limit language-server workers. Keep it off for isolated checks. |
| `compile_report.py` | Summarizes wait, failures and repeated work in gate logs. Compare wall time as well. Logs omit ungated jobs and can be missing. |
| `prover_limit.py` | Estimates a worker count using waits, load and optionally cgroup memory. Insufficient, invalid or wholly failed samples now select the configured floor. The host must enforce the limit. |
| `land.py` | Serializes integration of reviewed, independent changes. Consider it for several concurrent writers after provisioning an isolated integration environment. Use one integrator for a small team. |
| `cache_gc.py` | Estimates reclaimable space in a shared artifact cache. Inspect the dry run and include all live trees. Leave normal local Lake caches intact. |
| Agent launcher | The research skill selects the next ready problem within the session. Persistent launching, ownership, budgets and recovery need host support and measured demand. No background scheduler is installed. |

### Concurrency and cache experiments

On four CPUs and 16 GiB, we ran the starter and tangent clients with
one Lean thread each inside one Lake environment. Median wall time for the
pair over three rounds was 3.52 s serial, 2.05 s parallel, 3.35 s with one
gate slot and 1.99 s with two. The gate reported p90 waits of 1.65 s and
0 s respectively over six jobs per configuration. Other tests were running.
The small difference between the two parallel variants is inconclusive.
Use two independent jobs as a trial when resources permit. Parallelism
explains the gain. A limit helps when work competes for resources.

A separate four-job simulation with 250 ms processes and five rounds
confirmed that the per-tree cap can serialize work despite spare global
slots. The median was 0.32 s at four slots and 0.67 s at a cap of two.
With a trial floor of one and a ceiling of two, 20 successful low-wait
samples allowed two. Bad or all-failed reports fell back to one.

At [1b10a1c](https://github.com/FilSid/LeanGeometry/commit/1b10a1c46969b0fafa69e7b95d17b615bff53489)
Lake reported all targets current with rebuilding disabled. All 1,534
library modules had local `.olean` files. In an isolated Lean 4.36 trial,
two copies of a tiny package shared a cache with `LAKE_ARTIFACT_CACHE=true`.
The second build succeeded but a direct Lean import failed. The
[targeted restore](#recovering-a-cached-import) made the client pass
without recompilation. After a definition changed, Lake refused a
no-build check. Rebuilding changed `.olean.private` even though the public
`.olean` bytes stayed identical. The old client failed and the updated one
passed. Checking one file's existence or hash would miss that difference.

Stopping the language server releases open documents and preserves disk
artifacts. A garbage collection dry run found no reclaimable bytes among
seven hard-linked artifacts. Omitting the live tree would have dropped
its index. Leave automatic cleanup off.

### Integration rehearsal

An integration queue collects reviewed commits from separate workers.
For instance, a change to a tangent-plane interface and a new varifold
client may each pass against yesterday's code. The integrator tests the
interface change on an isolated branch, then checks the client against
the updated interface. Return a failing client for repair. Approval is
specific to a commit. The queue does not select research goals, certify
fidelity or merge the public PR.

Independent writers maintain separate changes over successive integration
rounds, so one writer's base can fall behind another's. A burst of readers
or short-lived helpers rarely creates that problem. The coordinator can
propose a trial before starting such a campaign, or when existing build
logs and integration history reveal repeated waits, redundant builds or
late conflicts. Do not wait for the user to diagnose them. Compare time
to an accepted result, rework and resource use on similar batches with
one integrator and with a queue. Keep deployment a separate decision.

A production integrator needs a separate checkout to combine and discard
candidates without disturbing ongoing work. Workers must be unable to edit
the reference dependencies, checker, policy or approval records. Review
attaches to the submitted commit. A replacement commit needs a matching
review. The [landing script](../.agents/skills/lean-orchestrator/scripts/pipeline/land.py#L863-L909)
then records integration in another commit. Apply [formal acceptance](acceptance.md)
to the exact revision being delivered.

The [optional configuration](../scripts/lean-geometry-pipeline.example.json)
uses the root package and disables pushing. The static checker compares
configuration with the reviewed commit and a separately protected,
prebuilt read-only snapshot. Check every local path dependency against
that snapshot. In the original two-adapter rehearsal, the audit ran the
generators on temporary copies to protect the snapshot. Those copies
took about 191 MiB on that historical pin. Recheck disk needs for the
current [pinned sources](../external/).

We checked the real manifest's 18 package paths and rehearsed queue
verification on a small fixture with two local packages. Missing review
blocked the candidate. An approved revision passed static checks, build
and axiom checks. A changed generator failed the snapshot comparison even
with policy approval. No branch was integrated. A live rollout would
still require a protected snapshot and checker installation, approved
guard configuration, an integration checkout and verification against the
actual library. Keep PR checks, independent review and package audits.

**Before a trial**, review the guard policy against existing Lean code.
At the same revision as the cache trial, applying the default
[scanner](../.agents/skills/lean-orchestrator/scripts/static_checks.py#L378-L403)
without exceptions to all 1,534 files flagged 1,020 files. There were
1,018 `notation` reports, including [local notation](../LeanGeometry/GMT/MeanCurvatureFlow/GaussianDensity.lean#L17),
and five `docstring_brace` reports. Some files triggered both. These are
policy matches. The queue scans the whole text of changed Lean files,
so an unrelated edit can trigger a pre-existing match. Rehearse typical
changes and review any narrowly scoped exceptions before rollout.

## Next experiments

Lake 4.36 can reuse ordinary imports after a proof edit while rebuilding
`import all` clients. A changed `[simp]` attribute can invalidate both even
with identical theorem types. Investigate [Lake's import traces](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/lake/Lake/Build/Module.lean#L342-L368)
before adding caches. Separately account for runtime inputs such as the
source tree and private declarations read by the whole-library audit.

1. Compare edits near the start and end of a proof file, a changed import
   and a shared definition with downstream clients. Include a stale-import
   control. Track first loads, reopenings, memory and complete session time.
2. Compare starting from the topic handoff with starting from a historical
   log on matched tasks. Count repeated searches and time to the first
   verified use of a relevant result. Record when discovery avoids an
   entire proof.
3. Test the intended consumer before distributing a proof. Compare rework
   from late changes to assumptions. Give independent tasks disjoint files
   and compare one worker with two at the same resource limit.

Use the [end-to-end comparison](../roadmap/agent-workflow.md#measuring-the-100-goal)
and its [paired trial](../roadmap/agent-workflow.md#p64-unit-tangent-transfer-trial)
to interpret timings. Avoid multiplying speedups from overlapping stages.
