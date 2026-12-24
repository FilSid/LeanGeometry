# First use, simplification and acceptance preflight

**P6.5 development complete. NOT READY to merge.** This record establishes
a candidate and the remaining work. It contains no new mathematical verdict
or certificate.

| Revision | Role |
| --- | --- |
| [bd30a18bb0b18f50246950ae7875d183c7bd6527](https://github.com/FilSid/LeanGeometry/tree/bd30a18bb0b18f50246950ae7875d183c7bd6527) | Candidate for P6.6 |
| [2b22c85444be823e052204b37bd1d9298de13c69](https://github.com/FilSid/LeanGeometry/tree/2b22c85444be823e052204b37bd1d9298de13c69) | Remote main and merge base at preflight |
| [2eec32e617d0ad7977b848c3fe5435e3ebd61aef](https://github.com/FilSid/LeanGeometry/tree/2eec32e617d0ad7977b848c3fe5435e3ebd61aef) | Public source used for first visits and the independent consumer |

## Where a new researcher can start

The [previous public reader](../2eec32e617d0ad7977b848c3fe5435e3ebd61aef/public-reader.md)
followed six questions from the homepage to results, corrections, remaining
work and contribution options. A [fresh agent](continuity.md) independently
followed the public branch to unit tangents, smooth flow versus Brakke flow
and Ilmanen's local sheets. Its scope preview is a planning exercise.
The proposed public `ae_transfer_on_piece` is currently a private test.
It assumes the tangent on the piece. The [updated handoff](https://github.com/FilSid/LeanGeometry/blob/bd30a18bb0b18f50246950ae7875d183c7bd6527/roadmap/gmt-and-mcf.md#resuming-the-tangent-plane-problem)
also points to chart and two-dimensional area calculations for the next
slice problem. Do the [phase-one extraction](https://github.com/FilSid/LeanGeometry/blob/bd30a18bb0b18f50246950ae7875d183c7bd6527/roadmap/README.md#gradual-ilmanen-migration)
before resuming Ilmanen.

These are same-host trials. One cloud instance was available. A saved
environment configuration or another agent does not establish machine
independence. Keep the [independent-machine procedure](../f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/README.md)
and separate evidence backup open.

## Fresh starts and outside use

Linux x86-64, three Lean threads. Measurements below are single wall
times with varying machine activity. The clean public clone and consumer
had separate home, Lake cache, Mathlib archive and build directories.
Both initially used the installed official Lean 4.36.0. No original
LeanGeometry build or dependency checkout was supplied to either trial.

- The [light configuration](https://github.com/FilSid/LeanGeometry/blob/bd30a18bb0b18f50246950ae7875d183c7bd6527/examples/starter/README.md)
  resolved nine packages and fetched 2,624 Mathlib archives from master
  in 46.23 s including cache tool preparation. The [strict Starter](checks/begin.log)
  took 4.54 s. Replacing positive weight by nonnegative weight broke the
  strict proof. The nonnegative version passed in 2.82 s. The
  [first README block and both exercises together](checks/lite-readme.log)
  passed. The [scratch example](GaussianOrder.lean) compares signed
  weights. Its [checks and previews](checks/contributor.log) distinguish a
  client-only edit from promoting a named result. Neither was submitted.
- In another temporary installation [Elan 4.1.2 installed but the automatic
  Lean download failed](checks/install.log) with an HTTP 403 tunnel error.
  The HOME warning reflects isolation. We [verified](checks/release.log)
  the [official Linux archive](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
  against the GitHub release API SHA-256
  `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`,
  linked it with `elan toolchain link "$(cat lean-toolchain)" "$PWD/lean-4.36.0-linux"`,
  and checked the exercise and Gaussian registration test using the
  already prepared Mathlib checkout. Neither pin nor host Elan was changed.
- The [standalone project](consumer/) was created with no manifest. Its
  [remote Git dependency](consumer/lakefile.toml) was resolved with
  `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update LeanGeometry`. The [285.93 s
  update](checks/update.log) issued two missing nested manifest warnings.
  We [matched all 16 Git pins and both relative compatibility package paths](checks/down.log)
  to the library manifest. The [generated lock](consumer/lake-manifest.json)
  includes LeanGeometry itself. There were no local Git alternates,
  symlinked packages or absolute dependency paths.
- Full PaperLib materialization reached about 6.4 GiB here. To fit an
  8.8 GiB temporary filesystem we narrowed the fresh pinned checkout,
  after it materialized, to root files and the 48 sources identified by
  `prepare_paperlib_checkout.closure` against the downloaded library.
  This reduced it to about 1.1 GiB without changing the revision or
  mathematical files. This intervention overlapped dependency setup.
  With the Starter's two Mathlib targets the cache step took 27.13 s,
  the default build 8.59 s and a no-build confirmation 4.47 s.
- The [second client](consumer/GeometryStarter/Wider.lean) derives finite
  varifold mass over a compact subset of the domain, transports distances
  across the projection model and uses Qin metric positivity. An initial
  draft omitted the public import for an exported type. We used
  `public import LeanGeometry.GMT.Varifold.Basic`. An unregistered top-level
  [module query failed](checks/warmup.log). Placing the module under the
  existing library fixed discovery. The [expanded build](checks/wide.log)
  fetched 320 additional Mathlib archives and built 27 Tau Ceti modules,
  the PaperLib projection module and both compatibility leaves.
  Building the selected targets after preparation took 58.93 s.
  [Moving the project](checks/restore.log) and setting aside the consumer,
  library and both local compatibility builds led to seven recompilations
  in 11.59 s, then a 4.28 s no-build check. Other pinned dependencies were
  retained. The manifest remained unchanged.

To repeat from an extracted copy of `consumer/`, keep its manifest.
Allow space for the full sources or use the checkout's existing sparse
preparation when working in LeanGeometry itself. Use the matching Lean
toolchain, Git and Python 3.11+. With enough space, the full Mathlib
cache avoids a long argument list. The following is the targeted route
used for the second client after the documented Gaussian build.

```sh
lake build --wfail OpenGACompat/prepareOpenGA QinCompat/prepareQin
python3 - <<'PY'
import json, subprocess
modules = json.loads(subprocess.check_output([
    "lake", "--json", "--no-build", "query", "+GeometryStarter.Wider:transImports"]))
roots = [m for m in modules if m.startswith("Mathlib.")]
assert roots
subprocess.run(["lake", "exe", "mathlib/cache", "--cache-from=master", "get", *roots], check=True)
PY
lake build --wfail GeometryStarter +GeometryStarter.Wider
lake build --no-build --wfail GeometryStarter +GeometryStarter.Wider
lake env lean -DautoImplicit=false -DwarningAsError=true GeometryStarter/Wider.lean
```

## Maintenance decisions

The [tooling review](last-code-review.md) covers both the original defects
and their resolution. In temporary Git repositories the old pool lost
uncommitted replacements ([before](checks/before.log), [after](checks/after.log)).
It also discarded a late draft after a rejected fast-forward. Git now handles
matching deletions. Each sync reserves a fresh directory so an immediate retry
cannot clear earlier saved work ([before](checks/retry-before.log),
[after](checks/retry-after.log)). [Pool and worktree tests](checks/pool-final.log)
passed. Keep writes to the affected files separate from synchronization.
The PR collector now uses the same identity test for both reads and still
compares the body. No authority or evidence requirements changed.

Retain topic imports and private tests, independent paper locks and separate
review of fidelity, verification and provenance. A preview can check paths,
but only a real import demonstrates usability. Keep orchestration, Beam
and the shared checker optional for local work. The [paired pilot](../f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/efficiency.md)
gave no evidence of a 100-fold research gain. Both arms used the same
mathematical knowledge. The [parallel trial](https://github.com/FilSid/LeanGeometry/blob/bd30a18bb0b18f50246950ae7875d183c7bd6527/roadmap/agent-workflow.md#first-parallel-proof-trial)
saved a few seconds while increasing aggregate worker time. Keep one owner
for shared inputs. Use parallel work where genuine independence or disjoint
work justifies it.

## Candidate and remaining acceptance

The [independent scope review](scope66.md) and [deployment review](first-ci.md)
record the public starting revision. Since then five commits changed 11
tooling, test and documentation files. The [candidate comparison](checks/preflight.log)
repeated the scope checks against main. The 287 paths and [target table](scope66.tsv)
are unchanged. The local merge tree equals the candidate tree. No toolchain,
package inputs, compatibility sources or Lean files changed since the transfer
revision. Check [input hashes](checks/inputs.sha256) from the source root.

- [Root regression log](checks/final-lean.log). Warm `lake build --wfail LeanGeometry LeanGeometryTests`,
  the seven strict clients in `scripts/ci_project.sh`, all 16 topic imports,
  the lightweight Starter, six fenced Lean examples and the two additional
  Gaussian clients passed. The library audit reported 23,919 declarations,
  including 14,960 private, over 1,538 modules with only the standard three
  axioms. [Paper prechecks](checks/check-papers.log) used a candidate export,
  warm per-project builds and previously prepared dependency trees. Both
  `--no-build --wfail` checks and `check.py --audit-only` passed. All four
  tables matched. See the [previous full paper tests](../2eec32e617d0ad7977b848c3fe5435e3ebd61aef/paper.log).
- [Historical output comparison](checks/calls.log). For groups 1–26 read
  `f919e7f61f1fae4f7d07147ffc618a57dd9202ae/certificates/N.md`, then
  `0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/certificate.md` for 27.
  The first attempt stopped at 9 because a historical application path
  was used to locate a later certificate. The complete rerun used the
  certificate directories above. Parse each report with its original
  revision, check its claim keys against the table and confirm that parsing
  against the new head fails. Regenerate the public probe with
  `acceptance.public_client` and run `lean -DautoImplicit=false -DwarningAsError=true --stdin`
  separately per group in a single `lake env`. All 27 outputs matched after
  stripping outer whitespace. A historical application and its certificate
  probe need not be the same file.
- [Local links and GFM checks](checks/links.log), [MathJax](checks/math.log),
  87 script tests, six pure checker tests, 13 skill checks, tracked-file
  Han scan and `git diff --check` passed. Local rendering checks cannot
  guarantee GitHub display. The homepage and corrections layout did not change.
- [Offline PR simulation](checks/ci-boundary.log) used three fixture pages
  from the candidate diff. Dropping any planned project failed. The [local
  contribution check](checks/no-report.log) correctly rejected missing reports.
  No live PR was created.

For P6.6, recheck the exact head and base, each review's assumptions, sources,
providers, changed descriptions and clients. Get current independent verdicts
for all 107 targets (103 local and four upstream uses) and Starter. Verify
input provenance and isolate the root, both local compatibility packages
and affected dependencies. Run the full [acceptance procedure](https://github.com/FilSid/LeanGeometry/blob/bd30a18bb0b18f50246950ae7875d183c7bd6527/docs/acceptance.md)
including registered and independent checks, both paper suites, separate
Starter evidence with the combined log and a batched main issuance. Replay
and archive evidence separately. With authorization, check first deployment,
the actual merge parents, report texts, logs, branch rules and required
hosted check. Reassess any drift. Leave the LG4 update until after merge.
