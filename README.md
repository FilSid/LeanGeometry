# LeanGeometry P8 verification records

Each directory refers to a full source commit. Verify published files
with `sha256sum -c SHA256SUMS`. The [development record](https://github.com/FilSid/LeanGeometry/blob/9e547bf38b6d9bc983cf9afde51b6927f2e76054/roadmap/p8-results.md)
describes the mathematical scope, independent reviews and test limits.
The [handoff](https://github.com/FilSid/LeanGeometry/blob/9e547bf38b6d9bc983cf9afde51b6927f2e76054/roadmap/p8-architecture.md#current-task)
lists the delivery conditions. Only the maintainer can approve and merge.

## Current task

**2026-12-27 UTC · P7 through P8.5 closed.** The maintainer merged
[PR 32](https://github.com/FilSid/LeanGeometry/pull/32) at
[9e547bf3](https://github.com/FilSid/LeanGeometry/commit/9e547bf38b6d9bc983cf9afde51b6927f2e76054).
[Merge identity and prior evidence](#merge-on-main) agree.
[Hosted main verification](#hosted-main-verification) passed on attempt 1.
All [four standalone projects](#four-retired-projects) have retired.
[Routine contribution checks](#routine-contribution-after-deployment)
passed locally with the deployed policy. At closure no subsequent
ordinary PR had exercised that path on GitHub. No extra PR, cold
build, workflow or source change was needed. No further development
stage is scheduled.

See [P8.4 closure](#p84-closure), [independent handoff](#p85-integrated-handoff),
[replay](#final-acceptance-replay), [interface changes](#cumulative-public-interface),
[cold build](#final-independent-cold-build), [official PR verification](#official-merge-verification)
and [two measurement corrections](#timing-corrections-for-the-frozen-candidate).
The mathematical questions remain [open research directions](https://github.com/FilSid/LeanGeometry/blob/9e547bf38b6d9bc983cf9afde51b6927f2e76054/roadmap/gmt-and-mcf.md#open-research-directions).

## P8.4

- [Coexistence](https://github.com/FilSid/LeanGeometry/actions/runs/52049231169)
  at `155b3a78` passed all three builds. The
  [log retrieval](https://github.com/FilSid/LeanGeometry/actions/runs/52062777988)
  recovered the original root transcript.
- [QinBridge successor log](58ab037c3c6118ddabfd6075f2df938fdc833dee/papers-Tosatti-KAWA-QinBridge.log)
  at `58ab037c` covers the replacement after removing the child.
  Seven main records and one package report passed for that transition.
  The local child archive has SHA-256
  `a0294c0253cb25ced34e33180d09100d038b94dba7443e2901932792125319f4`.
  It retains the detailed reviews and the authenticated joint logs.
  KAWA still existed on that revision.

## Cumulative verification

[Candidate 2fa945ec](https://github.com/FilSid/LeanGeometry/tree/2fa945ecedab6e4a574420e37979e1ae37291178)
has tree `928de1d5441ad69a698ba633cfafa6b046c22beb`.
The workflow-only branch at `b658bfcf` schedules a
[separate cold job](https://github.com/FilSid/LeanGeometry/actions/runs/52090995220/job/161069519494)
with that checkout. The workflow itself is absent from the candidate.

- The [offline scopes](2fa945ecedab6e4a574420e37979e1ae37291178/scopes.json)
  retain both readers' results with local paths omitted. At
  `a6d0c393` and `2fa945ec` they agreed on all 28,717 paths, ten
  scopes, four retirements and one build root. The ordered local
  merge has the candidate tree. This comparison took 20.957 s,
  used 212,992 scratch bytes and reached 65,056 KiB RSS for the
  reader and 84,388 KiB for its largest child. No reports were
  supplied at this point.
- The 221 script tests and six pipeline tests passed. Checks for
  13 skills, 15 Lake pins, 17 sample anchors, 1,571 vendor module
  records, 1,814 library modules and 352 test modules passed. The
  explorer test exercised 498 selections and filters over 683 edges
  with 549 source links. These are tests of the frozen source.
- The current plan covers 99 main review groups and nine packages,
  246 compact claims and 1,960 distinct expanded targets. Require
  actual results for all of them, including each physical provider
  and both performance edits, before publication.

### Standalone local producer

The [local cold build summary](392052573474e8c5cdbb4981545afaf2fbb10e56/local-build.json)
at `39205257` covers the second attempt. The first ran out of disk.
The second started with no parent and empty product directories.
No restored build cache or retired project supplied an import. All
three commands exited successfully in 167 min 5 s together. The
source, compiler, locks, command headers, strict diagnostics and all
168,756 artifact digests were checked again before approving the
producer for this revision.

The first command compiled 1,814 library modules and 1,502 maintained
Qin modules. The second compiled the 352 test modules. The five
external source maps and 1,571 maintained modules passed. Of the
40,421 external declarations tested, 11,751 were private. The only
reported axioms were `propext`, `Classical.choice` and `Quot.sound`.
This receipt covers the local producer only.

[Lecture successor](392052573474e8c5cdbb4981545afaf2fbb10e56/papers-Tosatti-KAWA.log)
and [integration successor](392052573474e8c5cdbb4981545afaf2fbb10e56/papers-Tosatti-KAWA-QinBridge.log)
are the exact four-phase logs for that revision. Each covers the
current replacement's strict build, registered tests, independent
application and full declaration audit. Neither command set builds
an absent package.

| Standalone selection | Modules | Declarations | Private |
| --- | ---: | ---: | ---: |
| Lecture plus lecture aliases | 187 | 3,019 | 1,117 |
| Integration plus integration aliases | 47 | 494 | 249 |
| All root library modules | 1,814 | 27,552 | 16,347 |

The transfer reconciles 3,513 physical records in 234 nonempty
modules. These include 1,729 direct public occurrences and 418
compatibility aliases. Both generated tables agree byte for byte
with the checked versions. The local run covered 17 compiled
anchors, 29 topic imports, 14 independent checks including DLSMain
and DLSIntrinsic, and nine downstream applications in both module
modes. All 236 selected project modules replayed. The adapted Qin
proofs have a separate verification record.

The replays and 202 text clients completed with their final product
checks. The public comparisons matched 250 direct probes, 49 grouped
clients and ten expanded displays. The independent preservation
review checked all 418 aliases and 1,729 provider rows. Its sealed
manifest has SHA-256
`0bc9d1fce628972d2acc6d5b0b9e69c2ace0149afa7fe271f4e36b22a4b2ec68`.

The adapted Qin run checked 1,383 modules. It directly replayed
29,975 safe entries in 1,362 modules. Each of the
[21 timeout records](392052573474e8c5cdbb4981545afaf2fbb10e56/timeout-review.tsv)
has a matching whole-module recompilation. Those comparisons cover
1,004 records including 1,003 safe ones. The 18 unsafe or partial
compiler records across both sets are excluded from direct kernel
verification. The independent reviewer matched each excluded name
to its external audit entry. All 4,857 compiled object, server and
private component hashes matched the prior runs. The comparison
manifest has SHA-256
`7bfa8ac6896848e4b651fbabf43475c16c3b8d6eeb25bdc2fe5d3da0d20d90c3`.

### Timing corrections for the frozen candidate

**2026-12-27 UTC.** Use the following two trial peaks in place of
the values in the [timing notes](https://github.com/FilSid/LeanGeometry/blob/2fa945ecedab6e4a574420e37979e1ae37291178/roadmap/p8-results.md#proof-timing-and-scope).
The [36 measurements](2fa945ecedab6e4a574420e37979e1ae37291178/timings.tsv)
come from the CPU and TIMED lines in each job. Peak RSS is the
largest single invocation in the indicated comparison.

| Run and scope | Three trial peaks, KiB | Correct maximum, KiB | Originally reported, KiB |
| --- | --- | ---: | ---: |
| [52081715289](https://github.com/FilSid/LeanGeometry/actions/runs/52081715289/job/161039838168), earlier-slit module only | 2,333,124 · 2,335,152 · 2,337,140 | 2,337,140 | 2,335,152 |
| [52087929855](https://github.com/FilSid/LeanGeometry/actions/runs/52087929855/job/161059634900), three-file sequence | 2,386,284 · 2,383,452 · 2,395,344 | 2,395,344 | 2,396,552 |

The original arms peaked at 2,439,168 and 2,430,448 KiB respectively.
The wall-time medians reproduce exactly. The last trial took 17.121 s
against 105.342 s. Compare arms within each job.

### Parent retirement review

The local transfer at `39205257` passed the independent preservation
review. The 80-file manifest has SHA-256
`acbc25445d7b6e2ea9de2a49fe5512d5e2ae2cc626725fce8d03b62f8fe7ea4c`.
The migration author confirmed the original terms separately,
including the componentwise ambiguity of potentials and the given
flow premise in the volume result. The original reviewer had taken
part in three proofs. Preserve the
[21 renewed source decisions](https://github.com/FilSid/LeanGeometry/blob/392052573474e8c5cdbb4981545afaf2fbb10e56/roadmap/p8-results.md#p83-independent-source-decisions)
and the 52 original classifications. This transfer makes no further
claim about the lecture notes.

All 49 main records and both replacement reports passed the two
transition readers. The largest main report is 53,898 characters.
Lean reproduced the current public types and axiom lists at the
retirement head. Negative controls rejected a missing certificate
or provider, claim, review, report, phase or log, including three
individual omissions of a congruence provider. This comparison
against `155b3a78` covers retirement alone. Repeat acceptance from
the actual main revision for the cumulative PR.

For local incremental checks the complete 10,547 compiler setup
files were preserved separately in a verified lossless archive,
SHA-256 `7db4584ea3b203f9e8e91a2d2a263b613d2d9f933c10253f558d482a4134eec9`.
It covers 11,402,530,950 input bytes. The parent receipt and
diagnostics remain unchanged.

### Hosted parent build

The [standalone run](https://github.com/FilSid/LeanGeometry/actions/runs/52079336724/job/161032109967)
passed on attempt 1 in 3 h 11 min 54 s. The only difference between
the workflow commit `13520f58` and the tested `39205257` is the
temporary workflow. The job checked out tree
`a95033f70dc7bcd02fe5e2aa982e0925ccff4a3a` without caches.
The base `a6d0c393` selected all four replacements. The logs cover
sixteen successful phase commands, all 14 independent checks and
the full root audit. After both replay commands the job rehashed
all 168,756 products. The local readback authenticated every member
and repeated the comparison of the project and adapted Qin logs.
The [21 whole-module comparisons](392052573474e8c5cdbb4981545afaf2fbb10e56/hosted-recompilations.tsv)
match the earlier triggers, counts and compiled component digests.

| Item | SHA-256 |
| --- | --- |
| [Artifact 17972826135](https://github.com/FilSid/LeanGeometry/actions/runs/52079336724/artifacts/17972826135) | `87444b8d0649fb1a71752177cd552a940eb67ecc4f1b1c02b17dbb5dbcfcd8a8` |
| Job seal for 240 files | `b72e4dff49eeedca29e79b02c673370b6cc2d8e7ec1acf817e9db0e573da2d11` |
| Hosted producer | `7c590af284005ad018dea4596a13540a971f96c51cfc571bd351599579a8ec44` |

GitHub artifact retention is finite. Preserve the original job and
archive separately from local work. The two producers have identical
product paths. Their setup arguments and traces can differ. Outside
those, the differences are confined to Mathlib. Four editor indexes,
three private objects and their seven Lake hash files differ. All
public objects and all project and adapted Qin compiled components
agree. Do not claim byte identity of the entire build.

### P8.4 closure

Independent checks traced the [seven file differences](392052573474e8c5cdbb4981545afaf2fbb10e56/mathlib-differences.tsv)
to four Mathlib modules reachable from both audited closures.
The strict producers compiled all four. A separate one-thread control
reproduced all 24 selected local files. The hosted receipt contains
their digests only. It cannot determine the exact cause or establish
equality of those private Mathlib proof terms. Neither build supplied
the other's products. All 226 table and associated client log files
matched. No discrepancy in pins, project outputs, audited declarations
or replay results was found. The independent manifest SHA-256 is
`7a093d9f161104ec9e023834b2f8ab3c75255b8f3c8db255d7795404035b5573`.

**P8.4 passed** at `39205257` for the recorded transfer scope. The
local `LeanGeometry-P8-4-evidence.zip` contains 4,020 checked records
plus its manifest. Its SHA-256 is
`7bcb45409a81f6f9313458c2059a0c0b12e96c88a704904f9f1c75d75313f8fb`.
The archive binds the coexistence, child and standalone records to
their respective revisions. No P8.4 approval covers a later head.

## P8.5 integrated handoff

The private two-observation task passed at the ordered local merge
`1adf103f` of policy base `54002484` and trial `bfc33041`. The
independent midpoint application, both registered consumers, 31 map
entries through 30 imports, 13 routine probes and the isolated base
worker passed. The worker checked 27,556 declarations, 16,349 private,
in 1,815 root modules and 40,421 declarations in 1,571 vendor modules.
It retained both Kähler applications without generating the historical
tables. The private draft and simulated fork used no formal reports.
Ten negative cases were rejected. No experimental PR was opened.

The initial test harness incorrectly rejected the ordinary printed
signature of the lecture application. It now requires that signature
and the volume application while rejecting historical module, axiom
or edge records. The missing signature and all three table mutations
failed. The original failure is preserved. The corrected integrated
run took 222.608 s after a 130.350 s incremental producer. These
figures include full product verification. This was a single-host
handoff across two models. It does not measure long-term or
cross-vendor performance.

## Final candidate checks

The [incremental build](2fa945ecedab6e4a574420e37979e1ae37291178/local-build.json)
at `2fa945ec` descends from the cold standalone producer.
All 82 changed trial products were quarantined. Each of the
158,171 remaining paths matched the standalone manifest before
the new build. No private exercise was included. The strict
producer took 380.288 s. It rebuilt 165 library and 23 test targets.
The 158,397 resulting products include changes to compiled data
only in the two edited modules. The real registered callers built
successfully. The current 1,814-module audit found 27,550 declarations
including 16,347 private ones. The 1,571-module vendor audit found
40,421 including 11,751 private. Both report only `propext`,
`Classical.choice` and `Quot.sound`.

The [package index](2fa945ecedab6e4a574420e37979e1ae37291178/packages.tsv)
identifies nine byte-exact logs in the [revision directory](2fa945ecedab6e4a574420e37979e1ae37291178).
All 36 build, test, application and axiom commands exited successfully.
For retirement owners the logs describe the replacements. The Qin
adapter contract uses the historical 120-module set. The separate
full vendor audit covers all 1,502 maintained Qin modules.

### Final applications and proof review

At `2fa945ec` both DLS clients and both Starter modes passed. The
isolated downstream project built its own copy of Gaussian and
GeometryStarter against the pinned dependencies. Lake reported five
missing per-vendor manifests when creating the downstream manifest.
These are the known package-resolution notices. The strict Lean checks,
two axiom probes and unchanged root lock check passed.

All 24 known workflow cases produced the expected exits including
three expected Lean failures. On the first attempt the supplementary
S16 zero client failed because its public statement used a private
import. Only that off-tree fixture changed to a public import. The
complete retry passed. The truncated bundle was rejected. All 17 F6
anchors, 29 knowledge-map entries and 498 explorer selections passed.
The map test caught a wrong topic. The explorer check uses a DOM test
double. These are regressions distinct from the independent handoff.

Independent reviewers confirmed 93 PDE, area and metric declarations,
149 further GMT and geometry declarations and the two edited proofs.
All 89 GMT client executions and 29 import probes passed. The 79
archived caller outputs still match. The old rectifiability import
keeps both implications but drops unrelated immersion exports. Use
explicit subject imports for those. The chart area derivative still
uses the full velocity equation, sign and cutoff term.

The native proof supplies both outgoing parameters explicitly. The
prefix splice cancels Boolean negation in the endpoint flags. Both
sealed consumers and the root caller checks passed. Removing broad
simplification removed two stored `congr_simp` records from
`MaterialEarlierSlitPrefixSplice`. For `refinedSlitParameter`,
160 of 163 entry routes retain another stored copy including the root.
For `retainedNativeSlitShore`, none of the 160 routes retains a stored
copy. Both names resolve on demand in Lean 4.36.0 through the original
narrow import. Both passed `assert_no_sorry` and the axiom checks.
A raw inventory can observe these changes.

The [paper successor](https://github.com/FilSid/LeanGeometry/blob/2fa945ecedab6e4a574420e37979e1ae37291178/docs/package-retirements.json)
checks matched 202 text clients, 10 expanded printouts, 49 public
batches and 250 direct probes covering 1,729 physical public rows.
Separate local kernel review, evidence issuance, cumulative comparison
and remote verification remain required.

### Final local migration review

The [provider crosswalk](2fa945ecedab6e4a574420e37979e1ae37291178/paper-providers.tsv)
lists all 1,729 paper obligations. It relates each original declaration
to its retained implementation, delivered spelling, actual import and
the line numbers in the successor log. The two signature hashes refer
to the direct and grouped printouts respectively. All match their
standalone counterparts. The same 12 signatures use different notation
across the two import contexts. Their five pairs of complete expanded
printouts matched again. The 418 opt-in aliases cover 416 proof helpers
and two size functions. No paper result was promoted in this comparison.

Both modes of nine downstream imports passed. The cumulative
retirement test with the base signal absent also passed, including
the 166 lecture and 36 integration clients and both full table
comparisons. The [local replay details](2fa945ecedab6e4a574420e37979e1ae37291178/local-kernel.tsv)
identify each timeout and excluded record by replay and audit line.
All 4,857 compiled component hashes in scope match the two P8.4
producers. The local independent review manifest SHA-256 is
`1a83a81f1bb5b9b155071430a145ee0e59a225ff1311c7dd8e7c454fbb5978cd`.

| Verification | Modules | Safe records | Theorems | Unsafe | Partial |
| --- | ---: | ---: | ---: | ---: | ---: |
| Project kernel replay | 236 | 3,513 | 2,624 | 0 | 0 |
| Qin kernel replay | 1,362 | 29,975 | 24,576 | 3 | 14 |
| Qin source recompilation | 21 | 1,003 | 851 | 1 | 0 |

All 21 deterministic timeouts were matched by full-module comparison
of 1,004 records. All 18 unsafe or partial compiler records are outside
direct replay. One is also in the 1,004 compared records. Both
transitive checks found only the three standard axioms. Independent
reviewers at `2fa945ec` passed the 99 main groups and nine package
decisions. Formal collection and hosted verification are separate.

### Final acceptance replay

At `2fa945ec`, the batch issued 99 current main reports. The
[108 normalized digests](2fa945ecedab6e4a574420e37979e1ae37291178/report-digests.tsv)
include the nine package reports. The PR text convention uses the
complete report, normalizes line endings and strips surrounding
whitespace. The [claim index](2fa945ecedab6e4a574420e37979e1ae37291178/main-claims.tsv)
gives each claim's report numbers and corresponding certified imports.
All 1,973 defining-module and declaration pairs match the expected
inventory. Public clients reproduced the recorded types and axiom
lists. Issuance took 487.76 s and replay 259.70 s with verified local
inputs. All nine logs matched.

The [offline preflight](2fa945ecedab6e4a574420e37979e1ae37291178/preflight.json)
used real commits and a local ordered merge. The checkout paths are
omitted. Both deployed and proposed readers checked all 28,717 paths,
ten scopes, four retirements and one active project. Each rejected a
missing scope, each of 108 report omissions, missing coverage for
each of 1,960 claims, the empty claims list and each of nine missing
logs. Separate controls rejected stale evidence, truncation and the
missing GreenIdentity provider. The 246 compact lines include the two
paper mappings. The deployed reader expands these to 1,962 occurrences,
the proposed one to 1,960 distinct claims. The set agrees. This is
separate from reading the live PR and its tested merge.

### Cumulative public interface

One unsplit comparison with all reports and the independent output
check passed. The candidate retains all 1,538 earlier library entry
modules and adds 276. Of 424,562 changed names, 400,438 changed only
in visibility. The 758 decisions cover 424,144 names including all 235
historical groups and the two generated congruence changes. The other
418 changes are the directly certified new aliases. No unexplained
difference, new transitive axiom, missing claim certificate or extra
certificate remained. This is not equality of all interfaces.

- Of the 74 claims unchanged at their certified imports, 14 retained
  the same selected records everywhere, 58 gained reach only elsewhere
  and two had other import differences. The two edited proof statements
  are among the 14. Proof bodies were inspected separately.
- 1,523 claims had 82,153 changed routes through imports without a
  separate certificate for that entry. These are compiled public
  import observations. The index counts those routes separately from
  the reported imports. The 418 retained helper spellings are distinct
  from the 418 direct forwards.
- P7 retired [44 Gaussian proof names](https://github.com/FilSid/LeanGeometry/blob/2fa945ecedab6e4a574420e37979e1ae37291178/docs/elliptic-integration.md)
  from the root and Imports.PDE, including the old zero-dimensional
  variance route. The positive-dimensional contract remains. P8.0
  removed incidental exposure for 33,198 names at 24 narrower imports.
  The [earlier repairs](https://github.com/FilSid/LeanGeometry/blob/2fa945ecedab6e4a574420e37979e1ae37291178/roadmap/p8-results.md#compiled-public-exports)
  restored all 36,700 affected pairs by explicit imports. The two
  generated losses are described above. The stored name count thus
  includes 45 global removals.

| Local record | SHA-256 |
| --- | --- |
| Issuance | `12a33c6c36334ff0a0ee9ae78d7836a48b54f08528469d680d388861b69c4399` |
| Replay | `d2c3753cd66f38ae88cd4989fbe7b5ee10f4b09f73ad01aae70ab96ca732907b` |
| Compiled public export | `03adc44da601248f910f4b4b875dd45af8a3ecb41834d0030cd7717e2a2161f5` |
| Decisions | `4a3f6eea423711b490b41e457e9d03653f82075070df70befc5f5d519e47a7fe` |
| Compressed unsplit result | `28f9802356850ea950f46b863fb6b0b9b3720d42e3deea0f5fb9d4d98c5eb6ed` |

## PR 32

[The cumulative PR](https://github.com/FilSid/LeanGeometry/pull/32)
opened as a draft. GitHub supplied test merge
`80352f11c5ddd28bc25b3d0dfc834798782ab7ad`. The parents in order
are base `a6d0c3930d7b0a6a75501775e6d28d19f2d80874` and head
`2fa945ecedab6e4a574420e37979e1ae37291178`. Its tree matches the
local preflight. The one edit at 12:36:49 UTC linked all
[108 reports](2fa945ecedab6e4a574420e37979e1ae37291178/live-reports.tsv).
The initial run covered the draft before that edit. The relevant
[run](https://github.com/FilSid/LeanGeometry/actions/runs/52109554174)
started after that edit.

The normalized body has 36,008 characters and SHA-256
`1b433af59537f45c774ed7c2b3f493bd4229d69392dd95d8d41f0152491aafef`.
The API readback before and after fetching comments matched. All
108 unique linked comment IDs, PR origins, contents and hashes agreed
with local issuance. Using that observed merge and these live inputs,
the deployed reader reproduced a 232,533-byte verification summary
with SHA-256 `3124f39f17c5fb9ef4ef08118ba502a1d7027591cadc2f84e5ead1249fc0fe87`.
This is a local expectation for the hosted receipt. The official
check and artifact require separate inspection.

### Final independent cold build

**Passed at `2fa945ec`.** On 2026-12-27 UTC the [read-only job](https://github.com/FilSid/LeanGeometry/actions/runs/52090995220/job/161069519494)
ran from 09:53:50 to 13:57:57. The workflow-only revision
`b658bfcf73878b1d7c317633c202791e19146b0f` checked out the exact
head and tree above with policy from `a6d0c393`. It started without a
producer parent. All build, test, audit, replay and digest steps passed.
The original job log, workflow and revision identities, artifact metadata,
manifest and raw files were independently checked.

| Record | SHA-256 |
| --- | --- |
| [Original artifact, 8,699,097 bytes](https://github.com/FilSid/LeanGeometry/actions/runs/52090995220/artifacts/17979274130) | `1f0ebd41fb25fe903de946f6206fd6078b8e7f3410ade1f377edb9c147ffc7ca` |
| Job seal over 240 files | `c59b55ff7e021235c0d9771fe8c6af3235115c6a8559a8d46dfd51ae938d98bc` |
| Hosted producer | `ea7d9d92142b67d81fe878d878724023fb02f38c76aafa86319fb375d471d27f` |

The 14 independent clients, 29 built topic imports and all four
replacements passed. Both replay totals match the local review.
All [21 fallback comparisons](2fa945ecedab6e4a574420e37979e1ae37291178/hosted-recompilations.tsv)
agree on triggers, counts and component hashes. All 4,857 in-scope
compiled components and 226 client and table files agree. The two
table logs reproduce 3,095 audited rows and 15,290 dependency edges.

The [product counts](2fa945ecedab6e4a574420e37979e1ae37291178/product-counts.tsv)
reconcile all 168,756 hosted and 158,397 incremental paths. The
10,359 absent local paths are previously archived setup arguments.
Among shared paths 147,648 are identical. Of 10,749 differences, 10,547
are traces and 188 are setup files. The [remaining comparison](2fa945ecedab6e4a574420e37979e1ae37291178/product-comparison.tsv)
identifies the same four Mathlib editor indexes, three private objects
and seven sidecars with exactly the P8.4 digest pairs. This does not
establish equality of private Mathlib proof terms. Twelve changed
Ilmanen products and sidecars match across the two current producers.
All 10,549 shared public object files agree. No project output
discrepancy was found. The required PR job tests the merge separately.

### Official merge verification

[Run 52109554174, attempt 1](https://github.com/FilSid/LeanGeometry/actions/runs/52109554174)
finished successfully at 14:15:27 UTC on 2026-12-27. GitHub superseded
the earlier draft run after the reports were linked. The completed run
identifies PR 32 and the exact revisions listed above.

| Job | Result |
| --- | --- |
| [Plan](https://github.com/FilSid/LeanGeometry/actions/runs/52109554174/job/161129246827) | Passed, including deployed selection, dependency checks and script tests |
| [Root](https://github.com/FilSid/LeanGeometry/actions/runs/52109554174/job/161129520696) | Passed, including primary verification and deployed axiom and replacement checks |
| [Required check](https://github.com/FilSid/LeanGeometry/actions/runs/52109554174/job/161166041637) | Passed using the base reader and ordered test merge |

After completion, both live PR reads, the fetched merge ref, its tree
and parents, the full body and all linked comments still matched.
The [official ZIP](https://github.com/FilSid/LeanGeometry/actions/runs/52109554174/artifacts/17981150351)
contains 109 files, 400,092 compressed bytes. Its SHA-256
`7ca691418b195e4c46c135ad13eafe23a20f859c253e340672077beace3cd0d0`
matches the API and upload log. The 108 report files and
[verification.md](2fa945ecedab6e4a574420e37979e1ae37291178/verification.md)
matched every expected byte. The public evidence tree confirmed all
nine linked package log blob IDs and lengths (3,564,811 bytes in total).
A separate reviewer also confirmed the saved snapshots and receipt.
Hosted engineering checks do not replace the mathematical judgments.

The independent cold comparison manifest SHA-256 is
`6843aba9782a070cdbc817ddf251b29d5ed0cc76167d93f74c51d4f18744371b`.
The private local archive `LeanGeometry-P8-5-evidence.zip` contains
4,273 files plus a verified manifest. Its SHA-256 is
`6b212600bc80a20864890901cbae3213ceee8376cc5fa0561ebf9b3cc7cc60d7`.
GitHub artifact retention is finite. The public record preserves the
receipt and report links separately. Keep the archive and any private
trial material outside the integration branch.

At the pre-merge handoff P8.5 development was complete and the
maintainer decision was pending. The [history and rollback record](https://github.com/FilSid/LeanGeometry/blob/2fa945ecedab6e4a574420e37979e1ae37291178/roadmap/p8-results.md#release-evidence-and-rollback)
applies to this proposal.

## Merge on main

At 15:07:23 UTC on 2026-12-27 the maintainer merged
[PR 32](https://github.com/FilSid/LeanGeometry/pull/32). GitHub and
the fetched main branch identify the same commit. The local main
branch fast-forwarded to that commit.

| Git object | Full ID |
| --- | --- |
| Merged main | `9e547bf38b6d9bc983cf9afde51b6927f2e76054` |
| Previous main, first parent | `a6d0c3930d7b0a6a75501775e6d28d19f2d80874` |
| Reviewed head, second parent | `2fa945ecedab6e4a574420e37979e1ae37291178` |
| Prior PR test merge, same ordered parents | `80352f11c5ddd28bc25b3d0dfc834798782ab7ad` |
| Tree shared by reviewed head and both merges | `928de1d5441ad69a698ba633cfafa6b046c22beb` |

The exact NUL-delimited Git name/status diff with rename detection
off agrees with the preflight. It has 28,135 additions, 449 deletions
and 133 modifications, 28,717 paths in total. The SHA-256 is
`ac1b64f896ab148f1bf50d9dc97aa41ad4ab19c337ec71cf92ed0482c8fb6653`.
The post-merge PR body and all 108 normalized reports matched the
previously sealed records and the official 109-file PR artifact.
The evidence branch manifest and all nine local P7-Final and P8
archive checksums were verified. Preserve the original identities.
The prior [official receipt](2fa945ecedab6e4a574420e37979e1ae37291178/verification.md)
covers the PR test merge.

### Policy loaded for the transition

The push planner [ran at the actual merged SHA](https://github.com/FilSid/LeanGeometry/actions/runs/52127641364/job/161186800744).
Its log records `a6d0c393` as the trusted predecessor. Reconstructing
the policy digest from those four source blobs gave
`5ffe037356fb26431bc96eb18a3b95f5cb7a8f3d06d20d6040e784da578389f6`,
exactly the logged value. The older selector emits no
`paper_retirement` output. The [merged worker](https://github.com/FilSid/LeanGeometry/blob/9e547bf38b6d9bc983cf9afde51b6927f2e76054/scripts/ci_project.sh)
requires the full migration checks when that signal is absent.
The previous policy runs the four replacement checks on the root
runner. The push event does not invoke the PR collector.

### Routine contribution after deployment

Two offline checks used the exact [merged base](https://github.com/FilSid/LeanGeometry/tree/9e547bf38b6d9bc983cf9afde51b6927f2e76054)
and a six-path mathematical contribution. One used the reviewed
fork head and the other a new direct child of main for policy testing
only. The local ordered merges produced the same tree. Both local
preflights and the deployed workflow selector required one root
runner with `paper_retirement=false`. With simulated successful job
inputs the base reader made two fixture PR reads, read no comments
and required no certificate. Its receipt preserves the obligation to
review the mathematics independently. It does not attest to a review.

All 11 negative collector cases failed without a receipt. These covered
head, base, merge, body, state, repository, branch, runner, build scope,
unavailable PR data and reversed parents. The aggregate step rejected
a failed plan and skipped or failed Lean verification. No hosted PR,
new Lean build or new review was performed for these simulations.

The policy digest was
`adf7cb8871c671bd4daf353d4bc248e6e4ed98e53b55822e296fdca6f94ab05f`.
The four deployed policy files, workflow, build scripts and independent
clients match the earlier [integrated trial](#p85-integrated-handoff).
That trial actually ran the strict checks, 13 routine probes and both
current axiom audits on its own merge. The old and new trial bases
differ in two Ilmanen proof files and three roadmap files. Keep the
integrated results tied to their original revision.

### Four retired projects

The [retirement registry](https://github.com/FilSid/LeanGeometry/blob/9e547bf38b6d9bc983cf9afde51b6927f2e76054/docs/package-retirements.json)
and Git objects agree. All four standalone Lake projects are inactive.
The two adapter directories are gone. The papers retain 22 historical
files including four unchanged audit tables. All 204 replacement tests
are imported. Each independent client is present.

| Former project | Successor | Mapped modules | Tests | Independent client |
| --- | --- | ---: | ---: | --- |
| compat/openga | external/openga | 10 | 1 | OpenGARetirement |
| compat/qin | external/differential-geometry | 120 | 1 | QinRetirement |
| papers/Tosatti-KAWA/QinBridge | LeanGeometry | 47 | 36 | KahlerIntegration |
| papers/Tosatti-KAWA | LeanGeometry | 187 | 166 | KahlerLecture |

A local fixture changed whitespace in a relocated Kähler module.
The deployed selector required the root for both PR and push. Neither
repeated the four transitions, separate 202 paper client runs or
historical table comparison. The two mathematical Kähler clients and
both adapter clients stay in the routine set. The current audits cover
the library including private declarations and all 1,571 maintained
external modules. With an unavailable push predecessor, the selector
requested the full comparison and all four replacement checks.

Removing any one of four replacement probes, dropping the integration
client, clearing the registry or restoring the parent Lake configuration
failed. Missing reports failed for vendor, mixed library and vendor,
and library with lock or upstream inventory edits. The two focused suites
passed 4 and 14 tests with one in common. Local retirement checks
intercepted the build and audit commands to verify dispatch only.

### Hosted main verification

[Lean CI 52127641364](https://github.com/FilSid/LeanGeometry/actions/runs/52127641364)
passed on the push to merged main, attempt 1, on 2026-12-27 UTC.
The run started at 15:07:37 and was marked successful by 17:03:31.
The [saved GitHub step results](9e547bf38b6d9bc983cf9afde51b6927f2e76054/main-push.json)
cover this push only.

| Job | UTC | Verified result |
| --- | --- | --- |
| [Plan](https://github.com/FilSid/LeanGeometry/actions/runs/52127641364/job/161186800744) | 15:07:40–15:08:28 | Passed. Lean 4.36.0, 15 locked packages, 17 source endpoints, 5 source maps, 1,571 maintained module records and both suites of 221 and 6 tests |
| [Root](https://github.com/FilSid/LeanGeometry/actions/runs/52127641364/job/161187135433) | 15:08:30–17:03:25 | Passed. Import boundaries, test registration, project verification, deployed axiom and replacement checks and final step all succeeded |
| [Check](https://github.com/FilSid/LeanGeometry/actions/runs/52127641364/job/161232908707) | 17:03:27–17:03:30 | Passed. The log records successful plan and Lean results for scope `["."]` |

The root verification step finished at 17:02:29. The subsequent
deployed check ran for 54 seconds. The [predecessor policy](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/scripts/ci_scope.py)
requires [build, tests, independent client and recursive audit](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/scripts/retirement.py)
for each replacement. This establishes coverage from the successful
steps and pinned code. The full root log could not be retrieved through
the connector or storage redirect. Individual lines and counts were
not recounted for this push. The earlier [cold build](#final-independent-cold-build)
has its own full log and detailed comparisons.

All four PR-only steps were skipped on push as specified by the
[workflow](https://github.com/FilSid/LeanGeometry/blob/9e547bf38b6d9bc983cf9afde51b6927f2e76054/.github/workflows/lean.yml).
The push had zero artifacts. The [official PR record](#official-merge-verification)
remains separate. A second reader checked the job identities, results,
source policy and evidence boundaries. The private post-merge supplement
contains 41 files and a verified manifest. Its ZIP SHA-256 is
`251dc656def645b26dc780291bd9183b71ca39769479a8fba8bf93cdc9ac4dc3`.
