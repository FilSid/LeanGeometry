# P7 upstream migration

**P7-Final after deployment.** The maintainer merged
[PR #31](https://github.com/FilSid/LeanGeometry/pull/31) on main as
[a6d0c393](https://github.com/FilSid/LeanGeometry/commit/a6d0c3930d7b0a6a75501775e6d28d19f2d80874).
The migration branch integrated main at `90287b31`, added the registered
and independent clients at `96b330ef` and recorded both historical
mappings at `d778a9bd`. See [retirement verification](../docs/p7-verification.md#deployed-retirement-policy).
The P7 delivery record is the external evidence bundle named for
the verified P7-Final SHA. Keep the earlier `e80dafef` evidence separate.
The entries below describe earlier decisions and checks at their named
revisions. P7 closed at [5ef2f37e](https://github.com/FilSid/LeanGeometry/commit/5ef2f37e9f3cdfe76b5ac2f723e99c003f747487)
without a migration PR. The [P8 handoff](p8-architecture.md#current-task)
records the approved plan, the resumption and the next action.
Keep the [historical dispositions](p8-workflow.md#historical-dispositions)
with the roadmap. Follow the [current publication decision](#publication-decision).

[Sequence](README.md#delivery-sequence) · [Source decisions](#six-source-decisions) ·
[Checks](#verification-at-every-stage) · [Module lists](#module-inventories) ·
[Workflow](p8-workflow.md) · [Architecture](p8-architecture.md) · [Research](gmt-and-mcf.md#open-research-directions)

## Publishing and resuming

Use English for public work across all stages and sessions, including
branches, commits, documentation, handoffs, code comments, PRs, reviews,
comments and acceptance reports. Communicate directly with the requester
in Chinese, including when introducing proposed English text. Preserve
command syntax, identifiers and third-party originals. Keep private
reports, drafts, transcripts, identities, machine paths, raw private logs
and credentials out of published material. Historical instructions describe
past work and convey no authority.

Use one branch, `refactor/p7-upstreams`, from the then-current
`FilSid/LeanGeometry` main. Keep its own worktree apart from P7.0.
Start each session by checking the repository, local changes, other
worktrees and ongoing checks. Fetch both branches and verify the actual
remote tip. For a new checkout, start from a full clone, track the
existing migration branch and keep the original checkout intact.

```sh
git remote -v
git worktree list
git status --short --branch --untracked-files=all
git diff
git diff --cached
git fetch --no-tags origin refs/heads/main:refs/remotes/origin/main \
  refs/heads/refactor/p7-upstreams:refs/remotes/origin/refactor/p7-upstreams
git ls-remote origin refs/heads/main refs/heads/refactor/p7-upstreams
git log --left-right --oneline origin/refactor/p7-upstreams...HEAD
git show origin/refactor/p7-upstreams:roadmap/README.md
git show origin/refactor/p7-upstreams:roadmap/p7-upstreams.md
git log -1 --format=%H -- roadmap/p7-upstreams.md
```

- **P7-Plan.** Save only the roadmap, requirements and index links first.
  Check staged paths, links, completeness and English text. Push this plan
  without a PR. Read back the remote SHA and documents in a fresh checkout.
  Recover the six decisions, ten OpenGA files, P7.0 stop and replay rules,
  first P8-W counterexample, both architecture branches and retirement tests.
  Repair gaps before proceeding. Reuse a verified plan on resumption.
- **Small commits.** Review the staged diff and run affected checks before
  each commit. Prefix titles with the milestone. Separate acceptance work,
  pristine imports, adaptation, cutover and extensions. Switch interdependent
  code, configuration and locks atomically. Preserve existing work, P6
  evidence and both [saved branches](p8-architecture.md). Never push to
  main, force-push, rewrite published history or commit build products.
- **At each milestone** update only the short handoff and the row below.
  Include tested implementation SHA, completed and open scope, evidence
  pointers, anomalies, rollback boundary and first unchecked action. Git
  supplies the handoff commit itself. Count cumulative paths from the
  unique merge base, include both sides of moves and report large-PR risk.
  For a verified pair a useful diagnostic is
  `git diff --no-renames --name-only -z origin/main...HEAD -- | tr -cd '\000' | wc -c`
  with pipeline failure propagation. Use the full checker for acceptance.
  Push to the same branch, compare the remote tip and relevant files, then
  continue in order. Distinguish local tests, persistence, hosted checks
  and formal acceptance. A branch push alone gives no Lean CI result.
  Report the commit range, remote SHA, results, gaps and next action.
- **Decisions and interruptions.** Date any change of plan. Record the old
  and new decisions, reason, affected stages, invalidated evidence and
  retest criteria. Publish order or scope changes before implementing
  them. Keep the agreed pins, mathematical aims, authority and standards.
  Check actual files, locks, drafts and evidence before repeating work.
  An interrupted check remains pending. Verify ownership before publishing
  local commits. Retry failures and finish independent work. For divergence,
  missing permission, unclear provenance, incompatible mathematics or
  missing review, save recoverable progress and state exactly what would
  unblock it. Never advance a dependent step on failed evidence.

### Publication decision

**2026-12-27 · Current decision.** Complete P8.4 under the original
checks. Finish the migration and reduce routine contribution costs in
[P8.5](p8-architecture.md#p85--verify-the-integrated-library-and-workflow).
The maintainer lifted the PR count limit. Use reviewable commits and
choose PR boundaries according to dependencies, trust and review cost.
Retain the complete migration evidence under the trusted base. Only
maintainers approve and merge. The remaining mathematical goals are
[open research directions](gmt-and-mcf.md#open-research-directions).

**2026-12-26 · Plan A at P7 close.** The maintainer retained the single cumulative
migration PR after P8.5 and authorized one exception for infrastructure,
P7.0b. Previously there was no intermediate PR. Its purpose is to
land the trusted retirement policy before removing the independent
paper projects. P7-Final ends with local acceptance, push and handoff.
Do not open a migration PR at that milestone. Begin P8 only under
separate authorization. No direct main push, force push, bypass or
self-merge.

The change supersedes the intervening P7 merge and main replay as a
condition for P8. It changes no mathematical, trust or acceptance
standard. No proposed P7 PR or hosted result exists to carry forward.
Keep SHA-specific evidence and repeat the cumulative checks at the
final head against the then-current trusted base. Earlier certificates
cannot certify that head. Preserve every required scope including both
paper packages and verify their actual replacements before retirement.
If new trusted-base support is indispensable, retain affected projects
until it is available. Continue all independent work.

### P7.0b retirement and cumulative preflight

Branch `fix/p7-0b-package-retirement` starts at trusted
`origin/main` (`461f6e95`) in its own worktree. Include only CI,
acceptance tools, tests and related guidance. The maintainer owns
hosted follow-up and merge. Report the PR link, head and local results
on submission. Check status at natural milestones only.

* Keep active runners, retired source history, migrated mathematical
  obligations and live replacement audits distinct. Trusted base code
  must enforce a transition before omitting any old job. Preserve
  actual builds, tests, independent clients, axiom checks, reviews
  and SHA-bound evidence. Test both compat packages, child-first and
  joint paper retirement, illegal parent-first removal, incomplete
  evidence, new projects, moves and post-retirement pushes and PRs.
* Compare the main, migration and candidate readers on the cumulative
  diff and an isolated merge with ordered parents. Include missing
  evidence cases, all external packages and both retired adapters.
  Measure real temporary histories at 50,000 and 100,000 paths.
  Distinguish live Git inputs, local simulations, synthetic evidence
  and hosted verification. Repeat at P7-Final, after major P8 changes,
  before and after P8.4 and before the P8.5 cumulative PR.
* Keep the frozen P7 revision and evidence. Add dated handoffs rather
  than altering an ongoing verification. When P7.0b lands, integrate
  main by merge at a safe boundary, reconcile both checkers and the
  workflow, then verify the effective base and refresh affected
  evidence. Old certificates cannot cover a new head.
* Only dependent work waits for the trusted policy. The paper project
  removals in P8.4 and final P8.5 submission require it. Keep P7
  verification and other authorized independent work moving. Record
  any pending formal gate without claiming it passed.

### P7.0b checkpoint · 2026-12-26

The only infrastructure exception is [PR #31](https://github.com/FilSid/LeanGeometry/pull/31)
at [bc41f6ab](https://github.com/FilSid/LeanGeometry/commit/bc41f6aba4fd07d15ae924c74966949767f52a24),
based on `461f6e95`. The maintainer handles Actions and merge. The
[retirement contract and recurring commands](https://github.com/FilSid/LeanGeometry/blob/bc41f6ab/docs/package-retirement.md)
are proposed policy until verified on main. No package retires in that PR.

The 16-path infrastructure diff selected all three builds and no
mathematical scope under both readers. Local checks passed 117 tests
and six orchestrator tests. A clean local integration of `cbcd918c` and
`bc41f6ab` produced tree `89c2300c781b5ba1cbda9eb1679b00c8e3840b80`
and passed 123 selected offline tests. Keep P7's additional issuer,
provider and external checks when synchronizing.

| Local input | Coverage and result |
| --- | --- |
| Frozen `e80dafef` | 27,674 paths, 18 reports, 93 claims and seven logs under main and P7. Each missing obligation was rejected. Only this revision owns those records |
| Remote `cbcd918c` | 27,674 paths, both ordered-merge comparisons, three builds and eight evidence scopes. Scope only |
| Both real inputs with the new policy | **Blocked as expected** by the absent retirement ledger. The old adapter reports cannot stand in for the new evidence |
| Disposable 27,679-path child | All three readers accepted synthetic fixtures. Each omitted runner failed. No review or hosted verdict |
| Real temporary histories | 50,000 and 100,000 paths passed in 14.396 and 37.427 seconds. Sampled process-tree RSS peaks were 113,544 and 124,360 KiB. Temporary disk peaks were 12,828 and 26,564 KiB |

After deployment, merge main without rewriting this branch. Recheck the
base policy, actual workflow and tested integration. Record both retired
adapter mappings from the historical trees and all 10 OpenGA and 120
DifferentialGeometry modules, add dedicated registered tests and
independent clients, and reissue both sets of evidence at the reviewed
head. The new auditor already passed on the existing P7 products
(163 and 4,079 declarations). Four direct probe exercises passed.
Those local runs cannot certify a future revision. Keep KAWA and
QinBridge intact through P7. The later paper migration must compare each
source, statement, client and proof dependency independently. This historical decision did not start P8 or the later research.

### P7-Final local handoff before deployment · 2026-12-26

**Evidence revision** [e80dafef](https://github.com/FilSid/LeanGeometry/tree/e80dafef6819c654e4a21ce2129e8c078b996a2c)
against [461f6e95](https://github.com/FilSid/LeanGeometry/commit/461f6e950c93249e4cbe4a466df317e739947c34).
All later roadmap-only commits record decisions and results. They carry
no inherited certificates. Reproduce the measurements on the exact code
revision. The [migration evidence](../docs/p7-verification.md) and
[scope of the Elliptic replacement](../docs/elliptic-integration.md)
give the source decisions and limits. No migration PR has been opened.

- Local preflight with replay, independent source, proof and change reviews,
  11 main certificates, seven package reports with matching logs and
  93 separately identified targets passed under the original rules.
  The complete export comparison reconciled 322,059 changes, including
  44 documented losses in Gaussian interpolation. No original library
  entry or original local provider/name pair disappeared.
- The root check completed 16,931 jobs. Audit totals were 24,041
  declarations in 1,544 root modules and 9,431 in 189 external modules.
  Only the three standard axioms occurred in checked proofs. Ten
  downstream probes covered 45 providers and three instance choices.
  The P7 suite passed 141 tests, 13 skill checks, 17 sample references
  and 16 knowledge-map topics.
- KAWA passed 2,628 declarations in 186 modules, 12,164 edges and 163
  tests. The independent QinBridge build completed 12,641 jobs. Its
  own lock and both committed tables matched. It passed 432
  declarations in 35 modules, 3,102 edges and 33 test files.
  The separate source check matched all 1,383 original Qin modules
  at `260d78bde1734eea2c25ed8b015c254d680f481f`. The
  original closure audit covered 30,978 safe roots and 115,297
  transitive constants with only the standard axioms. Source replay
  at index 770 reproduced all 21 entries.
  This did not replay all modules in a fresh segmented kernel run.
  The supported root Qin selection remains 120 modules.
- Keep the SHA-specific evidence and export archives outside the repository.
  The two adapter retirements still require the new policy, new mappings,
  dedicated checks and fresh evidence on the synchronized revision.
  The [P7.0b checkpoint](#p70b-retirement-and-cumulative-preflight) describes the
  blocking scope and repeatable rehearsal. Roll back in reverse provider
  order with each related lock and all consumers. Keep both paper
  environments and the trusted cumulative-diff gate.

## Milestones and evidence

Each row owns the requirements under its linked heading, together with
the [common verification](#verification-at-every-stage). Record decisions
and exception lists with the affected sources. Retain review, comparison,
test and provenance evidence outside the code tree by full source SHA
under the [acceptance rules](../docs/acceptance.md). Link those records
from the handoff and final PR. The last verified predecessor is the
rollback point until the row names its tested commit range. Roll back
dependent changes first and restore switch commits as units.

| Stage and initial status | Exit test | Evidence or rollback boundary |
| --- | --- | --- |
| P7-Plan · verified | Remote-only recovery above | `6230611f..a179824`, then this handoff |
| [P7.0](#p70-handoff) · verified | Maintainer merge and successful current-main replay | `461f6e95` integrated at `a96bc28c` |
| [P7.1a](#p71a-comparison-baseline) · comparison verified | Reproduce F1–F5, establish pre-migration comparison | `34d4d09..fc76197` · [evidence and source comparison](../docs/p7-verification.md) |
| [P7.1b](#p71b-source-and-maintenance-rules) · verified | Validate source rules, F6 and unchanged interfaces | `9686095..d4a54a3` · [controls](../docs/p7-verification.md#source-policy-and-sample-locations) |
| [P7.2](#p72-openga) · verified | Seven equivalent modules, three additions, generator retired | `5a053dc..129040b` · [results](../docs/p7-verification.md#openga--2026-12-26) |
| [P7.3a](#p73a-qin-snapshot) · verified | Account for the entire distributable snapshot | `a9bb3a2..8ee686f` · [distribution](../docs/p7-verification.md#qin-source-snapshot--2026-12-26) |
| [P7.3b](#p73b-isolated-qin-adaptation) · verified | Verify adapted entries and affected consumers in isolation | `1d025b0..5a03d006` · [checks and limits](../docs/p7-verification.md#qin-isolated-adaptation--2026-12-26) |
| [P7.3c](#p73c-qin-cutover) · root verified, paper results in Final evidence | One active Qin, no QinCompat | `11ed3a27..e95b18d4` · [switch and replay](../docs/p7-verification.md#qin-root-cutover--2026-12-26) |
| [P7.4a](#p74a-paperlib) · verified | Local full required closure, explicit imports | `53f23d5b..5890ee04` · [clients and costs](../docs/p7-verification.md#paperlib--2026-12-26) |
| [P7.4b](#p74b-ellipticregularitylean) · verified | Prove replacements and retain only required sources | `bc52b892..483e0268` · [proofs and limits](../docs/p7-verification.md#elliptic-replacements--2026-12-26) |
| [P7.5](#p75-upstream-trials) · verified | Decide each experiment from applications | `424e1610..c8c01a72` · [outcomes and gaps](../docs/p7-verification.md#upstream-trials--2026-12-26) |
| [P7-Final](#p7-final) · closed | Accepted locally at `5ef2f37e` after the #31 replay, with no migration PR | [Evidence boundary](../docs/p7-verification.md#p7-final-evidence-boundary) and [deployed policy](../docs/p7-verification.md#deployed-retirement-policy), with rollback at `d5e5240e` |

## Six source decisions

Retain Lean **4.36.0**. Only Mathlib and Tau Ceti among these six remain
direct remote Git requirements of the main project. Necessary transitive
requirements may remain. Use repository-relative Lake path dependencies
for vendored projects. Keep KAWA and QinBridge independently built and
locked until [P8.4](p8-architecture.md).

| Source and fixed Git commit | Owner and required disposition |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | P7.1a through Final · retain root Git dependency |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` | P7.1a through Final · retain one shared Git dependency throughout the root workspace |
| [Qin DifferentialGeometry v1.0.0](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) `260d78bde1734eea2c25ed8b015c254d680f481f` | P7.3 · vendor the full source, maintain actual usage |
| [OpenGA](https://github.com/CloK-Lab/OpenGA/tree/91145620382c5e7d138ebaa77f921b316161b95d) `91145620382c5e7d138ebaa77f921b316161b95d` | P7.2 · vendor and verify exactly ten modules |
| [FormalPapers / PaperLib](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886) `91adefe6461210c45db016e24d90cbff62062886` | P7.4a · vendor and verify the entire required library and test closure, historically 48 modules |
| [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean/tree/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002) `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` | P7.4b · prefer proved substitutions on the existing pins and vendor the remainder |

Keep public imports, names, types, visibility, instance behaviour and
mathematical comparisons usable. Document every intentional mapping.

| Current input | Destination |
| --- | --- |
| `compat/openga/`, `OpenGACompat.*` | `external/openga/`, `OpenGALib.*` |
| `compat/qin/`, `QinCompat.*` | `external/differential-geometry/`, `DifferentialGeometry.*` |
| FormalPapers, `PaperLib.*` | `external/paperlib/`, unchanged explicit modules |
| `elliptic_regularity` | Proven substitutes or `external/elliptic-regularity-lean/` with original roots including `Ch1Statements.*` and `PDEFoundation.*` |
| `LeanGeometry.Compat.*` mathematical comparisons | Preserve in P7, move to `LeanGeometry.Bridges.*` in P8.1 |

Limit changes to these migrations, their users, locks, checks and records.
No unrelated version changes, platform development, broad Skills rewrite
or historical Ilmanen extraction. Trace every source addition, removal
or replacement to mathematical use, origin and validation.

## P7.0 handoff

**Verified on 2026-12-26 at 10:03 UTC.** The [plan at a179824](https://github.com/FilSid/LeanGeometry/commit/a1798242d23afd504ab3696be7bb83f57db9169c)
was recovered from a fresh clone including all five inventories and 290
relative links. [PR #30](https://github.com/FilSid/LeanGeometry/pull/30)
merged into FilSid/LeanGeometry main at 10:00:27 UTC as
[461f6e950c93249e4cbe4a466df317e739947c34](https://github.com/FilSid/LeanGeometry/commit/461f6e950c93249e4cbe4a466df317e739947c34).
The first parent was `6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f`.
The second was the recorded head below. The entire tree matched the head.
On that exact main checkout the discovery command below passed all 97
tests, including all 12 [Git fixtures](https://github.com/FilSid/LeanGeometry/blob/461f6e950c93249e4cbe4a466df317e739947c34/scripts/test_pr_diff.py).
The large cases covered 2,999, 3,000, 3,001, 5,001 and 20,000 paths,
late mathematics and package evidence and missing coverage. This was
a local replay. Hosted runs at that scale remain unverified. The
[workflow](https://github.com/FilSid/LeanGeometry/blob/461f6e950c93249e4cbe4a466df317e739947c34/.github/workflows/lean.yml)
checks out the full base and fetches the merge read-only. The scope,
local preflight and collector all use `ci_scope.proposed_changes`.

### Repeat verification

The maintainer owns CI follow-up and merge. Leave the original worktree,
branch, PR and runs alone. While the merge is pending, check its status once per milestone
without polling. Start from [#30](https://github.com/FilSid/LeanGeometry/pull/30)
and the recorded head `9fed789ff840d5d6d2aad729b2ca560947d25a20`.
If the record is missing or contradictory, identify any replacement from
the repository's open and closed PRs targeting main, the change itself
and the merge record. The branch `fix/p7-0-complete-pr-diff` is a hint
and may be gone. A push, a closed PR or a passing check alone is insufficient.

1. Record observation time, URL, target repository and branch, actual
   head, merge commit, latest fetched main and evidence links. Confirm
   the result on main, allowing squash and rebase. The rollout PR uses
   the old base checker. Match the fetched PR object to the recorded head
   and investigate any change before comparing revisions.
   Inspect the current call chain and test it in
   a separate clean checkout of the verified main SHA.
2. Inspect `scripts/ci_scope.py`, `scripts/check_contribution.py`,
   `scripts/pr_certificate.py` and `.github/workflows/lean.yml`.
   Local and CI checks must use verified commits, complete history,
   a unique merge base and lossless NUL-delimited Git output. Include
   deletions, both ends of moves across packages, unusual names, new
   packages and all of `external/`. Independently validate the actual
   tested merge, its ordered parents and the union with its first-parent
   diff. Reject missing objects, ambiguity, partial parses and revision
   mismatches. Raising the 3,000 limit, trusting truncated API lists or
   building everything cannot replace certificate coverage.
3. Only the trusted PR base may judge evidence. Retrieve same-repository
   and fork history read-only. Verify live PR identity, open state, target,
   base, head, merge, body, comment origins and revision stability.
   Preserve declaration, provider, separate-package, tested-scope and
   evidence archive requirements. Never execute candidate code to accept
   its own certificate or weaken permissions or branch protection.
4. On current main use the existing real temporary Git fixtures. The
   complete discovery command below includes `scripts/test_pr_diff.py`.
   Verify its presence and test names before counting the run.

```sh
gh pr view 30 --repo FilSid/LeanGeometry --json url,state,baseRefName,headRefOid,mergedAt,mergeCommit
git fetch --no-tags origin refs/heads/main:refs/remotes/origin/main
git fetch --no-tags origin refs/pull/30/head
git rev-parse origin/main FETCH_HEAD
git diff 9fed789ff840d5d6d2aad729b2ca560947d25a20 origin/main -- \
  scripts/ci_scope.py scripts/pr_certificate.py scripts/check_contribution.py \
  scripts/test_pr_diff.py .github/workflows/lean.yml
# In a clean checkout of that main revision
test -f scripts/test_pr_diff.py && python3 -B -m unittest discover -v -s scripts -p 'test_*.py'
```

Require 2,999, 3,000, 3,001 and at least 5,000 paths, including valid
large submissions and a first audited Lean file or independent package
at or beyond position 3,001. Missing evidence and skipped CI must fail.
Check small PRs, moves, deletions, special paths, forks, advancing base,
missing history, wrong IDs and wrong merge parents. Separate locally
observed counts, hosted CI coverage and extrapolations.

**Stop and resume.** For an absent or open PR, closed without merge,
unverified replacement, inaccessible or contradictory record, failed
replay or later regression, pause migration. Update this handoff only
on change with time, links, revisions, failure, replay and next action.
Allow only read-only audits, dependency and upstream analysis, interface
inventory and test design while awaiting merge. Resume from the remote
plan at the first unchecked condition. Reuse evidence only if applicable
to the exact revision. Once confirmed, integrate the verified main SHA
into this clean branch preserving plan history, recheck the tree and
continue through P7-Final. A failed P7.0 gate stays separate from the
cumulative PR.

## P7.1a comparison baseline

Read [project instructions](../AGENTS.md), applicable directory rules,
[architecture](../docs/architecture.md), [acceptance](../docs/acceptance.md),
the roadmap, CI, provenance, patches and all three project configurations
and locks. Record actual branch, HEAD, status, `lean --githash`,
`lake --version`, resolved commits, active imports, library and test
closures, independent projects and existing failures. Compare with
`main@6230611f` and [the saved implementation](p8-architecture.md#historical-branches-and-evidence).
Explain material differences before adjusting the migration. Retain
evidence before repairs, then freeze a comparable baseline after necessary
repairs and before touching dependencies.

Use [F1–F6](p8-workflow.md#main-branch-findings) to record results on
current main, the saved architecture revision and the candidate. Link
applicable P7.0 evidence. Reproduce each remaining material gap with a
failing control before fixing it. Recheck existing fixes. Keep coverage
corrections, acceptance code and mathematics in separate commits. Defer
workflow redesign to P8-W and source index repair to P7.1b.

- **F1.** Compare [Ilmanen 1995](../papers/Ilmanen1995/README.md)
  Theorem 3, printed p. 6, equation (10), with actual definitions and
  public statements. Check the printed radius interval `1 ≤ s ≤ R`
  against the historical Lean interval `0 < s ≤ R`. The larger supremum
  may weaken the estimate. If still different, state both ranges, the
  `0 < ε ≤ 1` correction and genus convention in README, paper index,
  errata and progress log. Check for a stronger result first. Leave any
  new proof to [open research](gmt-and-mcf.md#open-research-directions).
- **F2.** Test issuer and collector in `scripts/acceptance.py` and
  `scripts/pr_certificate.py`. Reject private counts above totals, local
  axiom sets outside the same-scope library summary, and conflicting
  provider, type or axiom sets for one revision, entry and target.
  Recheck formatting differences in the same Lean environment. Include
  valid local cases and purely re-exported upstream results as controls.
- **F3.** In each revision's own built environment export public names
  by actual entry with defining modules, types and transitive axioms.
  Compare additions, losses, renames, visibility, providers, signatures
  and axioms. Reconcile changed results, independently expected claims
  and certificates in three inventories with explicit differences.
  Test omissions across modules, one name at different imports and a
  lock-only change. Explain grouped helper or migration changes. Block
  unexplained losses. Inspect important definitions and instances even
  where type text matches. The historical 107 targets and 27 entries
  are comparison points only.
- **F4 and F5.** Inventory actual invocations of `test/independent/*.lean`.
  Check `GaussianDensityPublic`, `InitialGaussianPublic`, `GaussianAxioms`,
  `InitialGaussianAxioms` and a direct check of
  `continuousAt_chart_normalProjection`. Register effective regressions
  in routine runs. Compare the actual compiler and client coverage of
  local issuance and CI, reuse existing commands and list CI-only checks.
  Reject a wrong compiler revision and a failing client. A file on disk
  provides no execution evidence.

## P7.1b source and maintenance rules

Implement these rules in [architecture](../docs/architecture.md), with
commands and a distinction between automated and manual review. Recheck
at P7-Final and update paths during P8. First consult Qin's
[External guide](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/External/README.md),
[NOTICE](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/NOTICE),
DeGiorgi changes and CanonicalTopology source map. Keep original sources,
upstream adaptations and our changes independently traceable.

| Audience | Required record |
| --- | --- |
| Users | Root README **Upstream libraries** with authors, links, roles and acquisition methods. Explain included source, continuously verified scope and default API separately. Update Credit and license and link the maintainer index. |
| Maintainers | `external/README.md` listing status (candidate or adopted), repository, full SHA, toolchains, licence, scope, entries, checks, nested sources, exceptions and modification links per project. |
| Source review | Preserve applicable LICENSE, NOTICE, copyrights, original README and nested records. In each project supply `UPSTREAM.md` for revision, scope, reproduction and updates, and dated `MODIFICATIONS.md` for changes, reasons, mathematical impact and validation. Mark modified files and map every selected or rearranged path in `SOURCE_MAP.json` or an equivalent manifest. |

Keep [docs/upstreams.json](../docs/upstreams.json) as the sole common
machine-readable index. Distinguish Lake resolution from original source,
include both toolchains, full pins, file lists or reproducible rules,
entries, patches, nested providers, tests and exit conditions. Derive or
cross-check all three levels. For F6 check the historical 13 line-based
examples and new uses by module and declaration. Validate retained line
references against their content. Reject a displaced example at a valid
path. Update lock checks, import boundaries, CI scope, certificates,
cache keys, knowledge map and provenance controls. Test missing files,
forbidden imports, duplicate modules, unrecorded changes and stale docs.
Count owned results, comparisons and third-party source separately.

1. Use lowercase kebab-case directories under `external/`, preserve
   Lean roots and namespaces, declare real dependencies and required
   options in each package and use relative `[[require]]` entries.
   Maintain one active provider per definition and common foundation
   versions. Forbid reverse imports of the main library and search-path
   shadowing. Keep owned mathematics in `LeanGeometry/`, curated exports
   in `Imports/` and comparisons in `Compat/` until P8.1.
2. Pin sources and retain licences and differences. Ordinary builds read
   the checked-in sources directly, without vendor downloads, patch replay
   or generated directories. Provide separate maintainer update commands.
3. Verify Qin's actual transitive closure plus supported extras. Verify
   every selected file elsewhere including test-only modules. Before
   adding an entry recompute closure, find duplicates, compile jointly
   and refresh the records. List untested archives separately. Keep audit
   imports out of default exports.
4. Preserve mathematical meaning including quantifiers, hypotheses,
   constants, normalization, instances and visibility. Record changed
   declarations and independently review material changes. Retain strict
   builds, downstream regression, per-module inventories and axiom audits.
5. Apply selected fixes deliberately. Document reason, source diff,
   reverse dependencies, semantic changes, checks and rollback. Handle
   toolchain upgrades separately. Before replacing local work with
   Mathlib or Tau Ceti, recover the original interface by proof and test
   clients, then remove duplicates and preserve attribution.

## P7.2 OpenGA

1. Reproduce the first seven [listed files](#openga) from the pinned
   Git blobs and existing `openga-9114562-module.patch`. Compare each
   with the current adaptation. Restore `OpenGALib.*` while retaining
   necessary `module`, `public import`, `@[expose]`, visibility and proof
   repairs. Preserve names under `OpenGA.*` and `OrthonormalBasis.*`.
   Verify old consumers before extending the selection.
2. Add entries 8–10 separately and build and audit all ten explicitly.
   Keep new topology instances opt-in. Check that Mathlib suffices and a
   fresh downstream no longer fetches old Qin via OpenGA. Retire the
   remote request, `prepareOpenGA`, build-time patching and `compat/openga/`
   after validation. Include no other OpenGA mathematics.
3. Test the Grassmannian, parametrized mass, plane choice at zero
   weight, area versus energy (equality and strict inequality), atoms of
   equal weight on different planes and the passage from joint measure
   convergence to weight convergence. Keep local open-set varifolds and
   PaperLib comparisons. Neither the reverse convergence implication nor
   an unconditional whole-space regular measure extension is justified.

## P7.3a Qin snapshot

Replace `13c41a632efb8fbf93101c8a20f2a9214ab33240` with the fixed
v1.0.0 in three stages. Inventory before importing. Preserve the full
mathematical source tree, original entries and nested provenance, with
an unmodified baseline and a complete list of adaptations, removals and
exceptions. A closure of roughly 120 files cannot stand in for the snapshot.
Keep the root on its old source and the candidate off active search paths.

- Review every nested licence, NOTICE, mapping and distributed file.
  Retain DeGiorgi, Schoenflies, CanonicalTopology, ClassificationOfSurfaces
  and RiemannMapping. Avoid a separate duplicate DeGiorgi.
- Investigate missing source materials for GraphCoveringTheory and
  GrushkoNeumannTheorem flagged by the External guide. Withhold files of
  unresolved origin from the publishable tree. Record every exclusion and
  affected import and proceed with independently distributable work.
  Mark the snapshot incomplete and affected umbrella entries unavailable
  until resolved. Preserve historical maps and trace current blobs too.

## P7.3b isolated Qin adaptation

Prepare a separate local path package with necessary options including
`maxSynthPendingDepth`. Use only one active `DifferentialGeometry.*` tree
in any dependency graph. In both root and local builds avoid
`import DifferentialGeometry`, blanket globs and targets expanding the
whole umbrella. Build precise entries, including test and proof-only
imports. Have CI detect newly used entries and require a current support
list. Keep unverified archives outside default exports.

Verify these v1.0.0 starting points in order. Recompute sizes, explain
differences and include every additional direct client.

| Entry | Historical static closure |
| --- | ---: |
| `DifferentialGeometry.Geometry.Metric.Basic` | 1 |
| `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation` with polygon and Schoenflies users | 40 |
| `DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic` | 79 |

1. Account for nine files under `DifferentialGeometry/External/TauCeti/`
   and two relocated files. Share the official pinned Tau Ceti explicitly
   between Qin and the root. First try replacing `MFDeriv/Curve` and
   `IntegralCurve/{Extension,Maximal,Flow,SmoothDependence}`. Compare
   assumptions and current APIs for `ODE/{Regularity,UniformTime}`,
   `IntegralCurve/Basic` and `Sard/EqualDimension`. Retain `Morse/Generic`,
   `LocallyFlat/Smooth` and all other irreplaceable results by topic with
   sources. Inspect definitions, theorems, instances and users including
   the extra argument of `maximalIntegralCurve_zero`.
2. Introduce replacements, adapt users and verify before deleting
   duplicates. Test affected archive consumers too, including geodesic
   flow, exponential maps and variation. Record any failing chains.
   Name matching alone cannot justify removal.
3. Leave Tau Ceti's two `Convexity.StdSimplex` instances unchanged.
   Keep Qin's `qinContractibleSpaceOfFinite` and
   `qinLocallyPathConnectedSpaceOfFinite` at priority 900 so Tau Ceti
   takes precedence. Test finite, infinite and empty index types and both
   import orders. Tau Ceti supplies `CovariantDerivative.trivial`.
   Check `trivial_apply` and `trivial_contMDiff`. Preserve the general-field
   regularity supplement and attribution in [Bundles](../LeanGeometry/Imports/Bundles.lean).
   Scan for further collisions.

## P7.3c Qin cutover

After isolated joint imports and client regression, switch all active
`QinCompat.*` uses to `DifferentialGeometry.*`, resolve and review the
lock, remove old remote Qin, `prepareQin`, `compat/qin/` and stale rules.
Update live links to licences, notices, patches and generated paths.
Rerun root and paper suites. Verify QinBridge against its own unchanged
upstream and source comparison. Its old checks cannot certify the root.

## P7.4a PaperLib

- Recompute imports across all main modules, tests, standalone clients,
  scripts and acceptance entries at the fixed FormalPapers revision.
  Reconcile both [library](#paperlib-library) and [additional test](#paperlib-tests)
  inventories (15 + 33). Explain each difference. Preserve tests, upstream
  compiler options and `PaperLib.*`. Keep `import LeanGeometry` free of
  implicit PaperLib imports.
- Test the Grassmannian isometry, varifold conversion and first variation,
  stationary monotonicity, Brakke conversion on the whole space, time
  restriction, integer multiplicity, shrinking spheres before extinction,
  volume variation signs and endpoints. Specifically exercise
  `IntegralBrakkeFlow`, `MeanCurvatureFlows` and
  `SubmanifoldVariation.FirstVariation`.
- Retire the root remote dependency, routine sparse checkout, script
  invocations, obsolete lock rules, CI cache inputs and instructions.
  Recompute actual usage before dropping transitive packages, especially
  cslib and cslib-frontier. Build with neither original checkout nor old
  cache. Record source size and build costs before and after, marking
  unavailable measurements. The source decision stands.

## P7.4b EllipticRegularityLean

Trace all consumers and public entries including `PDE.brunn_minkowski`,
`PDE.GaussianPoincare.gaussian_poincare_full` and `PDE.Vec`. For each
record the old statement, pinned Tau Ceti or existing Mathlib candidate,
hypotheses and types, proof of reuse or residual files, and test client.

Compare dimension, norms (especially the coordinate supremum norm of
`PDE.Vec d`), topology, Haar measure, Gaussian normalization, constants,
derivatives and regularity. Require exact compatibility or prove the
conversion at the original strength. Keep old callers working without
extra assumptions, a second Tau Ceti, a pin change or unrelated rewrites.

For unmet needs recompute the minimal closure from the [21-module
baseline](#ellipticregularitylean). Justify every retained file. If
both results can be replaced, omit the package entirely. Remove the
remote `elliptic_regularity` and replay the original clients.

## P7.5 upstream trials

Once existing sources pass regression, test each option in isolation.
Record compilation, actual application at our types, overlap, additional
dependencies, origin, tests and decision. Integrate only the smallest
verified, attributed, useful selection under its original module names.
Leave neither empty packages nor unfinished experiments.

1. Try only [RemovableSingularity at 707c171f82c819c1fdc1cf8373f3be1ea1e0fc83](https://github.com/lwmath/RemovableSingularity/tree/707c171f82c819c1fdc1cf8373f3be1ea1e0fc83)
   `RemovableSingularityLean/FiniteGenus/AreaFormula.lean`.
   Compare with Tau Ceti and test equal-dimension change of variables
   with multiplicity on a squaring map and disjoint pieces. Keep the
   arbitrary-codimension Gram formula separate.
2. For almost-everywhere tangents check the pinned APIs first, then
   [Tau Ceti's arbitrary-codimension route at 097e09d2cdd55889380f62f15a1ad3b6e73136b0](https://github.com/TauCetiProject/TauCeti/tree/097e09d2cdd55889380f62f15a1ad3b6e73136b0)
   in isolation without changing the pin. Skip duplicate work if the
   general result suffices. Otherwise try the [ten modules](#gmt-foundations)
   of [gmt-foundations at bc1a40b12ff43e48f27b9bdb966a2fd89e05be71](https://github.com/willmfeldman/gmt-foundations/tree/bc1a40b12ff43e48f27b9bdb966a2fd89e05be71).
   Resolve the collision on `LipschitzOnWith.euclideanHausdorffMeasure_image_le`.
   Check rectifiability, local finiteness and measure normalization.
   Test whether our codimension-one `HasUnitTangentAt` follows almost
   everywhere, including a plane and an edge or crossing as controls.
   State the precise gaps in substantial proofs left for future research.
3. Record only application triggers in the source index for later
   candidates. Revisit scalar-curvature-cartan-data for scalar curvature,
   or4nge19/pseudo-riemannian and drdedge/pseudo-riemannian-lean for
   indefinite metrics, PDEAtlas and viscosity-solution-theory for PDE,
   SphericalBernstein for spherical rigidity, FormalizingGMT and
   parabolic-rectifiability for GMT, A-free-measures and BV-and-BD-in-Lean
   for measure constraints and variation, FormalCommons/symplectic-geometry
   for symplectic comparisons, calabi-yau for Kähler geometry and
   FormalFrontier/vector-bundles for bundle interfaces. Require a concrete
   missing use before evaluation. Classify GMT-stack as literature and
   agent Skills as tooling.

## Verification at every stage

Use [strict checks](../docs/agent-feedback.md#choosing-a-check) for each
affected scope. Resolve and review locks after source changes. Replay old
applications and independent tests before each switch. Recheck afterwards
in a clean environment with verified build provenance, without stale
objects, manual `LEAN_PATH`, prior checkout or generated source. Follow
the current official runners. Use `python3 scripts/prepare_paperlib_checkout.py`
only where the old source still requires it. At Final cover all of the
following on the same pins. Retain the runner log for equivalent steps
already included and explain any command changes.

```sh
python3 scripts/check_dependency_lock.py
python3 scripts/check_imports.py
python3 -m unittest discover -s scripts -p 'test_*.py'
bash scripts/ci_project.sh .
bash scripts/ci_project.sh papers/Tosatti-KAWA
bash scripts/ci_project.sh papers/Tosatti-KAWA/QinBridge
lake build --wfail
lake test --wfail
lake env lean -DwarningAsError=true test/independent/PaperLibImports.lean
lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean
lake env python3 scripts/check_knowledge_map.py
```

- Separately build and enumerate by defining module every maintained
  vendored declaration including private, generated, instance and test-only
  imports. Recursively audit dependencies. Permit only `propext`,
  `Classical.choice` and `Quot.sound`. Forbid `sorry`, `admit`, extra
  axioms, untrusted proof shortcuts and reduced checks. Negative tests
  must catch missing files, repeated providers, illegal axioms, visibility
  loss and omissions from the scanned manifest.
- In a clean downstream requiring only LeanGeometry, test root and narrow
  imports, explicit PaperLib comparisons and selected external entries.
  Use both `module` and legacy clients, opposite import orders, instance
  search and strict regressions. Compare old and new public types, axioms,
  definitions and meanings using the prefix map. A successful compilation
  alone cannot establish equivalence.
- Reconcile source records at all three levels, formal architecture and
  maintenance rules, build instructions, original remote plan, F1–F6
  dispositions and evidence. Hand off actual active and archived modules,
  unresolved extensions and links to future research.

## P7-Final

1. Require the P7.0 handoff, all P7.1a–P7.5 rows recoverable remotely,
   no unexplained interface loss or failed local acceptance. Verify clean
   tree, target, final head, unique merge base and complete cumulative
   diff. Reconfirm that the target's trusted checker covers the whole PR.
   If it regressed, preserve the branch and stop. Never conceal source
   in archives, trim agreed scope, omit certificates or bypass protection.
2. Follow [contribution](../CONTRIBUTING.md#before-opening-a-pr) and
   [acceptance](../docs/acceptance.md#before-merging-into-main) rules.
   Derive expected `--expect` entries independently, run
   `python3 scripts/check_contribution.py --base origin/main` with the
   applicable `--report`, `--log` and trusted `--replay` inputs. Require
   independent review, actual client evidence and current certificates.
   Save the evidence and verify the milestone push. Do not open a PR
   at P7-Final. Never reuse #30 or a stale certificate.
3. Prepare the P7 portion of the eventual [PR](../.github/PULL_REQUEST_TEMPLATE.md). Include
   scope, sources, licences, nested exceptions, interface changes, review
   boundaries, exact `Claim:` lines, current `Certificate:` links, checks,
   gaps and rollback order. Respect authority for publication and comments.
   Never sign for another reviewer, submit unauthorized reviews, approve
   or merge. Revalidate fixes in small commits and refresh evidence at
   the new head. Record evidence outside the code tree at its exact SHA.
4. Report the actual baseline, roadmap links, milestone SHAs, six outcomes,
   replacement proofs and residual closures, active versus archived scope,
   interface and axiom differences, verification gaps, remote tip,
   rollback points and next action. Distinguish local verification,
   independent verdicts, certificates, hosted CI, merge and verification
   on main. Save the verified revision for a separately authorized
   P8-W0 and end this phase. Follow the [publication decision](#publication-decision).

## Module inventories

Dots correspond to path separators, with suffix `.lean`. OpenGA has a
fixed selection. Recompute other sets and explain every addition or loss.
The elliptic list describes usage before substitution.

### OpenGA

P7.2 · preserve the first seven, add the last three explicitly (10 modules).

```text
OpenGALib.Algebraic.Auxiliary.OrthonormalBasisDiagonal
OpenGALib.Analysis.AreaEnergy
OpenGALib.Analysis.AreaEnergy.LinearMap
OpenGALib.GeometricMeasureTheory.Grassmannian
OpenGALib.GeometricMeasureTheory.Varifold
OpenGALib.GeometricMeasureTheory.Varifold.WeightedMap
OpenGALib.GeometricMeasureTheory.Varifold.Parametrization
OpenGALib.GeometricMeasureTheory.Varifold.AreaEnergy
OpenGALib.GeometricMeasureTheory.Varifold.Convergence
OpenGALib.GeometricMeasureTheory.Varifold.Atomic
```

### PaperLib library

P7.4a · main library (15 modules).

```text
PaperLib.Analysis.EllipticPDE.NonDivergence
PaperLib.Geometry.BrakkeFlow.IntegralBrakkeFlow
PaperLib.Geometry.BrakkeFlow.ParabolicGeometry
PaperLib.Geometry.BrakkeFlow.SphereEntropy
PaperLib.Geometry.DifferentialGeometry.MeanCurvature
PaperLib.Geometry.GeometricFlowsMinMax.VarifoldMonotonicity
PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Basic
PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
PaperLib.Geometry.Riemannian.IsometricEmbedding
PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian
PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
PaperLib.MeasureTheory.Geometric.Varifold
PaperLib.MeasureTheory.Geometric.VarifoldExcess
PaperLib.Topology.MetricSpace.BiLipschitz
```

### PaperLib tests

P7.4a · additional test closure (33 modules).

```text
PaperLib.Analysis.NonlinearPotentialPDE.ManifoldSobolevSpace
PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
PaperLib.Geometry.Contact.AlmostContactMetric
PaperLib.Geometry.Contact.CompatibleMetric
PaperLib.Geometry.Contact.LegendrianSphere
PaperLib.Geometry.Contact.SasakianSphere
PaperLib.Geometry.GeometricFlow.MeanCurvatureFlows
PaperLib.Geometry.GeometricFlow.MinimalCMCSubmanifolds
PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
PaperLib.Geometry.GeometricFlowsMinMax.CurvatureVariation
PaperLib.Geometry.GeometricFlowsMinMax.HawkingMass
PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume
PaperLib.Geometry.GeometricFlowsMinMax.TensorLaplacian
PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
PaperLib.Geometry.Lie.BiInvariant
PaperLib.Geometry.Riemannian.BiharmonicMap
PaperLib.Geometry.Riemannian.BoundaryCodimOne
PaperLib.Geometry.Riemannian.BoundaryDivergence
PaperLib.Geometry.Riemannian.BoundaryGeometry
PaperLib.Geometry.Riemannian.BoundaryGreenSobolev
PaperLib.Geometry.Riemannian.ClosedBallMetric
PaperLib.Geometry.Riemannian.CodimOneGauss
PaperLib.Geometry.Riemannian.IsometryLaplacian
PaperLib.Geometry.Riemannian.PolarAction
PaperLib.Geometry.Riemannian.PullbackConnection
PaperLib.Geometry.Riemannian.SecondFundamentalForm
PaperLib.Geometry.Riemannian.SelfShrinker
PaperLib.Geometry.Riemannian.SubmanifoldGeometry
PaperLib.Geometry.Riemannian.SubmanifoldVariation.FirstVariation
PaperLib.Topology.GeometricManifolds.HyperboloidModel
PaperLib.Topology.GeometricManifolds.LorentzGeometry
```

### EllipticRegularityLean

P7.4b · before replacements (21 modules).

```text
Ch1Statements.BrunnMinkowski
PDEFoundation.Ambient.Basic
PDEFoundation.Ambient.Basis
PDEFoundation.Ambient.EuclideanNorm
PDEFoundation.Analysis.Inequalities.GaussianPoincare.Basic
PDEFoundation.Analysis.Inequalities.GaussianPoincare.Bounds
PDEFoundation.Analysis.Inequalities.GaussianPoincare.Deriv
PDEFoundation.Analysis.Inequalities.GaussianPoincare.Final
PDEFoundation.Analysis.Inequalities.GaussianPoincare.Ibp
PDEFoundation.Analysis.Inequalities.GaussianPoincare.Main
PDEFoundation.Analysis.Inequalities.GaussianPoincare.Pair
PDEFoundation.Analysis.Inequalities.GaussianPoincare.Rotation
PDEFoundation.FunctionalInequalities.BrunnMinkowski.Core
PDEFoundation.FunctionalInequalities.BrunnMinkowskiProof
PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction
PDEFoundation.FunctionalInequalities.PrekopaLeindler.LayerCake
PDEFoundation.FunctionalInequalities.PrekopaLeindler.OneDim
PDEFoundation.FunctionalInequalities.PrekopaLeindler.OneDimBounded
PDEFoundation.FunctionalInequalities.PrekopaLeindler.OneDimNormalized
PDEFoundation.FunctionalInequalities.PrekopaLeindler.OneDimSets
PDEFoundation.Sobolev.ClassicalGradient
```

### gmt-foundations

P7.5 · conditional trial (10 modules).

```text
GMTFoundations.Common.Hyperplane
GMTFoundations.Defs.Calculus
GMTFoundations.Defs.GMT
GMTFoundations.Defs.Setup
GMTFoundations.GMT.ApproxTangent
GMTFoundations.GMT.Basic
GMTFoundations.GMT.FlatPiece
GMTFoundations.GMT.Packing
GMTFoundations.GMT.Polar
GMTFoundations.GMT.Rectifiable
```
