# P7 migration evidence

## Comparison baseline · 2026-12-26

Start at [main](https://github.com/FilSid/LeanGeometry/tree/461f6e950c93249e4cbe4a466df317e739947c34)
and the [checker replay](../roadmap/p7-upstreams.md#p70-handoff).
The nine paths changed since `6230611f` concern acceptance and CI.
All Lean sources, locks and package recipes were unchanged. The saved
[architecture branch](https://github.com/FilSid/LeanGeometry/tree/61a81860f80d983dfd59dd83dbf190501ea47804)
has the same pins and different exports, with 1,547 library files including
the root. Keep its reviews separate. Its duplicate-claim check and cache
provenance work do not fix F1–F6. Do not reuse its compiled library.

Lean **4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Lake
**5.0.0-src+611c117**. The root resolved 16 matching Git commits and
two local generators. [Source records at baseline](https://github.com/FilSid/LeanGeometry/blob/461f6e950c93249e4cbe4a466df317e739947c34/docs/upstreams.json)
give the pins. SHA-256 of the three original manifests follows.

| Project | Lock digest |
| --- | --- |
| Root | `70a3820751ad80f9f5aa3148db9b76b2f615098fc5732ce99590e5093887f024` |
| KAWA | `22e948edcfd4dc3de3717816c2c69d4ca95e57a446a5dd2777f5737e5d78f128` |
| QinBridge | `a1c0b973adf064da32d3f0a868ad030a69b1cb851601771914016414e5ceda3f` |

Lean header traversal through the generated sources and the pinned
PaperLib and elliptic blobs gave the following **static** closure counts.
The original seven OpenGA files also reproduced byte for byte from
the pinned Git blobs and patch. Neither paper imports the root.

| Inputs | Local library | QinCompat | OpenGACompat | PaperLib | Elliptic |
| --- | ---: | ---: | ---: | ---: | ---: |
| LeanGeometry | 1,510 | 119 | 7 | 0 | 21 |
| All library files | 1,538 | 119 | 7 | 15 | 21 |
| 127 test modules | 1,537 | 119 | 7 | 48 | 21 |
| 10 independent files and Starter | 1,513 | 119 | 7 | 48 | 21 |

### Controls and repairs

The findings apply to main and the saved revision unless qualified.
See [the workflow matrix](../roadmap/p8-workflow.md#main-branch-findings).

* **F1.** The previous coverage summary omitted the effect of changing
  the radius set. Inspection found positive-radius control in both
  formulations. [Errata](../ERRATA.md) and [the paper entry](../papers/Ilmanen1995/README.md)
  now separate this from the epsilon correction and capped genus.
  Direct inspection of the 37-page *Preliminary Version*, printed p. 6,
  confirms the closed interval `[1,R]` under the supremum in the
  definition of D′ after (10), the printed condition ε > 0 and capping
  boundary circles by disks. The formal ratio ranges over `(0,R]`.
  With R > 1 and ε > 0 its coefficient is positive, so enlarging the
  supremum can weaken the conclusion. The formal proof takes ε ≤ 1
  and extends capped Euler genus by compact subsurfaces. The component
  term counts components meeting the unit ball in both versions.
  The checked PDF has SHA-256
  `f9da2d391772579285b1f92db1a5a1fdd5956ac50c2f503351cf0f412683bffc`.
  No stronger proof is claimed.
* **F2.** Before repair nine negative assertions failed across issuer
  and collector tests. The old parsers accepted impossible counts, local
  axiom sets exceeding the audit and contradictory types or axioms.
  Conflicting providers already failed. [Consistency checks](../scripts/acceptance.py)
  now keep valid upstream reuse separate from local coverage.
* **F3.** Two changed modules with one reported result could pass the
  path check, as could a lock change without mathematical claims. Compare
  actual visible names through every import with independent claims and
  reports using [the interface tool](public-interface.md).
  At `283f8c314536f1800b88b649ae8fea4cb876c6b4` the exported payload
  matched main byte for byte after removing revision metadata. Both
  exports contained 1,538 entries, 7,172 modules and 425,113 declaration
  records. This stage changes no library claims or providers.
* **F4 and F5.** Six failing assertions exposed gaps in runner coverage.
  CI named six of ten independent files. Issuance ran only the library
  audit among those ten and missed the compiler check. Both now verify
  the compiler and invoke all ten, including 57 and 28 named Gaussian
  outputs and the projection continuity check. See [CI differences](acceptance.md#build-provenance).
* **F6.** All thirteen live references had moved. Resolve them at
  P7.1b, retaining historical examples with their old revisions.

### Build limits

An initial warm check found five stale build targets. Replacing the
outputs with the matching pre-migration snapshot made
`lake --no-cache build --no-build --wfail @ @/LeanGeometryTests` report
16,782 up-to-date jobs on the unchanged inputs. Lock, import and individual
client checks passed. The library audit covered 23,919 declarations,
including 14,960 private, across 1,538 modules. Only `propext`,
`Classical.choice` and `Quot.sound` occurred. These are local comparison
results from restored outputs. A cold build, independent review and
certificates for the migration remain separate requirements.

## Source policy and sample locations

At `d4a54a3` none of the baseline library, package or lock inputs
changed. The source-line control failed at line 35 for the application
now at line 149. Restoring each of the thirteen old lines and the
old Gaussian assertion line in turn triggered rejection. All thirteen
corrected applications resolved to the recorded module and name in
Lean's compiled references.

The same main-library audit again counted 23,919 declarations and
14,960 private declarations. In a temporary Lake project
[`bash scripts/test_external_axioms.sh`](../scripts/test_external_axioms.sh)
rejected an unexpected private axiom reached through another module
and a repeated inventory entry. The [offline controls](../scripts/test_external.py)
exercise changed and omitted files, unsupported imports, map replay,
duplicate targets, stale documentation and external package scope.
The full suite passed 126 tests, followed by all eight source tests
after adding the stale-documentation control. Individual source maps
and maintained module counts will enter with their packages.

## OpenGA · 2026-12-26

The [first import](https://github.com/FilSid/LeanGeometry/commit/1fc5a5615d5b0467325bc4de42be53cad828d6b5)
preserved the seven upstream blobs. The [path switch](https://github.com/FilSid/LeanGeometry/commit/a49aa1e5b9e85426790fba5b279b98af0f92050e)
removed the remote request and the generated package. Replacing only
the import prefix in the regenerated files produced the checked-in
contents. The remaining Git pins did not change. All five direct clients
and the Grassmannian and tangent-plane tests passed with warnings fatal
before the expansion. The external audit counted 140 declarations.

At [the expansion](https://github.com/FilSid/LeanGeometry/commit/129040b4bd265ce0d0501f89be8b648ad42d7e44)
all ten files passed strict builds. The audit covered 163 declarations
including three private with only the three standard axioms. The three
[new clients](../external/openga/MODIFICATIONS.md#opt-in-extensions)
passed. A deliberate topology import failed the isolation control.
The root lock, import coverage (1,538 library and 130 test modules)
and 128 Python tests passed.

A fresh downstream package with only the local OpenGA requirement,
a fresh checkout of that package and no manifest resolved ten packages
including Mathlib and its eight dependencies. No Qin or retired generator
occurred in the lock. The package and client compiled from source with
warnings fatal (6,139 jobs) using existing Mathlib artifacts. Lake
reported a missing nested manifest at resolution. The consumer lock
records the path and shared pins. The downstream test required only
OpenGA. Full root and paper verification is tracked separately.

The root library and test driver subsequently passed together with
warnings fatal (16,793 jobs), the compiled sample check passed and the
independent PaperLib client succeeded.

## Qin source snapshot · 2026-12-26

The public tag resolved to the [fixed source](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f).
The [pristine commit](https://github.com/FilSid/LeanGeometry/commit/305cedbb0d19772ac0ae54c98543668e9074ff9d)
matches every original blob by Git ID, with four
[recorded path changes](../external/differential-geometry/UPSTREAM.md#distribution).
Git reported 35 trailing whitespace and 41 final blank line diagnostics
in the originals. Preserving the original bytes keeps the IDs verifiable.
The [supplement](../external/differential-geometry/provenance/README.md)
records the licence analysis, public evidence for both missing sources
and the limits of historical reconstruction. Both origin checks passed.
All 27,130 Lean files are visible to Git. The root still uses QinCompat
at this point. No archive entry is certified by inclusion.

The cumulative diff now exceeds 27,500 paths. The P7.0 replay covered
20,000 paths in a fixture. The complete real diff must be replayed
against the trusted base before delivery. Hosted limits remain untested.

## Qin isolated adaptation · 2026-12-26

At `5a03d006` the root still resolves the former provider. The
[local package](../external/differential-geometry/UPSTREAM.md) built all
120 selected modules against only the pinned foundations (6,400 jobs).
The isolated axiom scan counted 4,079 declarations, 846 private, using
only the three allowed axioms. The five original direct clients, their
affected dependencies and Bundles passed separately (8,275 jobs).
This trial reused verified products of 75 unaffected local modules.
Both import orders in ordinary and module clients selected the official
finite contractibility, empty-index local path connectedness and real
connection instances. The infinite-index and explicit finite proofs,
official evaluation formula and general-field regularity also passed.

The [archive review](../external/differential-geometry/provenance/TAU_CETI_AUDIT.md)
covers 104 original entries, callers, conflicting graph modules and five
unfinished chains. Retain the original Maximal, Flow and SmoothDependence
outside supported imports. Only the 120-module graph enters the root.

The independent tooling review led to stricter package options, a live
connection test range, import-specific interface evidence, consistency of
library totals and mandatory Gaussian targets. All 138 Python tests passed.
Full public export comparison and formal acceptance remain separate.

## Qin root cutover · 2026-12-26

`68ea785a` switched all five imports with their original visibility and
the lock, removed the generator and preserved the original attribution.
The two path-package warnings during resolution referred to missing
nested manifests. The root lock has 16 records. No Git pin changed
except the removal of old Qin. `0e9c1d5f` added four provider checks to
the routine source audit. Former LICENSE and NOTICE files match v1.0.0
byte for byte. See [client mapping and limits](qin-integration.md).

The strict root and driver build used the freshly verified 120-module
Qin outputs and the original pinned foundations. It completed 16,794
jobs. The test driver, no-build replay, independent PaperLib import,
13 elaborated sample checks and 139 Python tests passed. The library
audit counted 23,919 declarations, including 14,960 private. The
separate external audit covered 4,242 declarations including 849 private
over 130 maintained modules. Only the standard three axioms occurred.

An independent lexical comparison flagged 49 old short names and
namespace changes in 26 files in the proof-only Euler dependency.
This does not measure the public LeanGeometry API. A compiled comparison
of `461f6e95` and `e95b18d4` across all 1,538 library entries found
no removed names, visibility losses or changed axiom sets. It recorded
1,883 provider-only changes, 358 changes to both provider and type digest,
one type digest change for a generated congruence lemma and 56 gains
of Mathlib visibility (43 additions, 13 wider exposures).
Reconcile type digests independently and repeat at Final. The first
comparison deliberately has no claims or certificates.

KAWA and QinBridge keep their original sources and locks. Both projects
run separately from the root. The cold KAWA build passed. Independent
clients and the dependent bridge still require successful completion.

### Independent digest review

All 8,958 local provider records retained their names, public reachability,
type expressions modulo generated binder names and transitive axioms.
Of the changed type digests, 226 came from Qin, 131 from OpenGA and
one from the local generated `OpenGA.Grassmannian.congr_simp`. These
358 differ only in hygienic names carrying a module path. The other
record, `AffineMap.mk'.congr_simp`, had an identical type expression
and moved from Qin to Mathlib. A separate four-way source test through
`InscribedPolygonInsideComplex` saw a theorem on the old import, a
hidden theorem body on the new public export and a theorem in both
legacy clients. All four axiom sets were empty.

The upstream [triangulation import](../external/differential-geometry/DifferentialGeometry/External/ClassificationOfSurfaces/PrePolygonTriangulation.lean#L19)
exposes 43 additional declarations of StrictConvexBetween and
StrictConvexSpace at 215 entries, including `Real.instStrictConvexSpace`.
This expands available instance search. Thirteen existing Ray results
also reach 36 more Ilmanen modules. Retain Qin's public import. No
formerly available instance disappeared.

## PaperLib · 2026-12-26

`06fdc02f` preserves 52 Git blobs including all 48 Lean sources.
`3f7e543d` selects the local path and removes the sparse checkout
and the two unused cslib packages. The remaining Git pins match.
[Direct clients and support](../external/paperlib/UPSTREAM.md) account
for 15 library and 33 additional test modules. No new or missing module
relative to the baseline. The prior pack occupied 1,062,937 KiB locally.
The selected Lean sources occupy 2,875,065 bytes before and after.
No network cost or old cold-build time was measured.

On the same host under concurrent load, explicit targets took 15.31 s
warm before migration. With clean local outputs and verified pinned
foundations the isolated path package took 1,734.08 s cold (12,143 jobs),
7.31 s warm and 32.78 s for 4,854 declarations including 1,963 private.
All 288 compared outputs across six Lean file types matched the former
artifacts by SHA-256. These observations are not a speed benchmark.

The root used the new strict outputs, with no old checkout on the search
path. The strict build (16,798 jobs), tests, legacy client, 13 reference
checks and 139 Python tests passed. The combined audit counted 9,096
declarations, including 2,812 private, over 178 modules. Both audits used
only the standard three axioms. The independent downstream project and
full cumulative acceptance remain for Final. One trailing blank line
in the original TensionField is preserved to match its source.

## Elliptic replacements · 2026-12-26

`c7f01e01` registers separate clients that also passed against the
original entries. `e013444a` replaces both proofs at their original
strength. The only lock removal is elliptic_regularity. There are 13
Lake packages including three local sources. Only Mathlib and Tau Ceti
remain direct Git requirements. Both curated entries retain their old
Mathlib module sets in isolated client tests. A public Haar import in
the first trial added five modules. Keeping it proof-only and preserving
two former calculus imports eliminated that difference.

See [proofs and the omission ledger](elliptic-integration.md). The six
local modules need zero residual Elliptic modules. They recover 97 of
141 original public records including all 90 retained handwritten names
tested via narrow imports. Keep the 44 removed two-copy helpers visible
in the final review, including the dimension-zero limitation of the
old interpolation comparison. The original full inequality requires
positive dimension. No current client used the removed proof chain.

The strict build (16,885 jobs), tests, independent joint import, 13
source references, 141 Python tests and root audit passed. The six
modules account for the full increase from 23,919 declarations to
24,041 in 1,544 modules (14,983 private). Both the isolated and combined
audits used only the three permitted axioms. Fixtures now reject
retired remote sources under alternate package names and missing
comparisons or clients. Complete the full export comparison at Final.

The independent KAWA runner verified 2,628 declarations in 186 modules,
12,164 dependency edges and 163 test files. Both audit tables matched.
The independent bridge started after the parent passed.

## Upstream trials · 2026-12-26

The supported foundations remain Lean 4.36.0, Mathlib `fc4f59e5` and
Tau Ceti `d91980bd`. The [index](upstreams.json) records the accepted
sources, further candidates with concrete evaluation triggers, the
literature index and development tools. No other candidate enters Lake.

### Equal-dimensional multiplicity

[AreaFormula](../external/removable-singularity/UPSTREAM.md) passed unmodified
on Lean 4.36.0 and the root Mathlib. Its two public results and six private
declarations, including a generated helper, use only the permitted axioms.
The sole selected module is opt-in. It adds no dependency beyond Mathlib.

The [square tests](../test/LeanGeometryTests/AreaFormula.lean) prove the
fiber sizes at positive, zero and negative values and the weighted integral
two, both on the whole real line and over its disjoint negative and
nonnegative parts. Both target images contain every positive value. Closing
both source halves invalidates disjointness. The tests prove the failure of
global Lipschitz continuity and of derivative injectivity at zero. Neither
direct multiplicity hypothesis in pinned Tau Ceti covers this whole domain.
For absolute value off zero both routes give the same count against each
measurable nonnegative weight after matching Jacobians and normalization.
The arbitrary-codimension Gram problem remains separate.

### General tangent route

The [pinned projection result](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/MeasureTheory/Rectifiable/MeasurableTangent.lean#L121)
and density theorem yield cone and density conclusions. The full integral
limit used by `HasUnitTangentAt` needs another argument. The later
[blow-up theorem](https://github.com/TauCetiProject/TauCeti/blob/097e09d2cdd55889380f62f15a1ad3b6e73136b0/TauCeti/Geometry/MeasureTheory/Rectifiable/Tangent/BlowUp.lean#L390-L421)
targets Lean 4.37.0-rc1 and Mathlib `9a422c5b`. The original modules
failed on the project pins. The isolated adaptation of the two new files
grew from 879 to 1,085 lines. It supplies the missing subspace area
identities, disjoint chart refinement, Jacobian estimates and integral
transfer locally. The exact almost-everywhere conclusion with uniqueness
then passed, including a two-plane in dimension five, a whole plane and
a half-plane in dimension three. The audit of four trial modules covered
112 declarations, 62 private, with only the three allowed axioms.

The trial needs a shared directory with the pinned Tau Ceti modules.
A lookup test in both orders confirmed [Lean's single-root resolution](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/lean/Lean/Util/Path.lean#L61-L77).
A second path package under that prefix hides the other provider.
The trial also assumes local finiteness throughout the ambient space.
A deployable result on an open region with only interior compact-set
bounds was still needed. Keep the isolated patch outside the project.
Reassess it when a single supported Tau Ceti supplies this interface.

### Local tangents in codimension one

The ten [GMT Foundations modules](../external/gmt-foundations/UPSTREAM.md)
compiled together at the original Lean and Mathlib pins. Joint import
with the pinned Tau Ceti initially failed because both declared
`LipschitzOnWith.euclideanHausdorffMeasure_image_le`. Publicly importing
the Tau Ceti theorem and dropping the duplicate resolved the conflict.
The three direct applications use dot notation. The [binder changes](../external/gmt-foundations/MODIFICATIONS.md#one-provider-for-the-lipschitz-image-bound)
matter for callers supplying implicit arguments explicitly.

The [client](../test/LeanGeometryTests/GMTTangent.lean) takes a measurable
Tau Ceti countably (n − 1)-rectifiable set S inside an open Ω in ℝⁿ,
n ≥ 2. It requires finite area only on compact subsets of Ω. The
Lipschitz cover transfers using equivalence of null sets. The good-piece
and integral blow-up theorems use normalized Euclidean Hausdorff measure
directly. Their conclusion and local uniqueness give a unique unit
tangent plane for almost every point under the restricted measure.
A measurable choice of planes and general codimension remain separate.

No extra normalization hypothesis is needed. Equivalence of null sets
suffices to transfer the countable cover. Both limit integrals already
use the same Euclidean measure as the local predicate. In dimension
three, the whole-plane test identifies the original plane. The half-plane
has a unique unit tangent almost everywhere and none at the origin.
The [remaining research](../roadmap/gmt-and-mcf.md#resuming-the-tangent-plane-problem)
includes a measurable selection on the ambient space.

### Cutover and rollback

`437f4414` and `b7fc7c6e` preserve original inputs. `0fc94ef1` resolves
the one shared name. `c8c01a72` adds the two path requirements and
registered clients. The other thirteen lock records match byte for byte.
Revert the switch before removing these sources. No umbrella import
was added. The strict root build completed 16,931 jobs and the test
driver passed. The five source records cover 189 maintained modules.
The external audit counted 9,431 declarations, 2,916 private. A separate
audit of both new test modules counted 42 declarations, 41 private.
Both closures use only the three allowed axioms. The Python suite
passed 141 tests. A premature reference check ran during the rebuild
before the test index existed. After the build all 17 elaborated
references passed. Repeat the full revision checks at Final.

## Cumulative interface review

The export from `461f6e95` to `424e1610` retained all 1,538 previous
entries and added six PDE modules. The trial cutover changes no library
source or public imports. Re-export at the delivery revision, compare
the actual declaration records and reconcile the [interface report](public-interface.md)
with the independent verdicts and certificates there.

| Change by distinct name | Count | Review boundary |
| --- | ---: | --- |
| Extra visibility exclusively through new PDE modules | 319,611 | Inherited public imports, unchanged providers and axioms |
| Wider Ray visibility | 13 | Additional Ilmanen entries |
| Qin or OpenGA provider prefix | 2,240 | 2,104 Qin and 136 OpenGA |
| Generated congruence moving from Qin to Mathlib | 1 | Public signature retained |
| Local generated binder | 1 | Hygiene path only |
| Elliptic to local providers | 97 | 90 handwritten results and seven generated names |
| Selection among duplicate Mathlib generators | 7 | Same type expressions and transitive axioms |
| Additions | 45 | 43 convexity names and two generated equations |
| Losses | 44 | [Gaussian interpolation inventory](elliptic-integration.md#original-elliptic-records-outside-the-replacement) |

None of the 8,958 previous local provider/name pairs disappeared.
Of 365 type digest differences, 361 involve generated binder names.
Four `congr_simp` records changed how their proof bodies appear to
metaprograms. Lean can export a hidden proof as an axiom signature.
The affected generators belong to `AddSubmonoid.comap`,
`Function.Involutive.toPerm`, `LinearEquiv.ofEq` and `AffineMap.mk'`.
The first two now expose theorem records in place of hidden signatures.
The latter two change in the other direction. All four retain their
transitive axiom sets, empty except for `propext` and `Quot.sound`
in the linear equivalence case. No new axiom follows from the change.

Distinguish inherited foundational declarations from proofs depending
on them. The six new entries also expose 134 existing external records
listing compiler primitives or the declaration of `sorryAx` itself.
These records have the same providers and axioms and gain no visibility
at an old entry. Never whitelist them in a library or source audit.

## P7-Final evidence boundary

The checker from [main](https://github.com/FilSid/LeanGeometry/commit/461f6e950c93249e4cbe4a466df317e739947c34)
selected all three projects on the `d5e5240e` branch diff. The complete
27,674 paths matched an independent NUL-delimited enumeration, including
27,130 Qin Lean files. The [main run](https://github.com/FilSid/LeanGeometry/actions/runs/51931662729)
passed on that base. It provides no result for the migration.

Keep the final evidence directory outside the tree under the exact
delivery SHA. Match its manifest, logs, independent reviews, claims,
local certificates and replay to that revision. Include both retired
compatibility packages and all five current source packages. Check
the unmodified KAWA and QinBridge suites separately and verify the
bridge's own Qin pin against original source. A Git commit by itself
establishes neither a passing run nor a review. Any change to the
candidate invalidates the delivery certificates. The next publication
requires new cumulative evidence and the then-current trusted base.

## Deployed retirement policy

The [merge of PR #31](https://github.com/FilSid/LeanGeometry/commit/a6d0c3930d7b0a6a75501775e6d28d19f2d80874)
has the same tree as the reviewed infrastructure head `bc41f6ab`.
Its base checkout passed 117 script tests and six orchestrator tests.
The real temporary 50,000 and 100,000 path cases passed again. They
exercise the readers with simulated reports. The deployed reader rejected
both `4b8a2a41` and the synchronization commit `90287b31` for missing
retirement records. At `d778a9bd` it found 27,679 paths, both records,
all eight evidence scopes and all three projects.

The [ledger](package-retirements.json) identifies the original inputs
at that main revision. Each file has one representative destination.
The module lists and source maps establish the full scope.

- [OpenGA](../external/openga/UPSTREAM.md) carries all seven adapted
  files from the former generator and patch, plus three opt-in modules.
  The [test](../test/LeanGeometryTests/OpenGARetirement.lean) changes
  tangent lifts in the test integral. The [independent client](../test/independent/OpenGARetirement.lean)
  derives the compact linear case with constant area density.
- [Qin](../external/differential-geometry/UPSTREAM.md) covers all 120
  maintained modules. The generator previously served the metric, Euler
  characteristic and polygon interfaces. The [test](../test/LeanGeometryTests/QinRetirement.lean)
  checks those interfaces and separation. The [independent client](../test/independent/QinRetirement.lean)
  combines triangulation and coefficient independence, checks a triangle
  boundary and recovers a quadratic form from length. The independent
  paper lock and the unsupported archive remain outside this replacement.

Keep the [current evidence](package-retirement.md) outside the tree by
full revision. Run and record the four phases separately for each retired
owner and its live package. Review each log and source comparison before
using the result. Only the successor builds. Repeat the public export
comparison, review the three other packages, issue current main
certificates and check both readers against the same ordered merge.
The earlier local verdicts cannot authorize publication at another SHA.
