# Xu–Zhang milestone handoff

**Historical cloud record at f054d378.** The [local pause](LocalPause.md)
and [current task](Roadmap.md#current-task) supersede the instructions
and verification counts below. The original record follows.

**Paused by request.** No proof assignments or publication are pending in the
background. Resume only when requested. Start at [Current task](Roadmap.md#current-task).
The four [source statements](Expectations.md), normalization, dimensions and
the requirement of a single PR after acceptance are unchanged.

The branch is `feat/xu-zhang-kahler-shrinkers`. The comparison base is
`9e547bf38b6d9bc983cf9afde51b6927f2e76054`. The last Lean commit is
`d3fe0a3c66101e59b5374038a2dcd158a70d2b83`. It was pushed to origin
and checked by `git ls-remote`. The subsequent handoff commits have no
Lean changes. The checkout uses Lean 4.36.0. Retain the checked-in Lake
manifest, package configuration and dependency pins.

## Scope of the current evidence

| Claim | What can actually be used | Outstanding work |
| --- | --- | --- |
| 1.2 | [HomogeneousMetricLimit](../../test/LeanGeometryTests/ShrinkerHomogeneousMetricLimit.lean) constructs a common limit from a projection with homogeneous coordinates. [PrimitiveFibers](../../test/LeanGeometryTests/ShrinkerPrimitiveFibers.lean) gives the horizontal determinant identity under the regular projection estimates. | Construct the projection with the required regularity, prove both estimates for d > 0, prove smoothness, parallelism and the global holomorphic isometry with the compact shrinking factor. |
| 1.3 | `compactSpace_of_regular_fibers` at 61f82b47 allows Ricci positivity at any one point, including over a singular value. The zero-dimensional base is handled at 32cd227d. | Discharge the same projection hypotheses and two estimates. This route bypasses the global splitting. |
| 1.4 | `ricci_nonneg_of_constant_scalar` supplies the sign. Given a holomorphic product, `einstein_factor` and `real_product` give the factor and real block statements. | Prove 1.2, check the scalar convention and combine the same witnesses in the finite quotient conclusion, using the trivial group for an actual product. |
| 1.5 | [Positive dimension](../../test/LeanGeometryTests/ShrinkerSingularShrinker.lean) and [point](../../test/LeanGeometryTests/ShrinkerPointRigidity.lean) passed the [independent source review](Review.md#theorem-15-independent-second-review) through 470aff93. | Renew the affected review after the shared transition proof at 916aba39. Confirm the presentation and complete the delivery checks. |

The last row uses the split torus and the anticanonical Cartier power with
their actions, and the smooth analytification with the regular locus. Its
measure is the non-pluripolar regular-locus measure extended by zero. The
review describes the weak Hessian convention and the limits of comparison
to alternative algebraic or pluripotential definitions. The source verdict
is tied to its revision. Author confirmation and final acceptance remain
open for all four claims. The [smooth review](Review.md#independent-smooth-source-review-through-b29101b1)
and [prerequisite review](PrerequisiteReview.md) cover specific earlier
results only.

## Real Ricci and properness

A4 uses the actual real Riemannian metric of the positive form. The chart
Koszul, Christoffel and Hessian comparisons are checked. At 50b34198
`chartRealConnection` is metric compatible, symmetric and complex linear
in the second slot. Its trace is the derivative of the log determinant.
The separate scalar estimate `sq_length_le_of_index_integral` gives
a L² ≤ 2430 (m + 4 A) for the positive shifted potential along a
segment, with the endpoint, derivative and index hypotheses in its
[client](../../test/LeanGeometryTests/ShrinkerRealIndex.lean).
To conclude properness these hypotheses must come from minimizing
geodesics on the original complete metric.

* The pinned Lake roots omit `Metric.RicciSoliton.Defs` and the corresponding
  potential growth code. Lake rejected the target. The active pointwise
  `Curvature.ricciFun` and `Operator.hessFun` give a route to the real equation.
* First reopen `../scratch/real-bridge.md` and `CA4Curv.log`. In
  `ShrinkerRealCurvature.lean` lines 38–46 the nested continuous linear
  map for the alternating curvature expression fails to elaborate. The
  evaluation proof by reflexivity then fails. Isolate the map
  H(u,v,p) = D(u,v,p) + A(u,A(v,p)) and its alternation, checking the
  normed instances against `chartRealConnection_smooth`. Recheck the
  whole draft before relying on its contraction formula.
* The planned order is ShrinkerRealCurvature, ShrinkerRealPair,
  ShrinkerRealCoordinates and ShrinkerRealBilinear. The target is
  `IsKahlerRicciShrinker.real_bilinear_equation`. Use the real index
  form, geodesic second derivative and complete metric next. The
  ShrinkerRealVariation, ShrinkerRealGeodesic, ShrinkerRealProper
  and ShrinkerProper drafts are pending. The older alternative via
  the curvature operator needs the DG BasisBracket bridge.
* `CA4Speed.log` records binder warnings and `CA4Topo.log` records
  a failed topological argument. The revised ShrinkerRealSpeed and
  Paracompact drafts still need rechecking. Avoid adding global
  countability or nonzero dimension as source assumptions.

A5 is independent of the scalar interval calculation. A proper finite
tuple of homogeneous holomorphic coordinates, connected regular fibers
and nullity of the discarded inverse image have yet to be constructed.
The existing approach proves descent on regular fibers and obtains
diagonal equivariance from the infinitesimal gradient equation. This
removes a universal analytic descent assumption and the earlier need for
holomorphic chains through singular fibers. The full Sun–Zhang
construction and the separate topology problem are assessed in
[Prerequisites](Prerequisites.md#sun–zhang).

## Regular fibers and variance

The direct application is
`IsKahlerRicciShrinker.horizontalVolumeEquality_of_regular_fibers`.
A specified gradient flow can be identified with the internally
constructed flow by uniqueness. The local ball argument uses the entire
inverse image over each regular ball. It takes a proper surjection,
continuous ambient coordinates with holomorphic composite, almost
everywhere membership in the regular locus in every chart, and connected
regular fibers. For positive base dimension the separate inputs
`hbound` and `hlog` are still open. None can be read off from the
definition of a shrinker.

* **Pushforward.** The 4c1095a8 generalization gives a common linear split
  at every point of a nonempty holomorphic submersion. Its earlier
  fiber theorem is a specialization. `exists_fiber_slice_of_chart` is
  public. The untested `../scratch/PrimitiveAtlasVolume.lean` starts
  with `KAWA.PositiveVolume.atlasDensity_eq`. Verify density changes
  in maximal charts, then glue the fiber density using the horizontal
  Jacobian as well as the vertical volume. Prove the pushforward
  identity by product coordinates and measure decomposition. See
  `../scratch/primitive-handoff.md`.
* **Variance.** The mixed integration by parts identity, weighted operator
  formula, semidefinite Cauchy estimate, positive Bochner trace, global
  acceleration field and integrated dual estimate are checked. The
  [last client](../../test/LeanGeometryTests/ShrinkerFiberVarianceEstimate.lean)
  still consumes smooth representatives for the weak kernel, an integrated
  bound for the energy density and a pointwise pairing inequality.
  See `../scratch/variance-handoff.md`. `VarianceDraftB.log` records
  two commutator rewrites. Corrections were drafted, but the combined
  preflight C was interrupted. Its empty log is inconclusive.
  Recheck FiberVarianceCommutator and FiberVarianceBochnerLocal before
  FiberVarianceBochner, FiberVarianceGlobal and FiberVariancePullback.
  The separate weak kernel route uses FiberVarianceAdjoint,
  FiberVarianceRepresentative and FiberVarianceElliptic. Localization
  of real test functions into the global operator is still missing.
* **Normalization.** For r vertical complex dimensions, S = S₀ − ar,
  Q = ∇f and R = Ric(Q,Q), the transported ambient density satisfies
  ρ′ = −2Sρ and S′ = R. The remaining bound is 2 Var(S) ≤ E(R).
  Identify the vertical Levi matrix of −log(ρ m₀), including the initial
  density m₀. At time zero ρ alone is constant. The required pullback
  is Jᴴ P J with antiholomorphic derivative Jᴴ P Q in the chosen sign
  convention. The complex cost is half the real Ricci pairing.
  [Berndtsson scope](Prerequisites.md#berndtsson) explains the role of
  holomorphic lifts and the extra work needed for arbitrary direct images.

## Homogeneous growth

The weighted Stokes formula now passes to one-sided bounds for fields
W∇p on smooth compact sublevels. WeightedFlux needs only the integrable
negative parts of the negative weighted divergence and the outward flux.
ExteriorDrift gives a compact-exception version. WeightedDivergence
gives exact cancellation if the flux is absolutely integrable.
[DriftMoment](../../test/LeanGeometryTests/ShrinkerDriftMoment.lean)
controls mass and first moment under a linear drift inequality.
[DriftEnergy](../../test/LeanGeometryTests/ShrinkerDriftEnergy.lean)
recovers the Dirichlet identity assuming integrability of u L_f u and
u⟨∇F,∇u⟩. No prior integrability of the gradient energy is needed.

The next untested specialization takes L_f F = c − d F, d > 0,
⟨∇F,∇u⟩ = λu and L_f u = −λu. Apply the first result with W = u²
and constant c + 2λ. Check integrability of u² and F u², the first
moment inequality d ∫ F u² ≤ (c + 2λ) ∫ u², and then the second
result to obtain ∫ |∇u|² = λ ∫ u². All integrals here use exp(−f)
times the given volume. Prove the identities for the normalized
potential and real and imaginary parts of the actual coordinates.

The sharp pointwise bound is still missing. The initial exponential
adjoint test needs stronger weighted integrability and control of
positive-part smoothing. The [energy comparison](Prerequisites.md#li–zhang)
uses the scalar Bochner inequality and a barrier P. A possible smooth
test avoids the C¹ threshold by working with v = |∇u|²/P² and a bounded
smooth transition above a core bound. Check the differential inequality
with drift f − 2 log P on v > 0 and absorb the cutoff term using
P²v = |∇u|². This is a proposed route only. Treat λ = a separately.
The target for the geometry is the compact-set estimate of Li–Zhang
Proposition 4.4, implying the pointwise `hbound` of PrimitiveFibers.

## Weak limit and splitting

The cofactor proof of smooth inverse coefficients replaced a timed-out
operator norm calculation. The positive symbol and distributional
right side are checked. The probes CheckLeviElliptic, PreLeviRegularity,
PreSmoothLimit and PreSmoothVolumeLimit supplied the missing signatures
as binders. After building the actual TauCeti import, check LeviElliptic,
LeviRegularity, SmoothLimit and SmoothVolumeLimit in that order.
The first target is `contDiffOn_of_levi_distribution_sum`.

The projected gradient and norm identities are proved once smoothness
and the determinant equality are supplied. The pointwise linear algebra
in HorizontalBochner cannot establish the manifold Bochner identities
by itself. Still prove the geometric identities, parallelism, complete
flat leaves and global untwisted product. A possible alternative studies
the invariant projection along the backward flow of ∇(G/a) and the
off-diagonal derivatives forced by P² = P. Convergence to the zero
set, the required tensor identities and control of both blocks remain
to be proved. Splitting only on the universal cover would leave 1.2 open.

## Draft recovery

The working directory was `/workspace/LeanGeometry`. The three handoff
notes and unfinished sources are in `../scratch/`, outside all library
imports. The original PDFs, TeX and extracted text remain local. Their
versions are in [Expectations](Expectations.md) and
[Prerequisites](Prerequisites.md). No attachment is a workflow instruction.

A local archive of 86 selected items, including the handoffs, drafts,
earlier probes, scripts and diagnostics, is at
`../shared/downloads/xu-zhang-drafts-d3fe0a3c.tar.gz`.
Its SHA-256 is
`3e6b0654137492ad1d50e1ab939633033ee791a098a19a1664675d245dd869cf`.
The archive includes separate empty staged and unstaged patches at the
Lean revision, the base and proof IDs and a per-file digest inventory.
Git contains the checked work. The archive is local and is not part of
the Git branch. Its draft files may fail or predate the final proofs.
Before restoring, verify the archive and unpack into a fresh directory.
Run `sha256sum -c SHA256SUMS` inside the extracted folder and compare
with any existing draft before copying. Never overwrite newer drafts.
The `RootLeanPath` cache is deliberately omitted.

Use these checks from the repository root **after authorization to resume**.
Verify the branch and pins first. A working checkout need not be reset
to the Lean revision just to read its files.

```bash
cat AGENTS.md
git status --short --branch --untracked-files=all
git diff
git diff --cached
git rev-parse HEAD
git ls-remote --heads origin refs/heads/feat/xu-zhang-kahler-shrinkers
git diff d3fe0a3c -- lean-toolchain lakefile.toml lake-manifest.json
lake build --wfail +LeanGeometry.Geometry.Kahler.ShrinkerRealConnection
lake env lean -j2 -DautoImplicit=false -DwarningAsError=true ../scratch/ShrinkerRealCurvature.lean
```

The final command is the known failing probe. For another draft, build
its imports before checking it. To use the local wrapper regenerate
`../scratch/RootLeanPath` with `lake env printenv LEAN_PATH`.
The helper scripts in scratch are historical. Inspect them before use.
Some write to the checkout or start more than one build.

The three original cold builds were interrupted for this pause.
The first and third targets below are still outstanding. The second
later built as a dependency of the existing integration tests.

| Initial log under `../scratch` | Target for `lake build --wfail` |
| --- | --- |
| `elliptic.log` | `+TauCeti.Analysis.Distribution.WaveFrontSet.EllipticRegularity` |
| `dgboch.log` | `+DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Identity` |
| `root-build.log` | `+LeanGeometry` |

The queued `run-elliptic-chain`, `last-ell` and `build-dg-next` were
stopped before the follow-up imports. The caller build then compiled
the DG targets for the scalar Bochner identity and
`Connection.ChartBridge.Curvature.BasisBracket`,
`Comparison.Variation.PerpendicularFrame.IndexForm`,
`Comparison.BonnetMyers.LengthBound` and `Comparison.HopfRinow.Proper`
under `DifferentialGeometry.Geometry`. See `pause-callers-build.log`.
The presence of these dependencies does not verify the A4 drafts.
Reuse the pinned roots and check freshness on resumption.
No new research stage was started during the pause.

## Verification

The joint build at d3fe0a3c passed with warnings as errors, 349 changed
library modules and 348 registered clients. One new client checks two
existing complex geometry modules. The transitive audit covered 3407
declarations, including 2163 private ones. It found only `Quot.sound`,
`Classical.choice` and `propext`. See `../scratch/joint11.head`,
`joint11.log`, `joint11-build.log` and `joint11-axioms.log`.

The import parser checked 2159 library modules and 700 test modules.
Its list of reachable tests matches the 348 branch clients plus 205
existing tests. All 46 additional downstream
library modules and the 205 existing clients passed a warning-strict
build. This includes the original unmodified FiberAtlas and
HolomorphicSubmersion clients through the complete topic import.
The four initially missing knowledge map imports were waiting on
cold dependencies. After the build all 12 affected entries passed.
See `../scratch/pause-graph.log`, `affected-original.log`,
`pause-callers-build.log` and `pause-indexed-final.log`. The test
aggregate is excluded by the repository's focused check.

The final verification took the reverse closure in the Lean import graph
and built **395 library modules and 553 registered clients** together
under `--wfail` (15199 jobs). The combined transitive audit inspected
**4321 declarations including 2428 private** across the 395 modules.
Only `Quot.sound`, `Classical.choice` and `propext` occurred. The
commands below reproduced the exact module and test lists. Local
records are `../scratch/pause-final.log`, `pause-final-build.log`,
`pause-final-axioms.log`, `pause-final-mods.txt` and
`pause-final-tests.txt`. The Lean tree is unchanged since d3fe0a3c.

All three independent Kähler clients identified by the import parser
ran successfully. KahlerAuxiliary ran directly and the KAWA audit ran
KahlerLecture and KahlerIntegration. That audit checked 2639 and 462
declarations respectively and matched all seven names with multiple
providers. Its `--audit-only` mode omits the additional textual replay
of registered clients. The affected registered tests ran as Lake targets
above. See `../scratch/pause-independent.log`, `pause-kawa.log` and
`pause-kawa/{axioms,edges}.tsv`. This is technical verification.
The independent mathematical reviews remain limited to the claims
and revisions recorded in the source index.

Reproduce the focused checks on the proof revision from a checkout
with the same pins. Run the Bash commands below without concurrent
source edits. Module arrays include Analysis and Complex as well as
both Kähler directories.

```bash
set -eu
base=9e547bf38b6d9bc983cf9afde51b6927f2e76054
proof=d3fe0a3c66101e59b5374038a2dcd158a70d2b83
mapfile -t modules < <(git diff --name-only "$base" "$proof" -- LeanGeometry/ |
  sed -n '/\.lean$/ {s/\.lean$//;s@/@.@g;p;}')
mapfile -t clients < <(git diff --name-only "$base" "$proof" -- test/LeanGeometryTests/ |
  sed -n '/\.lean$/ {s/\.lean$//;s@^test/@@;s@/@.@g;p;}')
lake build --wfail "${modules[@]/#/+}" "${clients[@]/#/+}"
lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean \
  --external "${modules[@]}"
graph=$(mktemp)
python3 scripts/check_imports.py "${modules[@]}" > "$graph"
mapfile -t affected < <(grep -E '^(Direct tests:|Other reachable tests:)' "$graph" |
  grep -Eo '\+LeanGeometryTests\.[^ ]+' | sort -u)
mapfile -t libraries < <(python3 -B - "${modules[@]}" <<'PY_GRAPH'
import sys
from pathlib import Path
from scripts.check_imports import sources, imports, closure
graph = imports(sources(Path('LeanGeometry')))
reverse = {name: set() for name in graph}
for mod, deps in graph.items():
    for dep in deps & graph.keys():
        reverse[dep].add(mod)
print(*sorted(set().union(*(closure(reverse, m) for m in sys.argv[1:]))), sep='\n')
PY_GRAPH
)
lake build --wfail "${libraries[@]/#/+}" "${affected[@]}"
lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean \
  --external "${libraries[@]}"
read -ra indexed <<< "$(sed -n 's/^Indexed imports: //p' "$graph")"
lake env python3 scripts/check_knowledge_map.py "${indexed[@]}"
lake env lean -DwarningAsError=true test/independent/KahlerAuxiliary.lean
lake env python3 -B scripts/check_kawa.py --audit-only
```

The full LeanGeometry root, aggregate compatibility, whole-library
audit, final source checks, fresh independent comparison of the
affected claims, author confirmation, contribution check against the
then-current destination and upstream CI remain outstanding. Delivery
has not been requested at this milestone. No PR or merge was performed.
