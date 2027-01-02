# LeanGeometry

**An open library of geometry in Lean 4, from classical theorems to current research.**

[Selected results](#selected-results) · [Corrections and errata](ERRATA.md) · [Knowledge map](docs/knowledge-map.md#topic-and-source-index) · [Getting started](#getting-started) · [Contributing](#contributing)

A proof about a geometric flow may need a volume estimate from analysis, a connection on a vector bundle and a precise notion of multiplicity. LeanGeometry organizes these tools **by mathematical subject**, so the next proof can start from the same foundations. Paper indexes connect the statements back to the literature, including assumptions, conventions and corrections.

We welcome contributions across geometry, including differential geometry, geometric analysis, geometric PDEs and geometric measure theory (GMT). Current research focuses on GMT, mean curvature flow and Brakke flow.

**Can a plane disappear at the final instant of a Brakke flow?** Yes. A stationary positive-dimensional linear hyperplane of unit multiplicity can lose all its mass at the last instant. Reversing the jump violates the Brakke inequality. [Read the argument beside Lean](examples/proof-view/README.md) or [compare both directions in one test](test/LeanGeometryTests/BrakkePlane.lean#L13-L22).

## Selected results

Each link below leads to a source comparison, a declaration or a worked example. The [knowledge map](docs/knowledge-map.md#topic-and-source-index) pairs imports with Lean names. See [mathematical conventions](docs/knowledge-map.md#mathematical-conventions) for signs and normalizations.

### Mean curvature flow

- **[Huisken (1990), Theorem 3.1 and Corollary 3.2](papers/Huisken1990/README.md).** For a smooth mean curvature flow of compact immersed hypersurfaces without boundary and with a global unit normal, the derivative of backward Gaussian area is the negative integral of a square. The library proves the exact ordinary and rescaled identities, with mean curvature vector $-H\nu$. The [ordinary formula extends to any spatial center](test/LeanGeometryTests/MCFMonotonicityOnly.lean).
- **[Terminal Gaussian density, GMT-stack Corollary 14.4.4](papers/GMT-stack/README.md#gaussian-density-at-an-endpoint).** For a smooth mean curvature flow of closed immersed hypersurfaces on $[a,T)$ with $a\lt T$, the Gaussian integral has a finite nonnegative limit at every spatial center, even if $T$ is singular. [Monotonicity includes the initial slice](test/LeanGeometryTests/MCFDensityOnly.lean) at radius $\sqrt{T-a}$. This vector formulation allows tangential motion, counts preimages and needs no global normal. The Gaussian area derivative is nonpositive at interior times.
- **[Ilmanen (1995), Theorem 1](papers/Ilmanen1995/README.md#theorem-1).** For a smooth slicewise proper mean curvature flow of immersed surfaces with finite capped genus and uniformly bounded initial area ratios, a prescribed weak blowup admits a proper conformal branched parametrization at time $-1$. [One exhaustion](test/LeanGeometryTests/IlmanenTheorem1Degrees.lean) gives the material comparisons and the indices over exceptional points. [Uniform graph and winding estimates](papers/Ilmanen1995/README.md#quantitative-selection) use those same witnesses for nonempty material. The [shrinking cylinder](ERRATA.md#ilmanen) checks both corrections on p. 21.
- **[Ilmanen (1995), corrected Theorem 3](papers/Ilmanen1995/README.md#corrected-theorem-3).** For a $C^3$ surface properly immersed in an open ball of radius $R>1$, the [signed curvature estimate](LeanGeometry/Ilmanen1995/SharpSigned.lean) holds for $0<\varepsilon\le3$ with the printed area ratios on $[1,R]$. For each larger parameter [flat disks](LeanGeometry/Ilmanen1995/FlatDiskSharp.lean) disprove it at sufficiently large radii. [Theorem 4](papers/Ilmanen1995/README.md#coverage-table) holds for all positive parameters. [Theorem 2](papers/Ilmanen1995/README.md#coverage-table) remains open for a general noncompact initial embedding.

### Tangent planes, varifolds and Brakke flow

**When can one pass from a chart piece to the entire set?** Let $N\subseteq M$ be Borel sets in a finite-dimensional Euclidean space, with $M$ of finite $m$-dimensional Hausdorff measure near $x$. Suppose

$$
\lim_{r\downarrow 0}\frac{\mathcal H^m((M\setminus N)\cap B_r(x))}{r^m}=0.
$$

If the blow-ups of $N$ at $x$ converge to a plane with multiplicity one, those of $M$ have the same limit. This [library lemma](LeanGeometry/GMT/Rectifiable/TangentTransfer.lean) includes $m=0$ and requires no membership assumption on $x$. See the [proof idea and crossing-lines counterexample](papers/GMT-stack/README.md#unit-tangent-transfer) and [review record](https://github.com/FilSid/LeanGeometry/blob/9e418a5cf0700eae68bc0fd9f7f5c2cf5d5c3b94/0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/certificate.md).

- **[Local GMT](papers/GMT-stack/README.md#local-gmt).** A flat blow-up limit over all positive scales tending to zero determines both plane and multiplicity. Unit blow-up implies density one for open and closed balls. A [first variation decomposition](LeanGeometry/GMT/Varifold/FirstVariation.lean) gives local boundedness. [Two atoms over one point](test/LeanGeometryTests/VarifoldVariation.lean) show what is lost if one remembers only spatial weight.
- **[Local Brakke flow](papers/GMT-stack/README.md#local-brakke-flow).** Any flow can drop to zero at and after a chosen time. A [multiplicity test](test/LeanGeometryTests/BrakkeMultiplicity.lean) proves disappearance for every positive integer weight on a positive-dimensional linear hyperplane. The [comparison with PaperLib](LeanGeometry/Bridges/Brakke/PaperLib.lean) takes whole-space flows to the upstream formulation.

### Q-valued functions

A Q-valued map assigns an unordered collection of $Q$ points, with multiplicity, to each point of its domain. Here $Q\ge1$ and the source and target have positive Euclidean dimension. See [De Lellis and Spadaro, *Q-valued functions revisited*](papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md).

| Result | Mathematical scope and application |
| --- | --- |
| [Dirichlet problem, 0.8](LeanGeometry/GMT/QValued/DLSTheorem08.lean#L88) | On a bounded Lipschitz open set in positive Euclidean dimension, every $W^{1,2}$ datum admits a minimizer among maps with the same boundary trace almost everywhere. A [variational trace version](LeanGeometry/GMT/QValued/DLSDirichlet.lean#L93) covers general bounded open sets. [Two sheets on a disk](test/LeanGeometryTests/QValuedTrace.lean#L86-L100) |
| [Interval minimizers](LeanGeometry/GMT/QValued/DLSIntervalMinimizer.lean#L117-L140) | On a nondegenerate compact interval the continuous representatives of minimizers are exactly constant-speed geodesics. The minimum energy is squared endpoint matching distance divided by interval length. [Boundary data and energy](test/LeanGeometryTests/QValuedInterval.lean) |
| [Interior regularity, 0.9](LeanGeometry/GMT/QValued/DLSUniformComparison.lean#L124) | A minimizer has a locally Hölder representative with exponent depending only on source dimension and multiplicity. In the plane one can take $1/Q$. [Uniform exponent](test/LeanGeometryTests/QValuedUniformComparison.lean#L13-L17) |
| [Singular set, 0.11](LeanGeometry/GMT/QValued/DLSSingularAll.lean#L17) and [0.12](LeanGeometry/GMT/QValued/DLSIsolatedCentered.lean#L86) | For minimizers the singular set is relatively closed and has Hausdorff dimension at most $m-2$ for $m\ge3$. In the plane singularities are isolated and finite on each interior compact set. [Combined applications](test/LeanGeometryTests/QValuedIntegration.lean) |

The [source map](papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md#source-map) also covers measurable selection, decomposition, differentiability and Almgren's embedding and retraction. [White's embedding](LeanGeometry/GMT/QValued/DLSWhiteEmbedding.lean#L214) preserves the distance from each fixed configuration to every sufficiently close configuration. The [numbered checklist](papers/DeLellisSpadaro-QValuedFunctionsRevisited/Checklist.md) includes a Lipschitz extension bound independent of the target dimension and specifies the remaining review work.

### Kähler–Ricci flow

The [Kähler import guide](docs/kawa-imports.md) lists the main library
entries and examples for the lecture results and the Poisson and volume proofs.

[**Tosatti's KAWA lectures**](papers/Tosatti-KAWA/README.md) use [subject imports](docs/kawa-imports.md). `LeanGeometry.KahlerRicciFlow` includes [uniqueness for solutions with the same initial metric](LeanGeometry/KahlerRicciFlow/FlowUniqueness.lean#L49). `LeanGeometry.KahlerRicciFlow.NegativeClass` proves [uniform convergence of normalized potentials](LeanGeometry/KahlerRicciFlow/NegativeClass.lean#L378) for given all-time solutions in the negative first Chern class setting. Smooth convergence of metrics remains to be formalized here.

[**QinBridge**](papers/Tosatti-KAWA/QinBridge/README.md) now uses the root library and its pinned DifferentialGeometry sources. Import [`LeanGeometry.KahlerRicciFlow.PotentialAndVolume`](docs/kawa-imports.md#qinbridge-imports) for [componentwise uniqueness of potentials](LeanGeometry/Geometry/Kahler/Potential.lean#L45) and [Proposition 6.4](LeanGeometry/KahlerRicciFlow/CalabiYau.lean#L48). A given all-time unnormalized Kähler–Ricci flow on a compact Kähler manifold has uniformly bounded volume exactly when its real first Chern class vanishes. See the [independent statement review](papers/Tosatti-KAWA/docs/IndependentReview.md) for Lemma 2.1 and Proposition 6.4. The [lecture checklist](papers/Tosatti-KAWA/docs/Checklist.md) separates proved, partial and open results.

## Corrections and errata

The [**errata index**](ERRATA.md) distinguishes authors’ corrections, project counterexamples, gaps in arguments and differences of convention. Examples include [trace closure and compactness for Q-valued maps](ERRATA.md#de-lellis-and-spadaro), [strict contraction in Hirsch's Appendix B](ERRATA.md#hirsch) and [collapse on a product of circles](ERRATA.md#collapse-and-varying-curves). Each entry identifies the edition and the evidence for the proposed reading.

## Mathematical library

For a particular question, start with a [topic import](docs/knowledge-map.md#topic-and-source-index). Broader imports include `LeanGeometry.GMT`, `LeanGeometry.MeanCurvatureFlow` and `LeanGeometry`. The [architecture guide](docs/architecture.md) explains public interfaces. The root import leaves [PaperLib comparisons](docs/paperlib-integration.md) opt-in.

| To work with | Start here |
| --- | --- |
| Metrics, Levi-Civita connections and covariant derivatives | [Riemannian geometry](LeanGeometry/Imports/Riemannian.lean) and [bundles](LeanGeometry/Imports/Bundles.lean) reuse Mathlib, Qin and Tau Ceti. See also the [trace and average curvature conversion](LeanGeometry/Bridges/Immersion/MeanCurvature.lean). |
| Parametrized area, volumes and energy bounds | [GMT](LeanGeometry/Imports/GMT.lean) exposes OpenGA's mass formula and Brunn–Minkowski. [PDE](LeanGeometry/Imports/PDE.lean) exposes Gaussian Poincaré. Both inequalities now use [Tau Ceti in the original coordinates](docs/elliptic-integration.md). |
| Q-valued analysis | [Matching distance](LeanGeometry/GMT/QValued/Matching.lean), [intrinsic Sobolev maps](LeanGeometry/GMT/QValued/Sobolev.lean) and [Dirichlet theory](LeanGeometry/GMT/QValued/Dirichlet.lean). |

## Research in progress

The [roadmap](roadmap/README.md) connects sources to open problems. Following [Ao Sun's GMT-stack](https://github.com/aosunmath/GMT-stack), our first goal is to show that smooth mean curvature flow of a closed embedded Euclidean hypersurface gives an integral Brakke flow. [Fixed-time material tangent planes](test/LeanGeometryTests/FixedTimeSlice.lean) and [Lipschitz covers](test/LeanGeometryTests/SliceRectifiability.lean) are available as checked experiments. [Almost-everywhere unit tangents](roadmap/gmt-and-mcf.md#resuming-the-tangent-plane-problem) and the [smooth-to-Brakke argument](roadmap/gmt-and-mcf.md#first-joint-theorem) remain active problems.

## Getting started

[Read without installing Lean](examples/starter/README.md#start-in-a-browser) · [Reproduce a specific result](examples/starter/README.md#reproduce-a-result-from-a-source-revision)

**Start research in a fork.** Use the [local research setup](docs/research-setup.md) on macOS, Linux or Windows with WSL2. It includes the pinned Lean environment, Megaloogle search and Megalurbo draft feedback.

**Try a proof.** Install [Git](https://git-scm.com/) and [Elan](https://github.com/leanprover/elan). In a checkout of this revision, run the following from the repository root. The [starter](examples/starter/README.md) proves positivity of a weighted backward heat kernel using just the Mathlib part of the locked dependencies.

```sh
lake -f examples/starter/mathlib.toml exe mathlib/cache --cache-from=master get \
  Mathlib.Analysis.InnerProductSpace.Calculus Mathlib.Analysis.SpecialFunctions.Pow.Deriv
lake -f examples/starter/mathlib.toml --wfail lean examples/starter/GeometryStarter.lean -- \
  -DautoImplicit=false -DwarningAsError=true
```

What if the weight can vanish? Save this variation in a separate Lean file and rerun the second command with its path in place of `examples/starter/GeometryStarter.lean`.

```lean
module

import LeanGeometry.MeanCurvatureFlow.Gaussian

open LeanGeometry.Huisken1990

example {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E)
    {t T w : ℝ} (ht : t < T) (hw : 0 ≤ w) :
    0 ≤ w * backwardGaussian n T x t :=
  mul_nonneg hw (backwardGaussian_pos n ht x).le
```

**Explore the full library.** Install Python 3.11 or newer for the setup scripts. Use the [pinned toolchain](lean-toolchain) (Lean 4.36.0). The [PaperLib selection](docs/paperlib-integration.md#dependencies-and-reproduction) is included. Run `lake exe mathlib/cache --cache-from=master get` and `lake build --wfail` at the root. Save this as `Example.lean` and run `lake env lean Example.lean`.

```lean
module

import LeanGeometry.MeanCurvatureFlow
import LeanGeometry.GMT.Rectifiable.TangentTransfer
import LeanGeometry.GMT.QValued

open LeanGeometry

#check @Huisken1990.SmoothHypersurfaceFlow.gaussianArea_derivative_centered
#check @GMT.MeanCurvatureFlow.GeneralInitialFlow.exists_gaussianDensity
#check @GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
#check @QValued.dls_theorem_0_8
#check @QValued.dls_theorem_0_9
#check @QValued.dls_theorem_0_11_all
#check @QValued.dls_theorem_0_12
```

**Use LeanGeometry as a dependency.** [Pin a full commit SHA in your Lake configuration](examples/starter/README.md#use-a-pinned-git-revision-in-a-separate-project), match the toolchain and run `lake update LeanGeometry` in that project. See the [public clients](test/LeanGeometryTests/Root.lean) for examples.

**Work with an AI agent.** Every agent must first read [AGENTS.md](AGENTS.md) in this checkout. [Example prompts](examples/starter/README.md#working-with-an-agent) show how to find a theorem, test a proposed proof or resume work. Agents can use the [research skills](.agents/INDEX.md) and [focused local checks](docs/agent-feedback.md#choosing-a-check) during exploration. [Formal acceptance](docs/acceptance.md#when-to-start-acceptance) applies to finished deliverables, including agreed work in a fork.

## Contributing

[Send mathematical feedback](CONTRIBUTING.md#mathematical-feedback) in ordinary prose, or [choose an open problem](roadmap/README.md#contributing). [Find existing work](docs/knowledge-map.md), test the smallest useful interface and [contribute related results together](CONTRIBUTING.md). For a [paper project](roadmap/README.md#start-from-a-source), keep the correspondence with the text visible and put reusable mathematics under its subject.

Lean verifies the stated theorem. Independent review checks its correspondence to the intended mathematics. Use `#print axioms` to inspect dependencies. The library allows `propext`, `Classical.choice` and `Quot.sound` and excludes `sorryAx`. PRs into `main` require [CI](.github/workflows/lean.yml). For mathematical contributions, link the independent [review](docs/acceptance.md#before-merging-into-main) of the submitted revision and show a working application. Ordinary library results need no certificate. See the [research history](docs/research-progress.md), [review archive](https://github.com/FilSid/LeanGeometry/tree/evidence/p6) and [agent instructions](AGENTS.md).

## Upstream libraries

LeanGeometry builds on the [Mathlib community](https://github.com/leanprover-community/mathlib4)
for analysis and geometry and the [Tau Ceti Project](https://github.com/TauCetiProject/TauCeti)
for differential geometry, connections and variation. Lake resolves both at fixed Git commits.

| Source and contributors | Mathematical use | How the root obtains it |
| --- | --- | --- |
| [CloK-Lab and OpenGA contributors](https://github.com/CloK-Lab/OpenGA) | Grassmannians and parametrized varifolds | [Local path](external/openga/UPSTREAM.md), ten maintained modules, including three opt-in extensions |
| [Yuan Liao, Ziyang Qin and contributors](https://github.com/qinz1yang/differential-geometry) | Metrics, triangulation, Euler characteristic and elliptic theory | [Local v1.0.0 snapshot](external/differential-geometry/UPSTREAM.md), 1,502 maintained modules |
| [Google DeepMind and FormalPapers contributors](https://github.com/google-deepmind/formal-papers) | PaperLib comparisons for geometric flows and GMT | [Local path](external/paperlib/UPSTREAM.md), 15 library modules and 33 more for tests, explicit imports |
| [Antonio De Rosa, Aria Halavati, Ling Wang and contributors](https://github.com/lwmath/RemovableSingularity) | Equal-dimensional change of variables with multiplicity and disjoint source charts | [Local path](external/removable-singularity/UPSTREAM.md), one maintained module, explicit import |
| [William M. Feldman, GMT Foundations](https://github.com/willmfeldman/gmt-foundations) | Almost-everywhere tangent planes in codimension one | [Local path](external/gmt-foundations/UPSTREAM.md), ten maintained modules, explicit import |
| [Scott Armstrong, Tuomo Kuusi, Amélie Loher and EllipticRegularityLean contributors](https://github.com/scottnarmstrong/EllipticRegularityLean) | Brunn–Minkowski and Gaussian Poincaré | [Original interfaces](docs/elliptic-integration.md), proved locally on Mathlib and Tau Ceti |

Source availability, tested modules and default exports have different
scopes. See the [maintainer index](external/README.md) for support
boundaries and the [knowledge map](docs/knowledge-map.md) for usable
imports. PaperLib, the area formula and the tangent closure require explicit imports.

## Credit and license

When citing a result, give its original reference, the Lean declaration and the exact repository revision. Credit the mathematicians, formalizers and [upstream projects](docs/upstreams.json) involved.

Hong-Rui developed the mean curvature flow, Brakke flow and local GMT results. Yijie Miao contributed the Q-valued theory ([#6](https://github.com/FilSid/LeanGeometry/pull/6), [#14](https://github.com/FilSid/LeanGeometry/pull/14), [#16](https://github.com/FilSid/LeanGeometry/pull/16)) and [KAWA and QinBridge](https://github.com/FilSid/LeanGeometry/pull/25). See also [integration tests and documentation](https://github.com/FilSid/LeanGeometry/pull/15).

All original LeanGeometry contributions, including both contributors’ earlier work, are licensed under the [Apache License 2.0](LICENSE). Retain attribution and applicable notices, including the [source records](external/README.md). Upstream and adapted materials retain their own terms, including [OpenGA](external/openga/LICENSE), [PaperLib](external/paperlib/LICENSE), [RemovableSingularityLean](external/removable-singularity/LICENSE), [GMT Foundations](external/gmt-foundations/LICENSE) and its [third-party notices](external/gmt-foundations/THIRD_PARTY_NOTICES.md), [Qin](external/differential-geometry/LICENSE) and its [NOTICE](external/differential-geometry/NOTICE), [research skills](.agents/LICENSE), [skill sources](.agents/UPSTREAM.md) and [third-party notices](.agents/THIRD_PARTY_NOTICES.md). Papers and quoted texts, including separately credited GMT-stack material, remain subject to their own terms.

## Acknowledgments

Hong-Rui thanks Zhenlei Zhang for sponsorship and Kailin Lu for donating additional computing power.
