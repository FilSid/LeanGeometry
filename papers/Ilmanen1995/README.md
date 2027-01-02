# Ilmanen (1995) · Local curvature and tangent flows

Tom Ilmanen, [*Singularities of Mean Curvature Flow of Surfaces*](https://arxiv.org/pdf/2601.21133v1#page=6), 1995 Preliminary Version, comparison copy arXiv:2601.21133v1. Page numbers refer to the printed text.

The project maintainer confirmed the statement freeze for Theorems 1, 3
and 4 on 1 January 2027. The freeze covers the Lean declarations below,
including implicit parameters, instances, definitions and shared witnesses.
The [source comparison](../../ERRATA.md#ilmanen) records the project's
corrections to this edition. No endorsement by the paper's author is claimed.
[Independent review and applications](#independent-review-and-applications)
give the scope of the verification.

## Coverage table

| Result | Source | Import below `LeanGeometry` | Reviewed conclusion and limits |
| --- | --- | --- | --- |
| [Theorem 1(i)–(iii)](#theorem-1) | pp. 3–4, 20–27 | `MeanCurvatureFlow.TangentFlow.BranchedShrinker` | `theorem1_material_cuts_with_degrees` includes empty material. `theorem1_quantitative_exhaustion` adds the [quantitative selection](#quantitative-selection) for nonempty material. The [counterexamples](../../ERRATA.md#ilmanen) require normalized density and negative selected times on p. 21. |
| Theorem 2 | pp. 4, 27–28 | Deferred | Open and unfrozen. The general noncompact argument for preservation of embedding is outstanding. |
| [Theorem 3, (10)](#corrected-theorem-3) | pp. 6, 8–11 | `Geometry.Submanifold.CurvatureEstimate` | `theorem3_sharp_signed_Icc` holds for $0<\varepsilon\le3$ on $[1,R]$. [Flat disks](../../LeanGeometry/Ilmanen1995/FlatDiskSharp.lean) refute the printed assertion for every larger parameter at sufficiently large radius. |
| [Theorem 4, (11)](#theorem-4) | pp. 6, 11 | `MeanCurvatureFlow.IntegralCurvature` | `theorem4_integral_curvature_via_local_estimate` holds for every positive parameter under (6). Infinite genus gives an infinite upper bound. |

## Theorem 1

Import [`LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker`](../../LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean)
for **Theorem 1(i)–(iii)**. The [degree client](../../test/LeanGeometryTests/IlmanenTheorem1Degrees.lean)
allows an empty initial surface. The [quantitative client](../../test/LeanGeometryTests/IlmanenTheorem1Quantitative.lean)
tests the [joint selection](#quantitative-selection) when the material is nonempty.
Each call starts with (6), actual finite genus, scales and their common weak limit.
The [root client](../../test/LeanGeometryTests/IlmanenRootCompat.lean#L88)
uses the same radii for the comparison immersions and the annular masses.
The earlier interfaces for the [original material manifold](../../test/LeanGeometryTests/IlmanenTheorem1.lean#L97)
are still available.

| Starting data | Declaration in `LeanGeometry.Ilmanen1995` | Choice retained |
| --- | --- | --- |
| Any material, prescribed convergent zoom | [`theorem1_material_cuts_with_degrees`](../../LeanGeometry/Ilmanen1995/Theorem1Degrees.lean) | (i)–(iii) with the p. 21 corrections, all negative-time measures, genus, frontier charts and the actual degrees at exceptional values |
| Nonempty material, prescribed convergent zoom | [`theorem1_quantitative_exhaustion`](../../LeanGeometry/Ilmanen1995/Theorem1Quantitative.lean) | The same conclusions with (22)–(23), the [labeled projection and disk comparison](#material-immersions-and-annuli) for (24), estimates on punctured balls and identification of the filled points, all on one exhaustion |
| (6), finite genus, prescribed convergent zoom | [`theorem1_material_immersion_exhaustion_with_small_projections`](../../LeanGeometry/Ilmanen1995/Theorem1Exhaustion.lean#L171) | One filling and subsequence for (i)–(iii), all negative-time measures and the [immersions and annuli of p. 25](#material-immersions-and-annuli) |
| §4, pp. 20–21, prescribed convergent zoom | [`theorem1_convergent_zoom_branched_shrinker`](../../LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean#L503) | Given scales up to a strict subsequence and the given limit at every negative time |
| pp. 3–4, prescribed weak blowup | [`theorem1_prescribed_weak_blowup_branched_shrinker`](../../LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean#L516) | The given limit, with witnessing scales |
| Any positive scales tending to zero | [`theorem1_slicewise_proper_flow_branched_shrinker`](../../LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean#L529) | A strict subsequence with an extracted limit |
| Integral blowup and selected material slices | [`theorem1_blowup_branched_shrinker`](../../LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean#L197) | A strict subsequence of the selection and the given concentration measure |

The material $M$ is a Hausdorff, second-countable
smooth surface without boundary, with Borel structure. For $T>0$, the smooth flow
$F$ on $[0,T)\times M$ is properly immersed at each time. Its velocity is
the mean curvature vector on $(0,T)$. For a fixed $D\ge0$, the initial area over every ball
of positive radius $r$ is at most $D\pi r^2$, with sheets counted in the
parameter domain. Material and ambient universes are arbitrary and the
ambient space is a finite-dimensional real inner product space. There is
no connectedness, compactness, orientability or embeddedness hypothesis.
The limit support may be empty. The older atlas and smooth-slice
interfaces use a nonempty domain. The [all-material proof](../../LeanGeometry/Ilmanen1995/Theorem1MaterialCuts.lean)
separately handles the empty immersion.

Two literal readings on p. 21 fail for the [same singular cylinder](../../LeanGeometry/Ilmanen1995/CylinderCounterexample.lean).
The initial genus is zero and the area ratio is bounded by eight.
The curvature diverges at $T=1$. The normalized density of the blowup
is one on the time $-1$ cylinder, while the bare mass tends to zero.
The rescaled flow cannot provide times tending to $+1$.
The [client](../../test/LeanGeometryTests/IlmanenCylinderCounterexample.lean)
applies the corrected theorem to the cylinder's own zoom sequence.
For the independently false time prescription in Lemma 8(c), see the
[Brakke continuation and unique limit](../../LeanGeometry/Ilmanen1995/CylinderLemma8.lean)
and the [errata](../../ERRATA.md#ilmanen).

The same $Q,X,f$ serve throughout. $Q$ is a closed discrete subset of
$\operatorname{supp}\nu_{-1}$. Its count in each open ball $B_R(0)$ is
at most $C(D)(R^2+1+16\pi G/2)$, with a [positive constant fixed by $D$](../../LeanGeometry/Ilmanen1995/ConcentrationThreshold.lean#L48).
The natural number $G$ bounds twice the [capped Euler genus](../../LeanGeometry/Ilmanen1995/CompactSurfaceGenus.lean#L191)
of $M$. Taking its actual finite value gives $g(X)\le g(M)$ in the same
convention, as checked in the [finite-genus client](../../test/LeanGeometryTests/IlmanenTheorem1Boundary.lean#L35).

The [proper conformal parametrization](../../LeanGeometry/Ilmanen1995/Theorem1Parametrization.lean#L29)
$f:X\to E$ has range $\operatorname{supp}\nu_{-1}$, and dilation by
$\sqrt{-s}$ gives the support at $s<0$. The parametrized shrinker
equation holds across branch points. Branch values lie in $Q$, which
can contain other points. At every $z\in\operatorname{supp}\nu_{-1}\setminus Q$
the finite fiber counts the normalized density
$\lim_{r\downarrow0}\nu_{-1}(B_r(z))/(\pi r^2)$. The normalizing
denominator and the limit $t_n\to-1$ for rescaled times are the two
[readings of p. 21](../../ERRATA.md#ilmanen) used here.

For a given zoom of scales $k_j$, set $\lambda_n=k_{j(n)}$ and
$H_n(x)=\lambda_n^{-1}(F(T+\lambda_n^2t_n,x)-y)$. The selected times
satisfy $t_n\le-1$ and $0<T+\lambda_n^2t_n<T$. On this single subsequence,
$R_n$ increases strictly to infinity and $r_{n,q}$ decreases strictly
to zero for each $q\in Q$. The [buffer](../../LeanGeometry/Ilmanen1995/ExcisedSliceBuffers.lean#L21)
makes the finitely many active closed holes pairwise disjoint and keeps
them inside the outer ball. The remaining holes miss the closed outer
ball. The comparison in (iii) is

$$
 f^{-1}\!\left(B_{R_n}(0)\setminus Q\right)
 \;\cong\; Y_n =
 H_n^{-1}\!\left(B_{R_n}(0)\setminus\bigcup_{q\in Q}\overline B_{r_{n,q}}(q)\right).
$$

Each $Y_n$ is open in $M$. Its [closure and frontier](../../LeanGeometry/Ilmanen1995/Theorem1Boundary.lean#L70)
are the compact smooth cut with closed outer ball and open holes, and
the image of its manifold boundary. Both sides of the diffeomorphism
are full parameter preimages, including coincident sheets. Multiplicity
one and smooth convergence of the approximating flows are separate questions.

### From single sheets to the global comparison

1. [A common diagonal](../../LeanGeometry/Ilmanen1995/BlowupAtlasDiagonalization.lean#L177)
   for countably many balls and [the overlap argument](../../LeanGeometry/Ilmanen1995/BlowupChartAtlasOverlap.lean)
   for the regular atlas are separate steps. [Nested cuts](../../LeanGeometry/Ilmanen1995/AtlasMaterialCuts.lean#L73)
   keep the same sheet labels and exceptional set. In the
   [atlas data](../../LeanGeometry/Ilmanen1995/BlowupChartAtlasOverlap.lean#L563),
   $\theta(z)$ is the normalized spatial density at time $-1$. The global
   Gaussian density is a separate scalar $d$. The index `tailIdx` records a
   shift. Use the convergence and eventual properties together with the
   nested-cut theorem to obtain regular components on the required tail.
2. On a compact window away from $Q$, [controlled normal lifts](../../LeanGeometry/Ilmanen1995/ControlledAtlasLifts.lean#L76)
   fix chart margins, speed bounds and labels before the final error budgets.
   [Disjoint enlarged disks](../../LeanGeometry/Ilmanen1995/ActiveChartDisks.lean#L51)
   leave complete annuli in the lift domain. Their [material diameters](../../LeanGeometry/Ilmanen1995/ControlledAtlasLifts.lean#L34)
   are controlled even for thin annuli.
3. [Prescribed fillings](../../LeanGeometry/Ilmanen1995/LiftedDiskFilling.lean#L182)
   agree on outer collars. [Coverage by labels](../../LeanGeometry/Ilmanen1995/AtlasMaterialImage.lean#L73)
   and [gluing](../../LeanGeometry/Ilmanen1995/AtlasFilledComparison.lean#L66)
   give a smooth comparison covering both complete compact preimages.
   Balls about limit centers protect the label argument. Balls about
   material centers localize possible losses of derivative control.
4. [Regular windows](../../LeanGeometry/Ilmanen1995/RegularRadiusWindows.lean#L125)
   precede the choice of slice. [Choose and adjust all levels](../../LeanGeometry/Ilmanen1995/ExcisedSliceAdjustments.lean#L80)
   after seeing the material balls. The same levels are regular for the
   original material maps and the chosen filling. The [first comparison](../../LeanGeometry/Ilmanen1995/ExcisedSliceDiffeomorphism.lean#L47)
   cuts holes of positive radii on both sides.
5. [Stretch the punctured ends](../../LeanGeometry/Ilmanen1995/AtlasEndComparison.lean#L38)
   and [extract the indices with their cuts](../../LeanGeometry/Ilmanen1995/ExcisedSliceDiffeomorphism.lean#L167).
   The [final assembly](../../LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean#L131)
   uses a small smooth model for the lift construction and returns to $M$
   before cutting. The atom predicate for the same measure and threshold
   identifies $Q$ in both models. The genus proof uses subsurface transfer
   and puncture filling independently of the final cut diffeomorphism.

### Quantitative selection

Fix the initial bound $D$. The [joint theorem](../../LeanGeometry/Ilmanen1995/Theorem1Quantitative.lean)
chooses $C_1,C_2>0$ and an enlarged numerical bound $D'\ge D$
before the surface, flow, scales or limit. The enlargement fixes the
threshold $e$ and the constant in the count of $Q$. The Gaussian density
still lies in $[0,D]$. The [selection](../../LeanGeometry/Ilmanen1995/QuantitativeSelection.lean)
uses the same selected immersions, limit varifold $W$, curvature measure
$\Lambda$, regular atlas, identification with $f^{-1}(Q^c)$ and filled surface.

* For (22) and (23), fix $0<\varepsilon\le e$, $p$ in the support,
  $R>0$, $0<r\le\varepsilon/R$ and $B_r(p)\subset B_R(0)$.
  If $\Lambda(B_r(p))<\varepsilon^2$, the
  [marked components](../../LeanGeometry/Ilmanen1995/QuantitativeBalls.lean)
  give a radius $r/4<s<r/2$. Their limiting varifolds sum to the full
  restriction of $W$ to $B_s(p)$. The local extraction can depend on
  the ball. At every $p\notin Q$ in the support the mass test holds
  for all sufficiently small radii at $\varepsilon=e$.
* At $\sigma=1/819200$, the [disk estimates](../../LeanGeometry/Ilmanen1995/UniformGraphDisks.lean)
  hold on $B_{\sigma s}(p)$ for each label meeting this smaller ball.
  They bound $\sup |u|/r$, $\sup |Du|$, $r(\sup |Du|)^2$ and
  $r\sup |D^2u|$ together by $C\varepsilon$. The graph parametrizes the
  entire intersection of that sheet with the smaller ball. Only
  labels through a point count toward its density. See the
  [two readings of the exponent](../../ERRATA.md#ilmanen).
* For Lemma 12, replace the mass test by
  $\Lambda(B_r(q)\setminus\{q\})<\varepsilon^2$ at any center $q$.
  Each connected material component over the punctured half-ball
  is an embedded disk with a unique closest point or a punctured
  disk with no critical radial level. For $q\in Q$ the
  [second case](../../LeanGeometry/Ilmanen1995/UniformFilledHalfBall.lean)
  has a unique added point on the same $X$. Its positive chart index
  $\kappa$ is the absolute winding at every interior level and the
  density of that end at $q$. The area up to radius $0<a\le r/2$
  differs from $\kappa\pi a^2$ by at most $C_2\varepsilon^2(2a)^2$.

The [cylinder application](../../LeanGeometry/Ilmanen1995/CylinderAllCenters.lean)
uses arbitrary positive null scales, $Q=\varnothing$ and
$\Lambda=\nu_{-1}/2$. Its disk estimate holds at every support point
for $0<r\le\varepsilon/(\lVert p\rVert+4)$.

### Material immersions and annuli

In the [flow theorem](../../LeanGeometry/Ilmanen1995/Theorem1Exhaustion.lean#L171)
the initial mass in (6) is the integral of the cardinality of each fiber
against $\mathcal H^2$. The [area formula](../../LeanGeometry/Ilmanen1995/SlicewiseArea.lean)
identifies it with induced material area. The hypothesis on the twice-capped
genus is finiteness. The conclusion compares its actual values on $X$ and
$M$. For **every** $s<0$ the [whole measure](../../LeanGeometry/Ilmanen1995/BranchedShrinkerMass.lean#L54)
is $\mathcal H^2$ weighted by the fiber count of $\sqrt{-s}\,f$.
[Normalized density](../../LeanGeometry/Ilmanen1995/BranchedShrinkerMass.lean#L81)
equals that count outside $\sqrt{-s}\,Q$. At each $q\in Q$ the
[time $-1$ density](../../LeanGeometry/Ilmanen1995/Theorem1Degrees.lean)
equals the sum of the chart indices over the finite fiber.

Write $W_n=B_{R_n}(0)\setminus\bigcup_{q\in Q}\overline B_{r_{n,q}}(q)$.
The [matched comparisons](../../LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean#L254)
first identify $Y_n=H_n^{-1}(W_n)$ with $V_n=f^{-1}(W_n)$ by $e_n$,
then identify $V_n$ with the punctured preimage in (iii).
The $V_n$ exhaust $f^{-1}(E\setminus Q)$ with compact closure inside each
later domain. Pulling the inclusions back by $e_n$ gives
[coherent smooth open embeddings](../../LeanGeometry/Ilmanen1995/MaterialExhaustion.lean#L30)
between the $Y_n$. They preserve the inner products induced by
$\iota_n=f\circ e_n$ and eventually identify the full preimages under
$\iota_n$ of any given compact set disjoint from $Q$. At every point
of the support outside $Q$ the fiber size eventually equals
$\theta$. The metric statement concerns the **open interiors** with
these comparison immersions. It implies no convergence of the physical
metrics induced by $H_n$. The [frontier charts](../../LeanGeometry/Ilmanen1995/MaterialFrontierChart.lean#L105)
on the original material manifold describe the open part, closure and
frontier by $x_1>0$, $x_1\ge 0$ and $x_1=0$ in one smooth coordinate system.

For each $q\in Q$, the [regular atlas](../../LeanGeometry/Ilmanen1995/AtlasAnnularMass.lean#L46)
supplies a radius on which its punctured preimage is a finite disjoint
union of open annuli. The [inclusion into the conformal filling](../../LeanGeometry/Ilmanen1995/Theorem1Parametrization.lean#L99)
preserves the map on each annulus. Isolation of $q$ excludes every
added center from that punctured preimage. Choose the [cuts below these radii](../../LeanGeometry/Ilmanen1995/ExcisedSliceDiffeomorphism.lean#L88)
before fixing the [comparison immersions](../../LeanGeometry/Ilmanen1995/MaterialExhaustion.lean#L67).
For **every** $n$ and every closed hole meeting the closed outer ball,
[the resulting decomposition](../../LeanGeometry/Ilmanen1995/Theorem1Parametrization.lean#L83)
works on the very same $X$ and $f$ for all $0<\rho\le r_{n,q}$.
There are open embeddings $\psi_i$ of the punctured unit disk onto
the annuli, with $\lVert f(\psi_i(z))-q\rVert=\rho\lVert z\rVert$.
Each $f\circ\psi_i$ is proper over the punctured ball. Its contribution
to $\nu_{-1}$ there is $\mathcal H^2$ weighted by its own measurable
fiber count. These measures sum to the restriction of $\nu_{-1}$,
even for overlapping images. The radial charts need not be conformal.

The proof uses coherent sheet labels, corrected lifts and disk fillings.
For (24), [moving-normal retractions](../../LeanGeometry/Ilmanen1995/AtlasGenusNormalBundleRetraction.lean#L91)
[agree near a common atlas point](../../LeanGeometry/Ilmanen1995/AtlasGenusLocalNormalLift.lean#L455).
On the actual material cuts,
[local nearest-point formulas](../../LeanGeometry/Ilmanen1995/WholeProjectionComparison.lean)
hold in their labeled neighborhoods. The [two homotopies](../../LeanGeometry/Ilmanen1995/ProjectionRestriction.lean)
share the intermediate map. The first stays fixed on the frontier and
outside the exceptional disks. On disjoint enlarged disks the raw image
is the whole disk filled by the diffeomorphism. Total diameters in both
the material comparison and the immersion can be made small. The second
map matches the open and closed cuts, hence the frontiers, with small
tracks. Its restriction under one atlas inclusion is the comparison used
on every material interior. These statements concern the selected
enlargements. They do not identify the raw image of each individual
unmodified Simon disk with its replacement.
The [quantitative selection](#quantitative-selection) proves Lemma 12
on the prescribed half-ball. It derives the measure and index from the
immersion. The earlier [trimming lemma](../../LeanGeometry/Ilmanen1995/AnnularEndDecomposition.lean#L650)
allows separate end measures and indices and is unnecessary here.
See the [winding coefficient on pp. 26–27](../../ERRATA.md#ilmanen).

## Corrected Theorem 3

Import `LeanGeometry.Geometry.Submanifold.CurvatureEstimate`.
The largest positive parameter range valid in (10) for **all** surfaces
and **all** outer radii is $0<\varepsilon\le 3$. Keep the printed
$D'=\sup_{1\le s\le R}\mu(F^{-1}(B_s(y)))/(\pi s^2)$, genus term
and subtraction of $8\pi$ per component. The earlier interval
$(0,R]$ can increase the supremum. The
[annular proof](../../LeanGeometry/Ilmanen1995/AnnularLocalCurvatureEstimate.lean)
uses exactly $[1,R]$ and gives the earlier variant by comparison.

For $0<\varepsilon\le 1$, use the absorption argument of pp. 8–11.
For $1\le\varepsilon\le3$, apply a [density estimate](../../LeanGeometry/Ilmanen1995/SharpCriticalDensity.lean)
at a point of each component $A$ meeting the open unit ball. A ball
of radius $R-1$ there fits inside the outer ball. On that
[whole component](../../LeanGeometry/Ilmanen1995/RelativeSharpDensity.lean),

$$
8\pi\le \int_A |H|^2\,d\mu + 8\mu(A)/(R-1)^2 .
$$

Properness gives finitely many such components. [Sum](../../LeanGeometry/Ilmanen1995/SharpComponentSum.lean)
and take $s=R$ in $D'$. This bounds the component term even without
the genus term. The [flat-disk family](../../LeanGeometry/Ilmanen1995/FlatDiskSharp.lean)
shows that $\varepsilon>3$ fails whenever $R>2\varepsilon/(\varepsilon-3)$.
The [radius-two test](../../test/LeanGeometryTests/IlmanenFlatDiskCounterexample.lean)
also checks $\varepsilon=13$. See the [calculation](../../ERRATA.md#ilmanen).
The sharpness claim concerns the parameter with the other constants fixed.

The main result takes a $C^3$ immersion of a surface without boundary into an open ball of radius $R\gt 1$, proper as a map to that ball. The ambient space is any finite-dimensional real inner product space. The material surface may be empty. Induced area counts preimages. No flow equation is required.
The correction counts components of the **whole surface** meeting the unit ball. Twice the [capped genus](../../LeanGeometry/Ilmanen1995/CompactSurfaceGenus.lean#L188-L199) uses the supremum of the nonnegative part of $2c-b-\chi$ on compact $C^2$ subsurfaces with mod-2 Euler characteristic and $c$ components and $b$ boundary components. A general equivalence with gluing disks is outside this result.

| Declaration in `LeanGeometry.Ilmanen1995` | Scope |
| --- | --- |
| [`theorem3_sharp_signed_Icc`](../../LeanGeometry/Ilmanen1995/SharpSigned.lean) | The printed signed inequality up to 3, with finite inner integral and possibly infinite right side. |
| [`theorem3_sharp_real_Icc`](../../LeanGeometry/Ilmanen1995/SignedFinite.lean) | Ordinary real form with finite outer mean curvature energy, genus and area ratio. The [client](../../test/LeanGeometryTests/IlmanenSignedFinite.lean) uses the endpoint. |
| [`theorem3_sharp_Icc`](../../LeanGeometry/Ilmanen1995/SharpTheorem3.lean) | Stronger nonnegative rearrangement, with the positive part of $1-\varepsilon$ and component term on the left. |
| [`theorem3_range_iff_Icc`](../../LeanGeometry/Ilmanen1995/Theorem3Range.lean) | Equivalence for that rearrangement over surfaces and ambient spaces in `Type`. The sufficient theorems are universe polymorphic. [Public client](../../test/LeanGeometryTests/IlmanenTheorem3Range.lean). |
| [`FlatDisk.AtRadius.theorem3_sharp_counterexamples`](../../LeanGeometry/Ilmanen1995/FlatDiskSharp.lean) | Simultaneous failures of the signed and rearranged forms for every larger parameter. [Client](../../test/LeanGeometryTests/IlmanenFlatDiskSharp.lean). |
| [`correctedLocalCurvatureEstimate_of_smoothImmersion_Icc`](../../LeanGeometry/Ilmanen1995/AnnularLocalCurvatureEstimate.lean) | Constructs the geometric data from the immersion using only the printed area-ratio interval $[1, R]$ (`materialImmersionAnnularAreaRatio`). |
| [`correctedLocalCurvatureEstimate_Icc`](../../LeanGeometry/Ilmanen1995/AnnularLocalCurvatureEstimate.lean) | Real-valued chart version using only `[1, R]` area control. |
| [`correctedLocalCurvatureEstimate_extended_Icc`](../../LeanGeometry/Ilmanen1995/AnnularLocalCurvatureEstimate.lean) | Extended chart version using only `[1, R]` area control. |
| [`correctedLocalCurvatureEstimate_of_smoothImmersion`](../../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean#L113) | Earlier `(0, R]` interface preserved for compatibility (also recovered via `correctedLocalCurvatureEstimate_of_smoothImmersion_via_Icc`). |
| [`RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate`](../../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean#L43) | Real-valued chart version under finite bounds on energy, `(0, R]` area ratio and capped genus. |
| [`RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate_extended`](../../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean#L91) | Extended `(0, R]` chart version. |

The earlier estimates below the sharp-range results use $0<\varepsilon\le1$. The [chart versions](../../LeanGeometry/Ilmanen1995/RelativeImmersedSurfaceSlice.lean#L27) require nonempty material because they supply inverse maps. Equation (9) is used on regular spherical cuts. The reviewed scope does not include a separate theorem for arbitrary compact immersions.
[PR #5](https://github.com/FilSid/LeanGeometry/pull/5) · [Empty surface and disk clients](../../test/LeanGeometryTests/IlmanenSmoothImmersion.lean#L126-L156) · [Direct module](../../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean)

## Theorem 4

Import `LeanGeometry.MeanCurvatureFlow.IntegralCurvature`.

The [proof from (6)](../../LeanGeometry/Ilmanen1995/Theorem4LocalEstimate.lean#L64)
follows p. 11. It applies [corrected (10) at scale $r$](../../LeanGeometry/Ilmanen1995/ScaledLocalCurvature.lean#L102)
with ratio control on $[r,2r]$ and $0<\varepsilon\le 1$.
The [integrated Gaussian defect](../../LeanGeometry/Ilmanen1995/DoubledBallDissipation.lean#L69)
uses pole $(y,t+r^2)$ on the doubled spatial ball and the same interval
$[t-r^2,t)$. The [time average](../../LeanGeometry/Ilmanen1995/CurvatureParameterAverage.lean#L18)
retains the parameter. With finite genus, $\varepsilon=1/2$ proves
finiteness before taking the real integral. The sign gives the bound
for $\varepsilon>1$. Equation (11) thus holds for every positive
parameter, even when $t=T=r^2$. Infinite global genus gives an infinite
right side in the extended inequality.
The earlier [stronger estimate](../../LeanGeometry/Ilmanen1995/UnrestrictedIntegralCurvature.lean)
with full coefficient on the left and the [local real variant](../../test/LeanGeometryTests/IlmanenTheorem4.lean)
under a uniform finite doubled-ball genus bound remain available.

## Independent review and applications

The statements refer to the 37-page Preliminary Version cited above.
R1 recorded the expected hypotheses, conclusions and joint choices before
reading the Lean candidates. R1 then tested the statements, recorded the
judgment and compared it with earlier reviews. The review of development
revision `8ee735fb370cb07a210ec6bcf8c35d126f34c954` covered all three
theorems, the cylinder at extinction, the prescribed scales, the material
components, the degrees and the sharp signed range. Seven independent
clients made 211 assertion and axiom checks, including repeated dependencies.

| Result | What the reviewer checked | Registered applications |
| --- | --- | --- |
| Theorem 1 | One selection and filling works for (i)–(iii). The two p. 21 corrections are necessary. Empty material has its own case. The full selection identifies density with the sum of the indices. | [Degrees](../../test/LeanGeometryTests/IlmanenTheorem1Degrees.lean), [uniform estimates](../../test/LeanGeometryTests/IlmanenTheorem1Quantitative.lean), [cylinder](../../test/LeanGeometryTests/IlmanenCylinderCounterexample.lean) |
| Theorem 3 | The signed estimate keeps the printed area interval, constants and component term. Each parameter above three fails on sufficiently large flat disks. | [Parameter range](../../test/LeanGeometryTests/IlmanenTheorem3Range.lean), [flat disks](../../test/LeanGeometryTests/IlmanenFlatDiskSharp.lean) |
| Theorem 4 | The proof uses (6) and the local estimate at the doubled radius. It covers both time endpoints and all positive parameters. | [Local estimate and real integrals](../../test/LeanGeometryTests/IlmanenTheorem4LocalEstimate.lean), [extended estimate](../../test/LeanGeometryTests/IlmanenTheorem4.lean) |

The delivery branch starts at `6f33a433`. At the [initial delivery revision](https://github.com/FilSid/LeanGeometry/commit/22208ba9c2f1b55ba8c365cfac4bded46f054713)
all 475 selected library files, including the topic entries, matched R1's
reviewed revision byte for byte. The compatibility imports, test registry
and [axiom audit](../../test/independent/IlmanenFlowAxioms.lean) are scoped
to this delivery. The [root client](../../test/LeanGeometryTests/IlmanenRootCompat.lean)
retains the same applications of Theorems 1 and 4. Theorem 2 has no claim
in this release. The results on local embedded sheets and annular ends
used by Theorem 1 remain among its dependencies.

The [revised proof](https://github.com/FilSid/LeanGeometry/commit/c842c8a3292d8c7e8f957e8b1e02f8fe694d2fbc)
changes just [one step](../../LeanGeometry/Ilmanen1995/MaterialImmersionTower.lean#L74-L84)
among those files. The chain rule and Tau Ceti's
[`mfderiv_subtype_val_injective`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/VectorBundle/Tangent/Basic.lean#L874-L877)
give injectivity on the open material cuts without a new direct Qin import.
Independent reviewer `review_immersion` read pp. 24–25 before inspecting
either proof, tested both and checked the [caller](../../LeanGeometry/Ilmanen1995/MaterialExhaustion.lean#L85-L89).
The reviewer confirmed that the same comparisons preserve the induced
inner products on the interiors. The [registered client](../../test/LeanGeometryTests/IlmanenMaterialImmersionTower.lean)
still applies without extra hypotheses. The types and local definition
dependencies of the tower and both Theorem 1 entry points in the coverage
table agree with the original build.

The revised library and registered test roots passed a strict incremental
build with 24,615 jobs. The scope audit covered 23,371 declarations in
1,392 modules. The whole library audit covered 38,355 declarations in 2,367 modules, including
23,704 private declarations. Both reported only `propext`, `Classical.choice`
and `Quot.sound`. Both counts fell by one because Tau Ceti now supplies
`TopologicalSpace.Opens.inclusion.congr_simp` instead of Lean generating it
in the tower module. The hosted check on the proposed merge is separate.

This work builds on [Kailin's development branch](https://github.com/lkl-lu/LeanGeometry/commit/b4c31e82ad831c30584b0b8a66a72a17a0d834c6)
and the [earlier submission](https://github.com/FilSid/LeanGeometry/pull/29),
which contributed the annular estimate, space-time bounds and foundations
for filling the punctures.

## Shared foundations

These results keep their names in `LeanGeometry.Ilmanen1995`. Each original
import still exports the declarations moved from it. Use the subject paths
below to avoid loading the paper proofs.

| Original modules under `Ilmanen1995` | Subject modules and preserved scope |
| --- | --- |
| [MaterialSecondFundamental](../../LeanGeometry/Ilmanen1995/MaterialSecondFundamental.lean) | [SecondDerivative](../../LeanGeometry/Analysis/Calculus/SecondDerivative.lean) gives `fderiv₂_chart_comp` for real normed spaces. |
| [VectorFirstVariation](../../LeanGeometry/Ilmanen1995/VectorFirstVariation.lean) | [MeanCurvature](../../LeanGeometry/Geometry/Submanifold/MeanCurvature.lean) takes the full normal trace. [Chart](../../LeanGeometry/Geometry/Submanifold/Variation/Chart.lean) gives divergence, cutoff variation, density regularity and evolution with arbitrary velocity. [ChartArea](../../LeanGeometry/MeanCurvatureFlow/ChartArea.lean) specializes to velocity equal to the mean curvature vector. |
| [SurfaceVarifold](../../LeanGeometry/Ilmanen1995/SurfaceVarifold.lean), [LowDefectSurfaceSlice](../../LeanGeometry/Ilmanen1995/LowDefectSurfaceSlice.lean) | [Surface](../../LeanGeometry/GMT/Varifold/Surface.lean) gives two-plane projections, normal displacement and material mass with multiplicity. |
| [MaterialVarifoldFirstVariation](../../LeanGeometry/Ilmanen1995/MaterialVarifoldFirstVariation.lean), [WeakVarifoldFirstVariation](../../LeanGeometry/Ilmanen1995/WeakVarifoldFirstVariation.lean), [StaticShrinkerSpatialTangents](../../LeanGeometry/Ilmanen1995/StaticShrinkerSpatialTangents.lean) | [SurfaceVariation](../../LeanGeometry/GMT/Varifold/SurfaceVariation.lean) defines the projection trace and first variation. Stationarity tests every compactly supported C¹ ambient vector field. |
| [IntegralSurfaceVarifold](../../LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean), [StrongTangentOfLowDefect](../../LeanGeometry/Ilmanen1995/StrongTangentOfLowDefect.lean), [StrongTangentProjectionPatches](../../LeanGeometry/Ilmanen1995/StrongTangentProjectionPatches.lean) | [Surface tangency](../../LeanGeometry/GMT/Rectifiable/Surface.lean) distinguishes the relative cone condition with two-sided density bounds from control of all secants. [IntegralSurface](../../LeanGeometry/GMT/Varifold/IntegralSurface.lean) uses the former. [SurfacePatches](../../LeanGeometry/GMT/Rectifiable/SurfacePatches.lean) uses the latter to construct a countable Lipschitz cover. |
| [BrakkeTestSlope](../../LeanGeometry/Ilmanen1995/BrakkeTestSlope.lean) | [SquaredCutoff](../../LeanGeometry/MeanCurvatureFlow/Brakke/SquaredCutoff.lean) proves the pointwise bound even at cutoff zeros. The integrated bound assumes the derivative formula. |

Compare the [old](../../test/LeanGeometryTests/IlmanenChartLegacy.lean) and
[new](../../test/LeanGeometryTests/ChartFoundations.lean) chart clients,
the [old](../../test/LeanGeometryTests/IlmanenFoundations.lean) and
[new](../../test/LeanGeometryTests/SurfaceFoundations.lean) surface clients,
and the [root import](../../test/LeanGeometryTests/GeometryRoot.lean).
