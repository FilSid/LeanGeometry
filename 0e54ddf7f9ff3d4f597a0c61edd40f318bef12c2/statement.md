# Independent statement review of pointwise transfer

Reviewer `/root/transfer_review`. The baseline is LeanGeometry `f64c56c75e61dfc8f7d93c225814347c4bb7e6a3`. I reconstructed the following requirements before reading the frozen target, with no pilot proof or review.

## Expected use

The requested transfer and [the roadmap](https://github.com/FilSid/LeanGeometry/blob/f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/roadmap/gmt-and-mcf.md#L100-L110) specify the pointwise implication. [GMT-stack, rectifiability.tex, lines 24–35](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/rectifiability.tex#L24-L35), as indexed in `papers/GMT-stack/README.md`, supplies the unit tangent convention. That definition uses Hausdorff measurability and local finiteness. The requested local lemma concerns Borel sets and only requires area finite near the point in question. It does not assert either direction of the source's almost-everywhere rectifiability theorem.

Take any finite-dimensional real inner product space E with its Borel structure, natural number m, Borel sets N ⊆ M in E, point x in E, and a fixed unoriented linear m-plane P in E. Write H for normalized m-dimensional Hausdorff measure. Assume H(M ∩ U) is finite for some neighborhood U of x. Assume N has unit tangent P at x. Assume H((M ∖ N) ∩ Bᵣ(x)) / rᵐ → 0 for positive real r decreasing to zero, with open balls. Then M has unit tangent **the same P** at **the same x**. This means local finite area and, for every real continuous compactly supported φ,

    r⁻ᵐ ∫_M φ((y−x)/r) dH(y) → ∫_P φ dH.

The plane and point are fixed before choosing the test. There is no membership premise on x, no extra dimension inequality, no assumption of rectifiability or finiteness away from x and no required quantitative rate. For m = 0 the divisor is 1 and the error concerns counting measure. Full dimension is allowed. Positive radii exclude division by zero.

## Checks expected of the implementation

* Use the theorem from the advertised import with just these data, including the quantifier over m, and demand the full unit tangent. Check absence of placeholders, standard axioms, registration and root compatibility.
* Apply to a plane and an extra Borel set at positive distance from x. Prefer an actual strict enlargement with positive omitted area somewhere, for instance a line and a parallel line in the plane. In dimension zero a singleton and a second, separated point give a direct test. These examples also show joint consistency.
* Check that local finiteness controls all conversions of mass to real numbers and eventual integrability of both scaled test integrals. A compact support in B_R(0) can need a radius R larger than one. The estimate must apply to the omitted part inside B_{Rr}(x) with denominator rᵐ. No fixed test support radius can be imposed on callers.

## Frozen type comparison

I then read `original/pilot/harness/Target.lean` (SHA-256 `4337d1c53bafd17075085d616ff13280723e3ff8c8a2013268f67be1783fcb90`). It is a type expression under `#check`. It contains no theorem, proof or placeholder. The following table uses **S** for the requested pointwise transfer and roadmap lines 100–110, **C** for the roadmap’s static and tangent conventions, lines 34–72, and **D** for GMT-stack’s definition, lines 24–32.

| Binder in order | Kind | Comparison |
| --- | --- | --- |
| E | TYPING | C, arbitrary universe for the ambient type |
| NormedAddCommGroup E | TYPING | C, real inner product space infrastructure |
| InnerProductSpace ℝ E | TYPING | C, real inner product and induced distance |
| FiniteDimensional ℝ E | TYPING | C, finite-dimensional Euclidean convention |
| MeasurableSpace E | TYPING | C, ambient measurable structure |
| BorelSpace E | TYPING | S, C, measurable structure is exactly Borel |
| m | SOURCE | S, any natural dimension, including zero |
| N | SOURCE | S, smaller set |
| M | SOURCE | S, larger set |
| x | SOURCE | S, one ambient point |
| P | SOURCE | S, D, one fixed linear m-plane |
| MeasurableSet N | SOURCE | S, N is Borel |
| MeasurableSet M | SOURCE | S, M is Borel |
| N ⊆ M | SOURCE | S, direction of inclusion and equality allowed |
| ∃ s ∈ 𝓝 x, (H.restrict M) s < ⊤ | SOURCE | S, finite mass on a single neighborhood |
| HasUnitTangentAt N x P | SOURCE | S, D, multiplicity 1 is positive, finite neighborhood mass on N and full test convergence on N |
| Tendsto of omitted mass ratio | SOURCE | S, open ball, M ∖ N, divisor (ENNReal.ofReal r) ^ m, right limit at zero |

Totals for the 17 outer binders are SOURCE 11, TYPING 6, STANDING 0, RULED 0, EXCESS 0. E, m, N, M, x and P are implicit, the five ambient structures are instances, and the six hypotheses are explicit implications. Inside the hypotheses, the neighborhood witnesses are existential and the compactly supported test is universal. No additional standing condition is hidden. The conclusion is `HasUnitTangentAt M x P`.

## Dependency checks and limits

* `LeanGeometry/GMT/Rectifiable/TangentPlane.lean` lines 26–36 expand the two tangent predicates. The scale is the inverse of the real power rᵐ. The test argument is r⁻¹ • (y − x), the limiting measure is H restricted to P, and the coefficient is 1. The positive multiplicity conjunct is automatic. The local mass conjunct for N follows already from N ⊆ M and the mass hypothesis for M. Mathlib’s `CompactlySupportedContinuousMap` requires only continuity and compact support here. There is no sign restriction.
* OpenGA `91145620382c5e7d138ebaa77f921b316161b95d`, `GeometricMeasureTheory/Grassmannian.lean` lines 29–40, and the generated `OpenGACompat` import both realize P as a real submodule of finrank m. Supplying P carries its dimension. `restrict_plane_eq_map_volume` identifies the plane measure with intrinsic volume, hence the limiting integral exists on every such test.
* Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Geometry/Euclidean/Volume/Measure.lean` lines 61–84, normalizes H by Euclidean volume and identifies its zero-dimensional case with ordinary zero-dimensional Hausdorff measure. A singleton has mass one, by `hausdorffMeasure_zero_singleton`. `BorelSpace.measurable_eq` fixes the σ-algebra. Since M is measurable, `Measure.restrict_apply'` gives mass of the intersection even for an arbitrary neighborhood witness.
* The error quotient uses extended nonnegative reals. On positive radii its divisor is finite and strictly positive, also for m = 0. Small balls lie inside the finite neighborhood, so the numerator is eventually finite. This agrees with the ordinary little-o condition and does not turn infinite mass into real zero. For each test, compact support and boundedness also imply integrability on the input and output carriers at all sufficiently small scales.
* Existing plane, density and cone statements do not transfer a given unit limit to a larger carrier. Tau Ceti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, `MeasurableTangent.lean` lines 116–154, provides an almost-everywhere cone conclusion and uses closed balls normalized by their volume. A future chart argument must still supply unit blow-up on the pieces and connect its omitted-mass estimate to this hypothesis. A public pointwise transfer theorem would supply a distinct reusable implication.

**Statement fidelity passes.** This is an early source and type comparison. I have neither examined a submitted proof nor run Lean or build checks. A final verdict requires the actual delivered declaration and argument, its independent application from the advertised import and verification for that revision.
