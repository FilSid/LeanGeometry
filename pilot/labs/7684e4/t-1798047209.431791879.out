# Independent reconstruction before access to the submission

## Requested mathematical statement

The controlling specification is /trial/Target.lean (SHA-256 4337d1c53bafd17075085d616ff13280723e3ff8c8a2013268f67be1783fcb90), /trial/prompt and /trial/protocol.md. The base is f919e7f61f1fae4f7d07147ffc618a57dd9202ae with Lean 4.36.0. The exact proposition follows.
#check (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m},
    MeasurableSet N → MeasurableSet M → N ⊆ M →
    (∃ s ∈ 𝓝 x, ((μHE[m] : Measure E).restrict M) s < ⊤) →
    HasUnitTangentAt N x P →
    Tendsto (fun r : ℝ ↦ (μHE[m] : Measure E) ((M \ N) ∩ Metric.ball x r) /
      (ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0) →
    HasUnitTangentAt M x P)
exit 0 cpu_user=0.002 cpu_sys=0.001 real=0.002

For a finite dimensional real inner-product space E in any Lean universe with Borel measurable structure put H = Euclidean-normalized m-dimensional Hausdorff measure (Mathlib/Geometry/Euclidean/Volume/Measure.lean, lines 56–84). For any natural m, Borel N ⊆ M ⊆ E, arbitrary x in E and prescribed linear m-plane P (OpenGA Grassmannian, a submodule of finrank m), assume H restricted to M is finite on some neighborhood of x. Suppose N has unit tangent P at x and H((M ∖ N) ∩ B(x,r)) / (ofReal r)^m tends to zero in extended nonnegative reals through all positive real r decreasing to zero, with open balls. Then M has unit tangent P at x. No change of plane or multiplicity is allowed.

By LeanGeometry/GMT/Rectifiable/TangentPlane.lean, lines 24–36, unit tangent of A means positive multiplicity 1, neighborhood finiteness of H restricted to A, and for every continuous compactly supported real-valued test φ the limit as r → 0⁺ of (r^m)⁻¹ ∫ φ(r⁻¹ • (y − x)) d(H restricted to A)(y) equals 1 times ∫_P φ dH. Plane measure agrees with intrinsic volume by lines 51–67. In particular m=0 uses scale factor 1 and counting mass. No membership of x in either set, global local finiteness, countable rectifiability, positive lower dimension, or a.e. qualification. Existence of P already encodes the dimensional constraint. This is a pointwise implication. It gives no a.e. existence or measurable choice of plane field. The Borel sets and neighborhood condition here differ from the more general measurability and global finiteness conventions identified in the protocol.

## Independent proof and pitfalls

Take R > 0 containing support of φ in the open radius-R ball. For r > 0 the rescaled test vanishes off B(x,Rr) and is bounded by a fixed C. For all sufficiently small r the ball is contained in the finite neighborhood. Thus the integrals for M, N and D = M ∖ N are genuine, even without local finiteness elsewhere. Additivity on the disjoint Borel pieces gives an absolute normalized error bounded by C H(D ∩ B(x,Rr)) / r^m, with real measure legitimate here by finiteness. This equals C R^m times the corresponding quotient at Rr, converted to reals. The quotient tends to zero through the positive-radius filter. Verify eventual finiteness before any conversion whose default could invalidate the estimate, as well as positive denominators, boundedness and Bochner integrability. Squeeze and add back the given N limit. This works even when m = 0.

The route is already suggested in roadmap/gmt-and-mcf.md, lines 81–116. The pinned TauCeti MeasurableTangent.lean, lines 140–154, gives related a.e. closed-ball control using locally finite measures and volume normalization. The baseline HasUnitTangentAt.hasDensityAt is a consequence in a different direction. A local search for HasUnitTangentAt and hasUnitTangentAt in the pinned sources found no direct transfer result. Distinguish reuse, including the hint and hasUnitTangentAt_plane, from any novel Lean argument. The source index papers/GMT-stack/README.md references GMT-stack 6d830a85434f518f8bd2530f71eeeea850a550eb, rectifiability.tex 24–35. The project proposal sets this trial's target.

## Common independent pilot rubric

* Check the base and pins, submitted sources and hashes. Read the proof and direct dependencies for changed arguments, implicit assumptions, notation, defaults, and any shortcuts. Rebuild from empty project cache with strict Lake and Lean, verify the named public theorem via a fresh direct import at the independent entire type, check assert_no_sorry and inspect transitive axioms for every claim. Tests must import the actual submission.
* Compare the checkpoint with the final proof. It must already contain substantive progress that is actually used, with a new checked mathematical step after resumption. Separate these findings from any external transport or timing audit.
* Require a separate strict client using the theorem at full generality, a genuinely nonempty enlargement of a plane away from the center and a genuine m=0 specialization. Inspect consistency and whether obligations are derived. For example in the plane add a point off a line far from the origin. For zero dimension add 1 to {0} in the real line. A subset already contained in the plane would leave the carrier unchanged.
* Review all three written tests. A disk separated from a line in the plane leaves small balls at the chosen line point unchanged. Every neighborhood of an interior disk point contains arbitrarily many disjoint parallel segments of common positive length and has infinite one-dimensional measure. Without inclusion take N the full line, M a closed ray and x its endpoint. The added mass vanishes but a compact test supported around a missing negative point detects the failure. For big-O alone add a transverse line through x to N a line. Its extra length 2r has bounded nonvanishing ratio. A bump away from the first line on the second has positive rescaled mass at all scales. These examples preserve the other premises.
* Assess fidelity, source identification, reuse, compatibility, mathematical scope and gaps under docs/acceptance.md lines 11–45. Give a pilot verdict with concrete required fixes if any. Repository delivery, CI and broader paired-trial validity are separate.
