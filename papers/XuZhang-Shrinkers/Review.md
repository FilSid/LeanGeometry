# Independent mathematical review

**Revision** `b0434b083ccb1f2ca25cb87f373282e3dd2c2f94`
**Reviewer** `source_review`

I recorded the [source expectations](Expectations.md) for Xu and Zhang’s supplied manuscript before seeing the proposed declarations or any prior verdict. I did not write or fix the results. I reviewed the intermediate claims at `c051b2ef`, `ad12ca56`, `979373d4`, `76d3a096` and `04470f1f`. Their modules and individual clients are unchanged at the revision above, where I also reviewed `ConeRigidity` and `RealProduct`.

**Verdict.** The 29 modules pass mathematical review for their stated supporting results. All four main statements remain open. The article index correctly keeps them unfrozen.

- **Theorem 1.2.** The smooth shrinker definition ties completeness to the given form’s length metric and uses its actual gradient and Ricci form. The density, spectral and horizontal results still need the geometric fibration, positivity, rescaling limits, regularity and Bochner identities. No global holomorphic isometric splitting and compact immersed fiber have been constructed from the source inputs. Given these, the compactness, slice and Ricci arguments recover a compact shrinking factor at the original scale.
- **Corollary 1.3.** Positive definite Ricci at a single point excludes every positive-dimensional Gaussian block. The compactness proof still requires the splitting from 1.2.
- **Corollary 1.4.** The backward argument assumes both evolution identities. Deriving them from constant scalar curvature and obtaining the splitting remain open. Given the splitting and compact factor, the complex trace argument proves the Einstein equation. The real product uses the same factor and the unit Euclidean pairing in dimension 2k, the trivial-group case of rigidity.
- **Theorem 1.5.** On the regular locus one normalization supplies Ricci vanishing, homogeneity and a radial homeomorphism. The warped metric formula uses that same shift and additional flow differentiability. The polarized Fano cone and singular shrinker data must still yield the invariant potential, flow, vertex bounds and weak integration identity. Extending proportional measures assumes the weighted equality and null complement. The global pluripotential equation remains open.

The smooth predicate leaves connectedness separate. Scalar curvature uses complex trace. The mixed mass bound assumes a tested identity, and geometric use must justify the fiber integrals because Lean assigns zero to nonintegrable Bochner integrals.

I reran the 29 registered clients together under strict Lean options, including an independent test of the real metric pairing and Einstein equation with common witnesses. All 83 public declarations reported only `propext`, `Classical.choice` and `Quot.sound`. This focused check is separate from the whole-library audit and CI.

## Flow variation addendum

**Revision** `41075170798357c5ed7378e1b75fbb74ac7a973b`
**Reviewer** `source_review`

I recorded the expected variation formulas before inspecting the extension. `FlowVariation`, `GradientVariation`, `GradientPullback` and the revised `ShrinkerEvolution` pass review for their supporting claims.

This updates the Corollary 1.4 assessment. Given the shrinker equation at positive scale, the identity |∇f|² = 2af − c and a global holomorphic gradient flow with joint C² regularity, the proof now derives both evolution identities. It differentiates both transported vectors, checks that the pairing is independent of the target chart and obtains nonnegative Ricci curvature on every complex line by the backward limit. Deriving the Hamilton identity and constructing the required flow from the constant-scalar shrinker hypotheses remain open, as does the splitting. All four main results remain pending.

I reran all 32 registered clients together under strict Lean options and independently used the Ricci bound to obtain ddᶜf ≤ aω. All 87 public declarations reported only `propext`, `Classical.choice` and `Quot.sound`.

## Local variation and Hamilton identity

**Revision** `05bf38c5c94d53529fa0b5ffbbfecc66b56c2c22`
**Reviewer** `source_review`

I recorded the criteria for a local proof of Ricci nonnegativity before inspecting this extension. The proposed trace method is an alternative to the flow argument in Corollary 1.4.

`GradientCartan` proves that the gradient varies the Kähler form by twice ddᶜf and its rotation preserves the form infinitesimally. `VolumeVariation` has the correct two Jacobian terms even for a degenerate form. Its logarithmic determinant formula uses a positive form. `HamiltonLocal` proves vanishing of a derivative under a rotated identity with a holomorphic correction. At this revision one still has to supply the geometric inputs, derive Ricci invariance and use the actual Ricci endomorphism to prove nonnegativity. All four main results remain pending.

These supporting claims pass review. I reran all three registered clients together under strict Lean options and independently obtained the metric variation with right side 2(aA − B) for the shrinker's own metric A and Ricci matrix B. The seven public results reported only `propext`, `Classical.choice` and `Quot.sound`.

## Hamilton identity and Ricci traces

**Revision** `35bef7a08bfac01ab198cedf66d4f9660df7d80c`
**Reviewer** `source_review`

`HamiltonLocal` and `Hamilton` establish the conserved quantity |∇f|² + 2S − 2af on a preconnected manifold, where S is the complex scalar. This proves the affine identity needed for Corollary 1.4 with arbitrary additive normalization of f. It requires no flow.

`RicciEndomorphism`, `RicciTracePowers` and `RicciMoments` pass review for the proposed local argument. The commutator has the correct sign. The trace recurrence works even at critical points. The proof of semipositivity uses the Hermitian residual BA⁻¹B − aB, avoiding any assumption that A⁻¹B is Hermitian in Euclidean coordinates. Applying this to the given shrinker still requires infinitesimal Ricci invariance and propagation from constant scalar to the required power traces. All four main statements remain open.

I reran the five registered clients together under strict Lean options. Additional tests covered the energy difference between two points, the trace recurrence at zero velocity and the reverse implication of the local equivalence. That last direction still lacks a registered application at this revision. All eight public declarations reported only `propext`, `Classical.choice` and `Quot.sound`.
