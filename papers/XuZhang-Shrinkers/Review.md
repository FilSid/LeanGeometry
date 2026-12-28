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
