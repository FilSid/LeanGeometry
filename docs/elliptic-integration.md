# Elliptic interfaces on Mathlib and Tau Ceti

Use [GMT](../LeanGeometry/Imports/GMT.lean) and
[PDE](../LeanGeometry/Imports/PDE.lean) or the public root.
These imports retain both endpoint names, types and normalizations.
Clients importing individual files of the retired package must update
their imports. The [source index](upstreams.json) gives both providers
and the original paper references.

## Source and attribution

The reference is [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean/tree/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002)
by Scott Armstrong, Tuomo Kuusi and Amélie Loher. See the original
[citation](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/CITATION.cff)
and [Apache-2.0 licence](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/LICENSE).
The original targets Lean 4.35.0-rc2. LeanGeometry adapted the statements,
definitions and supporting interfaces on Lean 4.36.0 at the existing
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0)
commits. The [original 21 files](../roadmap/p7-upstreams.md#ellipticregularitylean)
include ten on the GMT side and twelve on the PDE side, sharing Ambient.Basic.
All original files were compared with the Git objects. Neither endpoint
requires an original source package in the new Lake graph.

| Original source under the fixed commit | Local implementation and change |
| --- | --- |
| PDEFoundation/Ambient/Basic | [Coordinates](../LeanGeometry/Analysis/PDE/Coordinates.lean) preserves `PDE.Vec` and `PDE.Mat` as abbreviations. |
| PDEFoundation/Ambient/{EuclideanNorm,Basis} | [Euclidean](../LeanGeometry/Analysis/PDE/Euclidean.lean) uses the coordinate equivalence for Euclidean length. Product coordinates still have the supremum norm. |
| PDEFoundation/Sobolev/ClassicalGradient | [Gradient](../LeanGeometry/Analysis/PDE/Gradient.lean) evaluates the Fréchet derivative on coordinate unit vectors. |
| PDEFoundation/FunctionalInequalities/PrekopaLeindler/* | [Prékopa–Leindler](../LeanGeometry/Analysis/PDE/PrekopaLeindler.lean) reorders arguments for the Tau Ceti weight convention. |
| Ch1Statements/BrunnMinkowski and PDEFoundation/FunctionalInequalities/BrunnMinkowski* | [Brunn–Minkowski](../LeanGeometry/Analysis/PDE/BrunnMinkowski.lean) transports volume and addition to the inner product model. |
| PDEFoundation/Analysis/Inequalities/GaussianPoincare/* | [Gaussian Poincaré](../LeanGeometry/Analysis/PDE/GaussianPoincare.lean) uses dilation of the product measure instead of two-copy interpolation. |

## Replacement proofs

- Theorem 1.3 of *Elliptic Regularity* uses nonempty compact sets in
  `Fin d → ℝ`, positive dimension, product Lebesgue volume, values
  in `ℝ≥0∞` and real exponent `1 / d`. The additive homeomorphism
  `(PiLp.continuousLinearEquiv 2 ℝ _).symm` carries their sum to the sum
  of the images in Euclidean space. Compactness gives measurability.
  `PiLp.volume_preserving_ofLp` identifies all three volumes via inverse
  images. The real finrank is `d`. Apply [Tau Ceti's
  inequality](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Measure/Lebesgue/BrunnMinkowski/Basic.lean#L208-L219).
  Neither convexity nor positivity of either volume enters the argument.
- Proposition 1.21 applies to every positive time and every compactly
  supported smooth real function in positive dimension. Put `a = √(2t)`.
  [The joint standard Gaussian density](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Distributions/Gaussian/Pi.lean#L81-L111)
  at `y` equals `a^d Φₜ(a • y)`. The integral of a dilated function
  against this density changes to its integral against `Φₜ` because
  `Measure.integral_comp_smul_of_nonneg` supplies `(a^d)⁻¹`. This same
  identity applies to the first and second moments and gradient energy.
  Apply [the product variance estimate](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Distributions/Gaussian/Poincare.lean#L313-L322)
  to `f(y) = u(a • y)`. Dilation by the nonzero scalar is a homeomorphism,
  preserving compact support. Compact support of the derivative supplies
  uniform bounds for each partial. Those bounds justify integrability,
  the finite sum and the variance identity. By the linear chain rule each
  partial gains `a`, so the energy gains exactly `2t`. The native norm
  remains the supremum norm. Energy sums squared partial derivatives.
  The theorem has no mean assumption.
- The original heat kernel, gradient, basis vectors, dot product and norms
  retain their definitions. Both original coordinate simplification rules
  are tested. The `integral_heat` proof in the full replacement takes the
  expectation of the constant one in the dilation identity.

## Client checks and scope

The [volume client](../test/LeanGeometryTests/BrunnMinkowskiInterface.lean)
imports GMT alone. It tests two independent sets and a zero-volume case.
The [Gaussian client](../test/LeanGeometryTests/GaussianPoincareInterface.lean)
imports PDE alone. It checks the full estimate without a mean assumption,
mass one, the half-time kernel, the coordinate derivative and the different
norms of a two-dimensional vector. Both clients also pass on the old
imports. Preserve the two calculus imports that the old proof exposed.
The [root tests](../test/LeanGeometryTests/Root.lean) retain the equal-set and
zero-mean applications.

For the product norm and explicit Euclidean length import
[Bridges.PDE.Euclidean](../LeanGeometry/Bridges/PDE/Euclidean.lean).
Both directions hold in all finite dimensions, with factor `√d` in
the upper bound on the Euclidean length. The vector `(1,1)` has product
norm 1 and Euclidean length `√2`. The
[gradient comparison](../LeanGeometry/Bridges/PDE/Gradient.lean)
evaluates the derivative on coordinate unit vectors, recovers its action
by the dot product, and bounds the squared length by `d * L²` when the
operator norm is bounded by `L`. It gives no dimension-free isometry.
For `t > 0` the Gaussian test uses dilation by `√(2t)` and the corresponding
Jacobian to recover the time-`1/2` kernel. All six original
`LeanGeometry.Compat.PDE` imports still work through public forwards.

The P7 isolated comparison retained 97 of 141 original public records.
Of those, 90 are handwritten and seven generated. All 97 have matching
transitive axiom sets. Three type digests differ in generated binder
names carrying the module path. The two additional equation lemmas
are `PDE.classicalGradient.eq_1` and `PDE.GaussianPoincare.heat.eq_1`.
Review the full export comparison and the two client tests at any new
revision. Revert both imports, the lock and source metadata together
before removing local proofs.

## Original Elliptic records outside the replacement

All rows below were **public** at the prior main revision, including compiler-generated names. None has an in-tree caller outside the original package. The Gaussian variance bound now follows from the dilated product measure. The old two-copy interpolation and its supporting proof chain have no role in the new argument. In particular, `variance_le` is an auxiliary interpolation inequality
that also covers dimension zero. The positive-dimensional main theorem
alone cannot recover it at zero. A separate recovery trial needed 637
lines including 582 unchanged lines from seven original files. No use
justifies carrying this second proof chain. The omitted names remain relevant to external users importing implementation details.

All names in this table are in the namespace `PDE.GaussianPoincare`. The last column identifies the old implementation step, including the parent for each generated record.

| Public name | Kind | Old source | Reason for omission |
| --- | --- | --- | --- |
| `abs_wc_apply_le` | theorem | [Bounds L69](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L69) | Control of the rotated point, its derivative or products of two heat kernels. |
| `continuous_pairHeat` | theorem | [Pair L39](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L39) | Pair density and its weighted integrals or directional derivative. |
| `continuous_wc` | theorem | [Bounds L57](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L57) | Control of the rotated point, its derivative or products of two heat kernels. |
| `continuous_zc` | theorem | [Bounds L53](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L53) | Control of the rotated point, its derivative or products of two heat kernels. |
| `cross_term_le` | theorem | [Main L76](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Main.lean#L76) | The derivative or cross term from the original two-copy argument. |
| `hasDerivAt_hfun` | theorem | [Deriv L27](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Deriv.lean#L27) | The old scalar interpolation integral or its angle derivative. |
| `hasDerivAt_pairHeat_line` | theorem | [Pair L124](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L124) | Pair density and its weighted integrals or directional derivative. |
| `hasDerivAt_zc` | theorem | [Deriv L22](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Deriv.lean#L22) | The old scalar interpolation integral or its angle derivative. |
| `hfun` | def | [Deriv L19](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Deriv.lean#L19) | The old scalar interpolation integral or its angle derivative. |
| `hfun_pi_div_two` | theorem | [Final L31](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Final.lean#L31) | The interpolation endpoint identity or variance bound for that integral. |
| `hfun_zero` | theorem | [Final L17](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Final.lean#L17) | The interpolation endpoint identity or variance bound for that integral. |
| `ibp_coord` | theorem | [Ibp L34](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Ibp.lean#L34) | Coordinate cancellation in the rotation-based integration by parts. |
| `integrable_bdd_mul_lin_pairHeat` | theorem | [Bounds L83](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L83) | Control of the rotated point, its derivative or products of two heat kernels. |
| `integrable_bdd_mul_pairHeat` | theorem | [Bounds L76](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L76) | Control of the rotated point, its derivative or products of two heat kernels. |
| `integrable_exp_neg_mul_pairNormSq` | theorem | [Pair L46](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L46) | Pair density and its weighted integrals or directional derivative. |
| `integrable_norm_mul_pairHeat` | theorem | [Pair L62](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L62) | Pair density and its weighted integrals or directional derivative. |
| `integrable_pairHeat` | theorem | [Pair L42](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L42) | Pair density and its weighted integrals or directional derivative. |
| `integral_comp_rot_pairHeat` | theorem | [Rotation L105](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L105) | Measure-preserving shears and rotations of two independent copies. |
| `integral_deriv_form` | theorem | [Main L23](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Main.lean#L23) | The derivative or cross term from the original two-copy argument. |
| `measurePreserving_rot` | theorem | [Rotation L64](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L64) | Measure-preserving shears and rotations of two independent copies. |
| `measurePreserving_shearLower` | theorem | [Rotation L25](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L25) | Measure-preserving shears and rotations of two independent copies. |
| `measurePreserving_shearUpper` | theorem | [Rotation L36](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L36) | Measure-preserving shears and rotations of two independent copies. |
| `norm_wc_le` | theorem | [Bounds L61](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L61) | Control of the rotated point, its derivative or products of two heat kernels. |
| `pairHeat` | def | [Pair L25](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L25) | Pair density and its weighted integrals or directional derivative. |
| `pairHeat.eq_1` | generated | [Pair L25](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L25) | Pair density and its weighted integrals or directional derivative. |
| `pairHeat_eq` | theorem | [Pair L28](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L28) | Pair density and its weighted integrals or directional derivative. |
| `pairHeat_nonneg` | theorem | [Pair L35](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L35) | Pair density and its weighted integrals or directional derivative. |
| `pairNormSq` | def | [Pair L22](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L22) | Pair density and its weighted integrals or directional derivative. |
| `pairNormSq.eq_1` | generated | [Pair L22](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Pair.lean#L22) | Pair density and its weighted integrals or directional derivative. |
| `pairNormSq_rot` | theorem | [Rotation L71](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L71) | Measure-preserving shears and rotations of two independent copies. |
| `rot` | def | [Rotation L47](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L47) | Measure-preserving shears and rotations of two independent copies. |
| `rot.eq_1` | generated | [Rotation L47](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L47) | Measure-preserving shears and rotations of two independent copies. |
| `rotEquiv` | def | [Rotation L87](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L87) | Measure-preserving shears and rotations of two independent copies. |
| `rotEquiv._proof_1` | generated | [Rotation L87](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L87) | Measure-preserving shears and rotations of two independent copies. |
| `rotEquiv._proof_2` | generated | [Rotation L87](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L87) | Measure-preserving shears and rotations of two independent copies. |
| `rotEquiv._proof_3` | generated | [Rotation L87](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L87) | Measure-preserving shears and rotations of two independent copies. |
| `rot_eq_shears` | theorem | [Rotation L50](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L50) | Measure-preserving shears and rotations of two independent copies. |
| `rot_rot` | theorem | [Rotation L78](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Rotation.lean#L78) | Measure-preserving shears and rotations of two independent copies. |
| `variance_le` | theorem | [Final L47](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Final.lean#L47) | The interpolation endpoint identity or variance bound for that integral. |
| `wc` | def | [Bounds L51](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L51) | Control of the rotated point, its derivative or products of two heat kernels. |
| `wc.eq_1` | generated | [Bounds L51](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L51) | Control of the rotated point, its derivative or products of two heat kernels. |
| `zc` | def | [Bounds L48](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L48) | Control of the rotated point, its derivative or products of two heat kernels. |
| `zc.eq_1` | generated | [Bounds L48](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Bounds.lean#L48) | Control of the rotated point, its derivative or products of two heat kernels. |
| `zc_add_smul` | theorem | [Ibp L26](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Ibp.lean#L26) | Coordinate cancellation in the rotation-based integration by parts. |

The 44 omitted records comprise 7 definitions, 29 theorems and 8 generated public records.
