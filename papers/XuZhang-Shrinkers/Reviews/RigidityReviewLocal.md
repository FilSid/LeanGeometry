# Corollary 1.4 supporting results

**PASS for the support listed below at
`13b82c6d9c2c45592493b8c58e8e04014ab85662`. No independent verdict on the
combined endpoint.** I am `rigidity_review`. I recorded the independent
expectation and the two initial comparisons in `RigidityExpectationLocal.md`,
`RigidityInitialLocal.md` and `RigidityFlowInitialLocal.md` before opening
the previous reviews. The later combined endpoint author confirmed using
real-metric rewrites from my product test. Thus this review explicitly excludes
`ShrinkerRigidity`, both `ricciTensor_of_einstein` and `exists_rigid_product`,
and downstream closure. A separate fresh reviewer is required there.
I wrote no library code. The initial request included the user’s mathematical
suggestions. None of the earlier source comparisons served as the initial target.

## Verdict by mathematical scope

* **Arbitrary affine speed, all real times.** In
  `Geometry.Kahler.ConstantScalarGradient`, the local chain rule applies on
  every valid chart, and `exists_global_gradient_curve_of_affine_gradientSq`
  handles every real slope and offset on the complete positive form without
  using a curvature sign. Bounded speed covers zero slope. Otherwise the
  shift, rescaling and time change of the independently checked comparison
  reduce to exponential speed. Length control in the supplied complete
  metric and finite endpoint continuation apply before any Ricci inequality.
* **Actual potential and metric evolution.** The two arbitrary-scale
  evolution statements in `Geometry.Kahler.ConstantScalarEvolution` and the
  flow and sign statements in `Bridges.Kahler.ConstantScalarFlow` give the
  manuscript’s lines 795–817 up through Ricci nonnegativity. They use one
  all-time smooth flow, its actual spatial differential, the shifted
  potential and all pairs of tangent vectors. Holomorphicity in each pair
  of valid charts and the time variation justify the pullback operation.
  Its scaled limit at negative infinity supplies positivity on (v,Jv).
  The Hamilton constant and complex-to-real scalar conversion are correct
  at a > 0 with arbitrary additive normalization. The sign follows without
  a fibration, splitting or an assumed flow.
* **Compact integration and product consequences.** In
  `Geometry.Kahler.ConstantScalar`, the replacement proof by Stokes
  agrees with the requested argument on the compact factor, at every
  dimension including zero. For exact forms whose metric trace is constant
  its integral vanishes and finite positive volume forces that constant to
  be zero on a nonempty compact manifold. In the shrinker application the
  constant is a·dimℂ(N)−R/2. Exact primitive rigidity and componentwise
  pluriharmonic rigidity finish the proof. The real equation for the
  corresponding Einstein metric follows in the independent product test
  from the existing bilinear Ricci identification.
  `ProductEinstein`, `RealProduct` and `RealProductQuotient` pass **given**
  a holomorphic isometric split with the specified compact positive factor.
  The same b and Euclidean dimension 2k occur in the product and the
  quotient. The action is the identity and the quotient uses the genuine
  orbit space with its inverse projection and transported metric. This
  conditional scope gives constancy on each compact slice. It does not
  establish the separate quadratic normal form of the original f in
  Euclidean coordinates.
* **Limits.** The product split is supplied separately by the auxiliary
  Theorem 1.2. This comparison makes no claim for the requested §3
  fibration argument, the final Corollary 1.4 declaration or a subsequent
  strengthening. It is neither author confirmation nor a freeze.

## Comparison with earlier findings

`Review.md` lines 12 and 26 mention the then missing evolution identities,
Hamilton identity and all-time flow. Lines 46–57 verify the Hamilton
constant and a different infinitesimal sign proof. The current backward-flow
calls discharge the former missing hypotheses directly and do not use the
trace-moment proof. The observation on the mixed scalar conventions in
line 373 and `SmoothExpectationLocal.md` is respected by the real and
complex clients above. The zero and full Euclidean dimensions are allowed.
I agree with the actual metric, compact-factor and common-witness tests
described in `SmoothInitialJudgmentLocal.md` and
`TopologyProductVerdictLocal.md`. The latter review resolves the
mathematical splitting input through the whole-space alternative and
expressly leaves the source's §3 route and input-potential normal form
outside that verdict. A norm formula for a rescaled limit alone does not
identify the original potential.

## Evidence

From LeanGeometry, the following scratch clients were checked with
`../scratch/xzcheck ../scratch/NAME.lean`, automatic implicit variables
off, warnings fatal. All exited 0. The supporting claims use
`assert_no_sorry` and transitive axiom prints. The only printed axioms
were `propext`, `Classical.choice` and `Quot.sound`.

| Name | Use |
|---|---|
| RigidityFlowClient | Pairwise constant real scalar gives one flow, the affine energy law, time variation and limit for all pairs, and nonnegative real Ricci. |
| RigidityCompactClient | A constant trace for a compact exact form and componentwise compact shrinker rigidity, using actual real scalar. |
| RigidityProductClient | Conditional product with complementary dimensions, real Einstein tensor, compact slice constancy and the same finite quotient. |
| RigidityPrereqAudit | Joint public imports and axiom inspection, including the auxiliary splitting and simple connectivity. |
| RigidityInputRegression | Additional check after earlier comparisons, reusing the real equation conversion from `test/independent/XuZhangCompactness.lean`. It starts from the real Ricci and Hessian equation, positive scale, complete Kähler form, holomorphic gradient and real scalar constancy, and returns nonnegative real Ricci by the new flow theorem. |

The first three checks ran together from 13b82c6d through 35dfe64a. The
joint audit passed at 35dfe64a and the additional real-input regression
at d4850612. A textual import traversal of these five clients reached
493 local library modules, unchanged between 13b82c6d and
`d48506122042c9132a8dd6ba95fa2871d82d56e4`. No changes to vendor inputs
or pins were found. The only hits for sorry, sorryAx, admit or axiom in
that closure were ordinary English words in four comments. The reviewed
unit tests were registered. The checks used existing compiled imports.
The lead owns the strict full build, registered test runs, root import
check, library-wide transitive axiom scan and CI.

After seeing the combined endpoint, I also ran `scratch/XuZhangRigidity.lean`
at `497c689355d058223a328d3abd403849d8c9539a`. Its strict exit was 0
and its axiom prints were standard. This last probe is technical evidence
only and cannot substitute for independent endpoint review.
