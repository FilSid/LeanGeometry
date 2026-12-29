# Theorem 1.5 input review at f054d378

The source is the TeX identified in `ConeReviewExpectationLocal.md`. The numbered lines below refer to that edition. This is an expanded logical input inventory for the mathematical comparison of the two actual public declarations. No Xu–Zhang frozen manifest was supplied.

The table audits the analytic presentation of a normal complex affine variety and the natural equivariant Cartier power as standing data. The source meanings and the independent check of those representations, including the status of density, connectedness and the natural tensor action, are in `ConeFirstLocal.md` and `ConeVerdictLocal.md`. This is a statement about the declared coordinate model, with no claim that Lean constructs that model from a separate algebraic definition. An application starting from a different definition would need to produce those data. Supplying an extra hypothesis about a proof step would not be an acceptable way to do that.

N is n+1 for the positive-dimensional theorem and 0 for the point theorem. A sign + marks entries only in positive dimension. Braces denote implicit inputs, brackets denote instances, and periods denote expanded components. Nested quantifiers inside identities and local existential witnesses belong to the indicated source condition and have not been promoted to external parameters. In particular hC gives an identification for flows realizing the action, not existence of the flows.

| Scope | Input or field | Bin | TeX lines | Interpretation |
| --- | --- | --- | --- | --- |
| + | `{n}` | TYPING | 831 | Complex dimension N = n + 1 |
| Both | `{X}` | TYPING | 827–832 | Manifold of regular points |
| Both | `{Y}` | TYPING | 823–829 | Underlying analytic point space |
| Both | `[TopologicalSpace_X]` | TYPING | 827–832 | Manifold topology |
| Both | `[TopologicalSpace_Y]` | TYPING | 823–829 | Affine analytic topology |
| Both | `[ChartedSpace]` | TYPING | 827–832 | Complex charts in dimension N |
| Both | `[IsManifold]` | TYPING | 827–832 | Analytic complex changes of charts |
| Both | `[T2Space_X]` | STANDING | 827–832 | Hausdorff regular manifold |
| Both | `[SigmaCompactSpace_X]` | STANDING | 827–832 | Second-countable locally compact regular manifold |
| Both | `[ConnectedSpace_X]` | STANDING | 825–832 | Nonempty connected regular manifold of an irreducible complex affine variety |
| Both | `[T2Space_Y]` | STANDING | 823–829 | Hausdorff affine point space |
| Both | `{w}.coefficients` | SOURCE | 310 | Smooth restriction in real two-form coordinates |
| Both | `{w}.off_target` | TYPING | 310 | Zero storage outside a chart, unused geometrically |
| Both | `{w}.smooth` | SOURCE | 310 | Smooth on chart targets |
| Both | `{w}.closed` | SOURCE | 310 | Vanishing exterior differential |
| Both | `{w}.type` | SOURCE | 310 | Real (1,1) form, Hermitian evaluation formula |
| Both | `{w}.transition` | SOURCE | 310 | Same form under coordinate changes |
| Both | `{m}` | STANDING | 273,839 | Chosen Cartier index |
| Both | `{l}` | TYPING | 264,826 | Rank of the torus |
| Both | `{d}` | TYPING | 264,825 | Number of generators |
| Both | `{j}` | STANDING | 827–829 | Inclusion of the regular part |
| Both | `{o}` | STANDING | 264,827 | Vertex |
| Both | `{R}` | STANDING | 264,825 | Coordinate ring |
| Both | `{M}` | STANDING | 273,839 | Sections of an invertible Cartier power |
| Both | `[CommRing_R]` | TYPING | 264 | Affine algebra |
| Both | `[IsDomain_R]` | STANDING | 264,825 | Variety |
| Both | `[IsIntegrallyClosed_R]` | STANDING | 264,825 | Normality |
| Both | `[Algebra_ℂ_R]` | TYPING | 264,831 | Complex affine algebra |
| Both | `[Algebra.FiniteType]` | STANDING | 264,825 | Affine variety |
| Both | `[AddCommGroup_M]` | TYPING | 273,839 | Additive structure on sections |
| Both | `[Module_ℂ_M]` | TYPING | 273,839 | Scalar structure on sections |
| Both | `[Module_R_M]` | TYPING | 273,839 | Multiplication by regular functions |
| Both | `[IsScalarTower_ℂ_R_M]` | TYPING | 273,839 | Compatible scalar structures |
| Both | `[Module.Invertible_R_M]` | STANDING | 273,839 | Line bundle expressed on an affine scheme |
| Both | `hw` | SOURCE | 310 | Positivity on every nonzero tangent vector |
| Both | `{f}` | SOURCE | 311 | Smooth real potential on the regular part |
| Both | `heq` | SOURCE | 313 | Ricci form plus i∂∂̄f equals w |
| Both | `hMom` | SOURCE | 312 | Finite weighted real moments, including zero |
| Both | `hj` | STANDING | 827–829 | Topological embedding of the regular part |
| Both | `hd` | STANDING | 825–829 | Regular locus dense in the analytic topology |
| Both | `{F}` | SOURCE | 311 | The original potential on all points |
| Both | `hF.continuity` | SOURCE | 311 | Continuity on all points |
| Both | `hF.properness` | SOURCE | 311 | Properness |
| Both | `hlow` | SOURCE | 311 | Bounded below, with no chosen numerical lower bound |
| Both | `hf` | SOURCE | 311 | The two functions agree under the inclusion |
| Both | `hdim` | STANDING | 831 | Algebraic and manifold dimensions are the same |
| Both | `χ` | STANDING | 264,825 | Complex point evaluation |
| Both | `hsurj` | STANDING | 264,825 | All complex points represented |
| Both | `hsmooth` | STANDING | 827–829 | The image is precisely the smooth locus |
| Both | `p₀` | TYPING | 264,825 | Chosen finite list of coordinates |
| Both | `hgen` | STANDING | 264,825 | Algebra generators |
| Both | `{p}` | TYPING | 264,825 | Ambient coordinate map |
| Both | `hcoord` | STANDING | 264,825 | Coordinates induced by evaluation |
| Both | `hp` | STANDING | 264,825 | Usual topology in the affine presentation |
| Both | `hchart` | STANDING | 827–832 | Coordinate realization is holomorphic |
| Both | `hlift` | STANDING | 827–832 | Local holomorphic chart lifts, equivalent to immersion by ChartLift |
| Both | `A` | STANDING | 264,274,825–826 | Torus pullback on functions |
| Both | `ρ` | STANDING | 264,825–826 | Laurent expression of the algebraic action |
| Both | `hρ` | STANDING | 264,825–826 | Evaluation is that same action |
| Both | `δ` | STANDING | 264,825–826 | One complex parameter in the given torus |
| Both | `b` | STANDING | 264,825–826 | Real components of the polarization |
| Both | `hδ` | STANDING | 264,825–826 | Coordinate exponential for ξ |
| Both | `hξ` | SOURCE | 311 | Infinitesimal generator is J grad f in this embedding |
| Both | `huniq` | STANDING | 264,827 | Uniqueness of torus-fixed complex points |
| Both | `hpos` | STANDING | 264–268 | Strict positivity of nontrivial weights |
| Both | `hm` | STANDING | 273,839 | Positive index |
| Both | `B` | STANDING | 273–275,839 | Natural pullback on anticanonical sections |
| Both | `τ` | STANDING | 273–275,839 | Algebraic action on that module |
| Both | `hτ` | STANDING | 273–275,839 | Laurent evaluation gives the pullback |
| Both | `hsemi` | STANDING | 273–275,839 | Compatibility with multiplication by regular functions |
| Both | `hC.tensor` | STANDING | 273,839–841 | Evaluation on m top alternating forms |
| Both | `hC.linear` | STANDING | 273,839–841 | Fibre linearity with respect to evaluation of R |
| Both | `hC.nonzero` | STANDING | 273,839–841 | Nonzero restriction map on smooth fibres, no preselected section |
| Both | `hC.holomorphic` | STANDING | 273,839–841 | Holomorphic regular section coefficients |
| Both | `hC.overlap` | STANDING | 273,839–841 | Tensorial transition by chart derivatives |
| Both | `hC.pullback` | STANDING | 273–275,839 | Equivariance for any realization of the specified dilations |
| + | `T₀` | SOURCE | 310 | Original current on all constant matrix tuples and smooth scalar tests |
| + | `hT.neighborhood` | SOURCE | 310 | A neighborhood and a local potential at every point |
| + | `hT.measurable` | SOURCE | 310 | Measurable representative on the regular part |
| + | `hT.bound` | SOURCE | 310 | Local two-sided bound |
| + | `hT.weak.integrable` | SOURCE | 310 | Locally integrable chart representative |
| + | `hT.weak.identity` | SOURCE | 310 | Distributional regular restriction in every complex-line direction |
| + | `hT.tests` | SOURCE | 310 | Original coefficient tests with support inside that neighborhood |

Positive dimension counts are SOURCE 22, STANDING 43, TYPING 18, RULED 0, EXCESS 0.

Point counts are SOURCE 15, STANDING 43, TYPING 17, RULED 0, EXCESS 0.
