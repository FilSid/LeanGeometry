# Independent initial judgment on the coordinate lemmas

I recorded `HorizontalExpectationLocal.md` before seeing candidates. No prior review or author assessment was consulted. This initial judgment covers `LeanGeometry.Geometry.Kahler.ParallelCoordinateProjection` at `1d9aa2cd31e816b1b8d163825522f97ce6ee06fa` and its registered test. It precedes review of the application. The candidate and test matched the working files for the strict checks.

**Pass as local mathematical lemmas for lines 772–776.** The code checks the sum identity by the pullback, then differentiates that identity. This needs no separate assertion that merely spanning vectors have Parseval coefficients. For a holomorphic Z the matrix of ddᶜ(‖Z‖²/2) is (DZ)* DZ/2. The real metric convention is twice the real part of the Hermitian pairing, so the factors of two cancel. This gives the rank-one sum with coefficients g(eᵢ,v). Applying the formula to Pv and using P²=P and symmetry gives exactly the manuscript's coefficients g(Pv,eᵢ), as the registered test also checks. Critical points are allowed in the sum formula, where the raised map need not itself be a projection. The paper identifies it with a projection at a separate step.

I traced the chart, real-model conversion, closed real (1,1) form, positivity, metric matrix, dᶜ, ddᶜ, gradient, real pairing, Koszul connection, covariant derivative and curvature definitions and the half-squared-norm identity. They give dᶜf=−df∘J/2, g(u,v)=ω(u,Jv), the real metric gradient, and ∇_u W=DW[u]+Γ(W,u) with Γ symmetric and metric compatible on the chart. Inverses at the evaluated points are justified by positivity. The differentiations are on neighborhoods of chart-target points. The off-chart zero storage convention does not enter them.

The general frame lemma needs only a finite family, C² at the point and parallel on a neighborhood, and local agreement of the prescribed P with the sum. The stronger regularity serves the additional curvature conclusion, derived by symmetry of second derivatives. The first conclusion tests against constant coordinate vectors but includes both connection terms. The first independent client applies it to an arbitrary differentiable endomorphism field that agrees with the local raised form, derives the full ∇_t(PU)=P∇_t U for an arbitrary varying field U, and simultaneously tests curvature annihilation of P's image. No nonzero rank or positive fibre dimension is assumed. The second client applies the coordinate corollary to a fixed vector of P.

As a specialization, the coordinate corollary's functions and parallelism are defined throughout its chosen X. The source gives such coordinates only locally. The general frame lemma itself works with germs, so whether the published application handles this distinction and density remains to be checked separately. Nothing here establishes existence of a flat base, a fibration, or splitting of X.

From `LeanGeometry` each of the following commands exited zero under the shared strict wrapper.

* `../scratch/xzcheck ../scratch/HorizontalClientLocal.lean`
* `../scratch/xzcheck LeanGeometry/Geometry/Kahler/ParallelCoordinateProjection.lean`
* `../scratch/xzcheck test/LeanGeometryTests/ShrinkerParallelCoordinateProjection.lean`

The test is imported by `test/LeanGeometryTests.lean`. Both the test and my client check `assert_no_sorry`. Each `#print axioms` on the four public theorems `IsPositiveForm.chartRealCurvature_eq_zero_of_parallel`, `parallel_of_frame`, `raised_eq_sum_of_coordinates`, `parallel_projection_of_coordinates` returned exactly `propext`, `Classical.choice`, `Quot.sound`. This is a focused review using the existing pinned build, not a clean rebuild or a whole-library transitive audit.
