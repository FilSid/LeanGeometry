# Huisken (1990) · Monotonicity for mean curvature flow

Gerhard Huisken, [*Asymptotic behavior for singularities of the mean curvature flow*](https://doi.org/10.4310/jdg/1214444099), *J. Differential Geom.* **31** (1990), 285–299.

Import `LeanGeometry.MeanCurvatureFlow.Monotonicity`. The following declarations belong to
`LeanGeometry.Huisken1990.SmoothHypersurfaceFlow`.
The [flow](../../LeanGeometry/Huisken1990/ClassicalFlow.lean#L36-L58) consists of smooth hypersurface immersions of a nonempty compact manifold without boundary, with a global unit normal $\nu$. Integrals count material sheets. The mean curvature vector is $-H\nu$. The time lies inside the regular interval.

| Source | Lean declaration | Identity |
| --- | --- | --- |
| Theorem 3.1, p. 288 | [`gaussianArea_derivative`](../../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87) | Derivative of backward Gaussian area at pole $(0,T)$, for $t\lt T$. |
| Corollary 3.2, p. 289 | [`rescaledArea_derivative`](../../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L116) | Derivative for the rescaled evolution (4) with velocity $F-H\nu$, with weight $e^{-\lVert F\rVert^2/2}$. |
| Corollary 3.2 applied using (3), p. 287 | [`rescaledArea_derivative_of_ordinary`](../../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L143) | Applies the same corollary to an ordinary flow at $t=T-e^{-2s}$. |

For ordinary velocity $-H\nu$, $t\lt T$ and any spatial center $y$, the [translated identity](../../LeanGeometry/Huisken1990/Translation.lean#L26-L33) reads

$$
\frac{d}{dt}\int_{M_t}\rho_{y,T}\thinspace d\mu_t
= -\int_{M_t}\left(H-\frac{\langle F-y,\nu\rangle}{2(T-t)}\right)^2\rho_{y,T}\thinspace d\mu_t.
$$

Here the backward Gaussian is

$$
\rho_{y,T}=(4\pi(T-t))^{-n/2}e^{-\lVert F-y\rVert^2/(4(T-t))}.
$$

The exponent uses $n$, the dimension of the moving hypersurface.
See the [single-import client](../../test/LeanGeometryTests/MCFMonotonicityOnly.lean)
and [application to density](../../LeanGeometry/GMT/MeanCurvatureFlow/GaussianDensity.lean#L35-L63).
`LeanGeometry` and the original `LeanGeometry.Huisken1990.NativeMonotonicity` still expose the three declarations in the table.

[PR #3](https://github.com/FilSid/LeanGeometry/pull/3) covers 3.1 and 3.2. The centered extension followed in [PR #10](https://github.com/FilSid/LeanGeometry/pull/10).
Results 3.4, 3.5 and 5.4 lie outside that review.
See the [statement audit and readings on p. 289](../../docs/research-progress.md#frozen-statements-for-huiskens-monotonicity-formulas-31-and-32) and [public tests](../../test/LeanGeometryTests/Root.lean#L76-L112).
