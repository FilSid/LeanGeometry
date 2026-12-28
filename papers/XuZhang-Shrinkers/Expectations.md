# Independent source expectations, first record

Reviewer `source_review`, in a fresh context. Recorded from the request, standing instructions and attachments before seeing any candidate, implementation, author report or previous verdict. This is a target for later comparison. No claim has yet been checked against Lean. No separate errata or agreed modifications were supplied.

## Edition and passages

Tongxin Xu and Zhenlei Zhang, *On the Structure of Kähler-Ricci Shrinkers*, supplied undated manuscript, 19-page PDF. The PDF and TeX agree on the four statements. SHA-256 identifies each attachment.

- `manuscript.tex` — `0f1758e9293cca53b79d0df8d3b2886a8b7530718785c48e6069b307c092f5cf`
- `manuscript.pdf` — `12128f335a6759256a8e187772555e85449c84e3ae969f9ad58834252ee7e55c`

The smooth setting comes from §1, TeX lines 123–136, and Definition 2.1, lines 233–243, PDF pp. 1–3. The singular setting uses Definitions 2.3, 2.4 and 2.7, lines 260–277 and 305–315, PDF pp. 4–5, with notation at the start of §4, lines 823–838.

## Smooth inputs common to 1.2–1.4

For every complex dimension n and every complete smooth Kähler manifold (X, g, J) of complex dimension n, take a smooth real f with holomorphic gradient satisfying Ric(g) + Hess_g f = λg for λ > 0. The gradient, Hessian, Ricci tensor, scalar curvature, smoothness, metric completeness and Kähler structure must refer to this same geometry. The Kähler form equation is Ric(ω) + i∂∂̄f = λω. Definition 2.1 uses λ = 1. If restricted to this convention, record the normalization and check the change of scale back to §1 before claiming the unrestricted version. There is no specified additive normalization of f in these statements. Interpret manifold in the usual connected, nonempty sense and flag the convention if made explicit. Without connectedness one could take the disjoint union of a positive compact Einstein shrinker and a Gaussian of the same dimension and scale, violating 1.3.

No assumed classification, fibration, simple connectivity, symmetry, extra curvature bound or prior splitting. Inputs for each client include only this smooth setting and the following individual conditions.

## Theorem 1.2, p. 2, lines 159–165

Assume for every point x and every tangent vector v, Ric_g(x)(v,v) ≥ 0. Obtain one natural number k with 0 ≤ k ≤ n, one compact Kähler–Ricci shrinker N of complex dimension n−k with Ric_N ≥ 0, and a global holomorphic isometry X ≅ ℂ^k × N for the product Kähler metric. The first factor is the Euclidean complex Gaussian shrinker with its usual complex structure and quadratic potential at the chosen scale. The claim says holomorphic isometry and imposes no additional literal equality between unnormalized potentials.

Client test. From arbitrary source inputs, unpack k, N and the same isometry in a single goal, requiring compactness, the shrinker property, dimension and nonnegative tensor on that N. Test zero-dimensional factors at both endpoints. A local or tangent splitting, a universal cover or a finite quotient alone would miss the global assertion. Positivity of Ric_N is not required.

## Corollary 1.3, p. 2, lines 182–184

Assume Ric_g ≥ 0 everywhere and ∃ p ∈ X, ∀ v ∈ T_pX with v ≠ 0, Ric_g(p)(v,v) > 0. Obtain compactness of X with its given topology.

Client test. Use one point of positive definite Ricci, without requiring a uniform bound, global strict positivity or a pre-existing splitting. Positive scalar curvature at one point is insufficient, as a product of a positive compact Einstein shrinker and a nontrivial Gaussian illustrates.

## Corollary 1.4, p. 3, lines 186–192

Assume only that the scalar curvature of g is constant on X, equivalently ∃ c ∈ ℝ, ∀ x ∈ X, scal_g(x) = c. Obtain rigidity, meaning that for some real Gaussian dimension m, Einstein manifold N, and finite group of isometries Γ, X is isometric to the finite quotient (N × ℝ^m)/Γ with the quotient geometry. An actual product admits the trivial finite group. The Gaussian dimension in this statement is real, so a complex Gaussian factor of dimension k contributes 2k.

Client test. Require the same witnesses for the product, Einstein property, finite quotient and isometry. No Ricci sign, scalar value, rigidity criterion or Einstein factor is available in the hypotheses. Nonnegative Ricci and the conclusion of 1.2 without the Einstein assertion would not suffice.

## Theorem 1.5, p. 3, lines 204–208

For every polarized Fano cone (X, ξ) and every singular Kähler–Ricci shrinker (X, ξ, ω, f) on it, obtain that this very ω is a Ricci-flat Kähler cone metric with the given polarization. X has its normal affine complex variety structure, klt singularities, ℚ-Cartier anticanonical class and polarized torus action with unique vertex and positive Reeb weights, as in the identity-fibration case of Definitions 2.3–2.4. The Reeb pairing is positive for every nonzero weight with nonzero weight space.

Use all of Definition 2.7. The form ω is a ξ-invariant positive (1,1)-current with locally bounded potentials on X and smooth Kähler restriction to X_reg. The continuous real f on X is smooth on X_reg, proper and bounded below, and ξ = J∇f there. Every nonnegative moment ∫_X |∇f|^q exp(−f) ω^n is finite, including q = 0, with geometry on the regular locus and n = dim_ℂ X. Using ω^n/n! only rescales this finiteness test by a fixed positive factor. Ric(ω) + i∂∂̄f = ω on X_reg. There is no assumed Ricci sign, smooth completeness across singularities or input conical metric.

Client test. From these data obtain both Ric(ω) = 0 on X_reg and genuine Kähler cone structure for that same ω and ξ. Check dilation compatibility, radial geometry and behavior at the vertex or a proved equivalent characterization of the singular cone metric. The statement does not require a specific additive value of f at the vertex. Existence of a different Ricci-flat metric, vanishing scalar alone, or only an abstract homogeneity identity without the cone interpretation would leave a gap. Include singular loci beyond a possibly isolated vertex and allow the smooth case.

## Comparison still due

Check every field, implicit argument and imported definition against these inputs, especially that curvature is derived from the metric and that the published conclusions cannot already be read off the input records. Run client goals through the advertised imports, inspect proofs, and compare strict test, placeholder and transitive axiom evidence on the delivered revision. Any conditional theorem or unproved bridge must be marked separately from passage coverage.
