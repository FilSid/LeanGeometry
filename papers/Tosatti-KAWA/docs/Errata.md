# Errors, proof gaps and proposed corrections in the KAWA lecture notes

This review uses the [lecture notes in PDF](https://arxiv.org/pdf/1508.04823v5) and the [TeX source of the same version](https://arxiv.org/src/1508.04823v5). Page numbers refer to the printed pages of the notes and line numbers to the TeX source. We use $dd^c=i\partial\bar\partial$ and write $d=n-m$ for the complex dimension of the fiber. Where several versions of a statement occur, we specify the scope of the original, the counterexample and the proposed correction separately. We distinguish arguments on paper, local algebraic results and Lean proofs of complete geometric statements.

## I. Status of author-issued errata

**The available sources do not establish whether the author has issued formal errata for the points below.** Correct formulas elsewhere in the notes can help identify typographical errors, but author confirmation is a separate matter. All reformulations, counterexamples and supplementary proofs below are part of this project’s mathematical review. The sources checked include the [public preprint](https://arxiv.org/pdf/1302.6545#page=42) of [81], whose Lemma 9.1 has the problem described below as well. We draw no conclusions about corrections in other versions. Proposed reformulations of open problems leave those problems open.

## II. Errors in the text and counterexamples

### 1. An extra factor of $2\pi$ in Section 4

[Page 7, line 193](https://arxiv.org/pdf/1508.04823v5#page=7) gives $[\operatorname{Ric}(\omega)]=2\pi c_1(X)$. The limiting classes on [p. 26, lines 863–865](https://arxiv.org/pdf/1508.04823v5#page=26) and in [Theorem 4.5, p. 28, lines 921–925](https://arxiv.org/pdf/1508.04823v5#page=28) are correct. Four passages conflict with this normalization. The integral on [p. 27, line 884](https://arxiv.org/pdf/1508.04823v5#page=27), [Theorem 4.3, p. 27, line 902](https://arxiv.org/pdf/1508.04823v5#page=27), the background form on [p. 28, lines 928–930](https://arxiv.org/pdf/1508.04823v5#page=28) and the proof on [p. 30, line 1002](https://arxiv.org/pdf/1508.04823v5#page=30) all put $2\pi T$ in front of the Ricci form.

Let $w=[\omega_0]$ and $r=[\operatorname{Ric}(\omega_0)]$. Suppose $T$ is the positive finite maximal time for which the ray $w-tr$ stays in the open convex cone. Then $w-Tr$ lies on the boundary and $w-2\pi Tr$ lies outside the closure. Otherwise the segment from the interior point $w$ to the latter point would still lie in the cone at parameter $1/(2\pi)$, contradicting maximality. Thus the printed formula fails even the nef condition in the definition of the null locus on p. 9. The requirement $\operatorname{Ric}(\Omega)=-\chi$ in line 930 would also force $r=2\pi r$, a contradiction since a finite terminal time rules out $r=0$.

**Explicit counterexamples.** Take $\mathbb{CP}^1$ from [Example 3.12, pp. 23–24, lines 778–788](https://arxiv.org/pdf/1508.04823v5#page=23). For $\omega_0=\omega_{\rm FS}$ we have $\omega(t)=(1-2t)\omega_0$ and $T=1/2$. This is an exact solution since constant scaling leaves the Ricci form unchanged. The limiting integral is zero, while the erroneous formula gives $(1-2\pi)\int_X\omega_0\lt 0$. To refute the **strict positivity criterion** in line 884 as well, take the product of two identical spheres in [Example 3.15, pp. 24–25](https://arxiv.org/pdf/1508.04823v5#page=24). The scaling solution and terminal time are the same. The actual volume tends to zero, but the printed top-degree integral is $(1-2\pi)^2\int_X\omega_0^2\gt 0$.

**Correction.** Use $\alpha=\omega_0-T\operatorname{Ric}(\omega_0)$ as on [p. 33, line 1110](https://arxiv.org/pdf/1508.04823v5#page=33). Then $[\alpha]=w-2\pi T c_1(X)$, the background interpolation has class $w-tr$ and we may take $\Omega=\omega_0^n$. This resolves only the inconsistency in normalization. Local smooth convergence in Theorem 4.3 remains unproved.

**Lean coverage.** [ricci_normalization](../../../LeanGeometry/Analysis/Convex/RayNormalization.lean#L50), [ricci_interpolation](../../../LeanGeometry/Analysis/Convex/RayNormalization.lean#L74) and the [real half-line example](../../../LeanGeometry/Analysis/Convex/RayNormalization.lean#L94) verify the general open convex cone argument, the interpolation and an example. For actual compact Kähler manifolds, [FiniteBackground](../../../LeanGeometry/KahlerRicciFlow/FiniteBackground.lean) proves that finite cohomological time implies a nonzero initial Ricci class and rules out the printed volume form for every positive T. The Ricci class of any positive volume form equals the initial Ricci class, so the printed condition would make this nonzero class invariant under multiplication by $2\pi$. The [corrected formulation](../../../LeanGeometry/KahlerRicciFlow/FiniteBackground.lean) needs no positivity at the endpoint. It gives the actual $\Omega=\omega_0^n$, linear background interpolation and the class identity at each time for a given flow. The [tests](../../../test/LeanGeometryTests/Kahler/Lecture/Checks/FiniteBackground.lean) retain both coefficients. The explicit projective space solutions, the integrals and the geometric equality between maximal flow time and the time along the cone ray remain open. The project does not count this item as a fully proved geometric counterexample and correction.

### 2. The limiting endpoint in Conjecture 4.19

[Page 37, lines 1210–1223](https://arxiv.org/pdf/1508.04823v5#page=37) has $t\to0$. The sphere solution above satisfies $[\omega_0]=\pi c_1(X)$, but its diameter $\sqrt{1-2t}\operatorname{diam}(X,\omega_0)$ tends to a positive value at time zero. For the upper bound in line 1223 the endpoint consistent with finite-time extinction is $t\uparrow T$. The revised statement remains a conjecture. **Lean coverage.** Incomplete. One special scaling solution cannot establish the general equivalence.

### 3. Theorem 5.23 fails even on a product bundle with connected fibers

[Pages 72–73, lines 2395–2440](https://arxiv.org/pdf/1508.04823v5#page=72) claim that on a smooth fiber bundle $\pi:M\to B$ between closed Riemannian manifolds, convergence $g_t\to\pi^\ast g_B$ in a fixed background $C^0$ norm implies Gromov–Hausdorff convergence $(M,g_t)\to(B,g_B)$. The following example satisfies all the stated hypotheses.

Take $S=\mathbb R/\mathbb Z$, $M=S\times S$, $B=S$ and $\pi(x,y)=x$. The respective background metrics are $dx^2+dy^2$ and $dx^2$. The coordinate differentials are invariant under integer translations and hence well defined on the quotient. For each $t\ge0$ set $a=(1+t)^{-1}$ and define

$$
g_t=(dx+a\thinspace dy)^2+a^4dy^2.
$$

The metric matrix has rows $(1,a)$ and $(a,a^2+a^4)$. The first leading principal minor is $1$ and the determinant is $a^4\gt 0$. These are flat Riemannian metrics varying smoothly in time on a fixed closed smooth manifold. The squared background norm of the tensor difference is everywhere $2a^2+(a^2+a^4)^2$, giving the required uniform convergence.

Take any two points and any lifts, and write $(x,y)$ for the difference of the lifts. Choose integers $k,\ell$ successively so that

$$
|x+k|\le\tfrac12,\qquad |(x+k)/a+y+\ell|\le\tfrac12 .
$$

Then $|x+k+a(y+\ell)|\le a/2$ and $|a(y+\ell)|\le(1+a)/2\le1$. Starting at the lift of the first point, follow the straight segment with displacement $(x+k,y+\ell)$. Its projection joins the original points. The squared length is at most $a^2/4+a^2\le 2a^2$. This bound is independent of the endpoints, so $\operatorname{diam}(M,g_t)\le\sqrt{2}a\to0$.

For the two approximation maps to and from a point, take the constant map and the choice of any point respectively. Thus the actual limit is a point. If the original conclusion held, then for $\varepsilon=1/4$, [equation (2.6) on p. 10](https://arxiv.org/pdf/1508.04823v5#page=10) would require the reverse map to send two points of the circle at distance $1/2$ to points at least $1/4$ apart. This contradicts the vanishing diameter, ruling out **every** choice of approximation maps.

**Where the proof fails.** [Equation (5.67), lines 2430–2435](https://arxiv.org/pdf/1508.04823v5#page=73) uses a shortest path that depends on $t$. The length error derived from the tensor $C^0$ error includes a factor of the background length. Here the projected endpoints can be half a period apart while the distance in the total space tends to zero, so the required uniform additive error bound fails. Two other issues need separate attention. Equation (5.64) and lines 2418–2420 use paths within fibers, although the original hypotheses do not guarantee connected fibers. Equation (5.65) needs a time threshold valid for all endpoints. [Lemma 9.1 on pp. 42–43](https://arxiv.org/pdf/1302.6545#page=42) of reference [81] has the same hypotheses. The [argument for (9.5)](https://arxiv.org/pdf/1302.6545#page=43) uses the same inference about lengths. Citing that lemma cannot fill the gap.

**Lean coverage.** [TorusWinding](../../../LeanGeometry/Geometry/Metric/TorusWinding.lean#L27) proves positivity, the uniform error bound on the unit ball and the integer winding argument. [FlatTorus](../../../LeanGeometry/Geometry/Metric/FlatTorus.lean#L111) constructs the compact metric quotient and proves the diameter bound, convergence to a point and failure of convergence to the circle. [FlatGeometry](../../../LeanGeometry/Geometry/Metric/FlatGeometry.lean#L52) proves the local isometry formula and existence of minimizing segments. [flat_quotient_counterexample](../../../LeanGeometry/Geometry/Metric/LengthComparison.lean#L88) combines the main conclusions. The remaining Lean tasks are to construct the fixed smooth bundle, prove descent of the metric and equality of the Riemannian and quotient distances, and refute the full quantified geometric statement. The [independent source review](https://github.com/FilSid/LeanGeometry/blob/efe04269519f7b2e670da1a36c20ccec3578f252/618b71b62787d45ae313a9860275edde3a96647c/review-k.md#L13) discusses the quotient argument and its limits.

### 4. Conjectures 6.2 and 6.3 extend large-time bounds to time zero

* [Pages 77–78, lines 2558–2565](https://arxiv.org/pdf/1508.04823v5#page=77). The expression $\omega(t)/t$ is undefined at $t=0$. Even restricting to $t\gt 0$, the static immortal solution on the flat elliptic curve in [Example 3.13, p. 24](https://arxiv.org/pdf/1508.04823v5#page=24) has rescaled diameter $t^{-1/2}D$ with $D\gt 0$, which has no uniform upper bound. **Lean coverage.** Incomplete.
* [Page 78, equation (6.1), lines 2571–2587](https://arxiv.org/pdf/1508.04823v5#page=78). For $\kappa\gt 0$, the condition $V(0)\gt 0$ already contradicts the upper bound $Ct^\kappa$. For an explicit example take the curve of genus $g\ge2$ in [Example 3.14, p. 24](https://arxiv.org/pdf/1508.04823v5#page=24). Riemann–Roch gives $h^0(K^\ell)=(2\ell-1)(g-1)$ for $\ell\ge2$, hence $\kappa=1$. Since $\operatorname{Ric}(\omega_{\rm hyp})=-2\omega_{\rm hyp}$, the family $\omega(t)=(1+2t)\omega_{\rm hyp}$ is an immortal solution, and $V(t)/t$ is also unbounded as $t\downarrow0$.
* **Correction.** Restrict both statements to $t\ge1$, or for all $t\ge0$ replace $t$ in the rescaling and growth formulas by $1+t$. The two formulations imply each other at large times by $t\le1+t\le2t$. For small times use smoothness and positive definiteness of the metrics on compact intervals. The asymptotic argument in lines 2582–2586 supports only the large-time interpretation. The general abundance conjecture remains open here.
* **Lean coverage.** [not_upper_bound_at_zero](../../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L79) rules out this upper bound for any function positive at zero. [two_sided_growth](../../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L129) proves two-sided bounds under both corrections for any polynomial with nonnegative coefficients and positive constant and leading coefficients. [first_mixed_eq_zero](../../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L51) handles the bounded-polynomial implication in Proposition 6.4. Subsequent proofs cover [the volume polynomial of an actual flow with all its mixed intersection coefficients](../../../LeanGeometry/KahlerRicciFlow/IntersectionGrowth.lean), [the time-zero contradiction for positive exponents and the leading term with remainder](../../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean) and [the numerical dimension criterion under both corrections](../../../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean). These are the project’s own corrections and mathematical deductions. The Kodaira dimensions of the specific curves, the construction of the geometric counterexamples and general abundance remain unproved in Lean. See the [review scope](NewResults.md).

## III. Proof gaps and typographical errors in formulas

### 1. Exponents in Lemma 5.13

[Page 59, lines 1954–1966](https://arxiv.org/pdf/1508.04823v5#page=59). The exponent $n-n$ in the denominator of line 1958 should be $n-m$ to compare top forms of the same degree on the fiber. Let $\beta=f^\ast \omega_Y$ have nonnegative eigenvalues $\lambda_1,\ldots,\lambda_m,0,\ldots,0$ relative to $\omega$. Expanding the wedge product in a unitary frame gives

$$
\frac{\omega^{n-m}\wedge\beta^m}{\omega^n}
=\binom nm^{-1}\prod_{i=1}^m\lambda_i
\le \binom nm^{-1}\left(\frac{\sum_i\lambda_i}{m}\right)^m
\le \left(\frac{\operatorname{tr}_\omega\beta}{n}\right)^m.
$$

The last step uses $\binom nm=\prod_{j=0}^{m-1}(n-j)/(m-j)\ge(n/m)^m$. The printed exponent on the right in line 1964 is $n-m$. For $n=3,m=1$ with relative spectrum $(1,0,0)$ this would require $1/3\le1/9$. Changing the exponent in line 1960 to $m$ as well allows use of the existing trace bound. The counterexample refutes only the intermediate inequality. It does not disprove the oscillation estimate for the potential.

**Lean coverage.** [WedgeSpectrum](../../../LeanGeometry/Analysis/SymmetricMean/WedgeSpectrum.lean#L38) and [WedgeEstimate](../../../LeanGeometry/Analysis/SymmetricMean/WedgeEstimate.lean#L57) contain the counterexample and proof of the general correction for normalized symmetric polynomials. The identification of wedge products with spectral expressions, the fiber equation and the uniform potential estimate still need formalization.

### 2. The vertical trace in Theorem 5.17

The proof of [equation (5.46) on p. 62](https://arxiv.org/pdf/1508.04823v5#page=62) appears on [p. 71, lines 2366–2388](https://arxiv.org/pdf/1508.04823v5#page=71). In fixed product coordinates write the positive definite Hermitian matrix $G$ in block rows $(A,B)$ and $(B^\ast,D)$. Extend the positive definite matrix $E$ of $e^{-t}\omega_{\rm SRF}|_{X_y}$ to $\operatorname{diag}(0,E)$. Line 2375 overlooks the mixed block. Block inversion gives

$$
\operatorname{tr}\bigl(G^{-1}\operatorname{diag}(0,E)\bigr)
=\operatorname{tr}(D^{-1}E)
+\operatorname{tr}\left(D^{-1}B^\ast (A-BD^{-1}B^\ast)^{-1}BD^{-1}E\right).
$$

The second term equals $\Vert(A-BD^{-1}B^\ast)^{-1/2}BD^{-1}E^{1/2}\Vert_{\rm HS}^2$ and vanishes exactly when $B=0$. Take $\rho=e^{-t/2}$ and $A=2,B=\rho,D=E=\rho^2$. The ambient trace is $2$ and the fiber trace is $1$. This family is uniformly equivalent to $\operatorname{diag}(1,\rho^2)$, has determinant $\rho^2$ and has trace exactly $1$ in the base direction. These pointwise data therefore do not suffice to repair the proof.

Lines 2385–2387 also omit the outer factor $e^{-t}$. In fixed product coordinates with bounded background coefficients, the error from the nonvertical blocks should be bounded by $Ce^{-t}(1+e^{t/2})=O(e^{-t/2})$. This step does not eliminate the nonnegative term above. If one also proves the scaled mixed-block estimate $e^{t/2}B=O(e^{-\delta t})$, uniform equivalence makes the term $O(e^{-2\delta t})$. This is only a sufficient condition and still needs proof for the actual flow. Choosing an orthogonal splitting that varies with $t$ would also require new control of the coordinate coefficients.

**Lean coverage.** [vertical_trace_add](../../../LeanGeometry/Analysis/Matrix/VerticalBlock.lean#L64), [vertical_trace_comparison](../../../LeanGeometry/Analysis/Matrix/VerticalBlock.lean#L91) and [scaled_vertical_trace_counterexample](../../../LeanGeometry/Analysis/Matrix/VerticalFamily.lean#L125) verify the block formula, equality condition and counterexample. It has not been shown that this family of matrices comes from metrics satisfying the global flow equation. Theorem 5.17 itself is neither proved nor disproved here.

### 3. Fiber dimension in Theorem 5.22

[Pages 68–70, lines 2299–2359](https://arxiv.org/pdf/1508.04823v5#page=68). Line 2355 gives $\operatorname{tr}A\le n+Ce^{-\eta t}$, but $A$ has size $d=n-m$. Even if true, this weaker inequality does not imply line 2357. For example, when $d=m=1$ the constant matrix $[2]$ satisfies the stated upper bound and the determinant lower bound yet fails to approach the identity. The wedge identity in line 2343 gives $G=\operatorname{tr}A/d$, so line 2349 actually yields $|\operatorname{tr}A-d|\le dCe^{-\eta t}$. Combine this with the determinant lower bound and apply Lemma 5.18 in dimension $d$ for sufficiently large times to obtain the desired estimate. Compactness handles the remaining finite interval.

**Lean coverage.** [exponential_matrix_convergence](../../../LeanGeometry/Analysis/Matrix/SpectralBounds.lean#L43) verifies the matrix implication in every dimension. See also the review of Lemma 5.18. The links between the fiber wedge product, uniform analytic estimates and smooth convergence remain incomplete.

### 4. Trace and determinant on page 41

The matrix trace inequality in the first of [lines 1357–1360](https://arxiv.org/pdf/1508.04823v5#page=41) is correct. The scalar expression in relative eigenvalues in line 1359 omits the exponent $n-1$ on the sum of reciprocals. For $n=3$ and all $\lambda_i=1$ the printed formula would require $3\le3/2$. In every positive dimension and for all $\lambda_i\gt 0$, the correct statement is

$$
\sum_j\lambda_j\le
\frac{1}{(n-1)!}\left(\sum_j\lambda_j^{-1}\right)^{n-1}\prod_k\lambda_k .
$$

Expand the power on the right. For each $j$, select the terms that omit $j$ and use each other index once. There are exactly $(n-1)!$ such terms. After multiplication by the product and cancellation of the factorial, they contribute $\lambda_j$. The remaining terms are nonnegative. For $n=1$ the empty product is 1 and the conclusion still holds. The omission does not affect the matrix result in line 1357. **Lean coverage.** [trace_scalar_printed_counterexample](../../../LeanGeometry/Analysis/Matrix/TraceDet.lean#L87) and [trace_scalar_corrected](../../../LeanGeometry/Analysis/Matrix/TraceDet.lean#L94) prove the counterexample to the printed scalar formula and the general correction respectively. [relative_trace_det](../../../LeanGeometry/Analysis/Matrix/TraceDet.lean#L141) verifies the relative trace and determinant inequality for any two positive definite Hermitian matrices of the same positive size. The estimates for the actual flow remain incomplete.

### 5. Other details needing proof or verification

None of the following corrections yet has a complete Lean proof.

| Location | Review and supplementary arguments |
|---|---|
| [Page 8, lines 231–238](https://arxiv.org/pdf/1508.04823v5#page=8) and [p. 14, lines 446–454](https://arxiv.org/pdf/1508.04823v5#page=14) | When the Hölder norm compares tensors at different points, the path of parallel transport is unspecified. Fix a distance threshold below the injectivity radius, use the unique short geodesic for nearby points and control distant pairs by the uniform norm. Compatibility of this norm with the estimates needed in the notes still requires proof. |
| [Page 15, proof of Theorem 3.5, lines 475–485](https://arxiv.org/pdf/1508.04823v5#page=15) | Translations need not be norm-continuous in the full Hölder space. For $k=2$, take the time function $(t-1/2)_+^{\alpha/2}$. For a right shift by $\varepsilon$, the difference from the original has time Hölder quotient $1$ at $1/2$ and $1/2+\varepsilon$. This example refutes only the general justification in line 485. To ensure positivity, multiply a smooth Taylor polynomial matching the initial derivatives by a short-time cutoff. The residual vanishes to sufficiently high order at zero. After zero extension its highest required derivative has higher Hölder regularity, so interpolation gives convergence under translation. |
| [Page 31, equation (4.4), lines 1019–1027](https://arxiv.org/pdf/1508.04823v5#page=31) | For $t\gt T$, line 1023 increases the lower bound $\varepsilon$ to $t\varepsilon/T$ without justification. Write $\alpha+dd^c\psi+(T-t)(\omega_0-\alpha)/T$ directly. Using a fixed background bound from compactness, take $\delta$ small enough to get the lower bound $\varepsilon\omega_0/2$ throughout a two-sided neighborhood. |
| [Page 34, Proposition 4.15, lines 1129–1141](https://arxiv.org/pdf/1508.04823v5#page=34) | For $\nu\gt 1$ we have $1-\nu\lt 0$, so line 1136 cannot weight two lower bounds in this way. First prove the claim for $0\lt \nu\le1$. Then use $\psi\le0$ and the case $\nu=1$ to obtain the conclusion for all $\nu\gt 1$. |
| [Pages 42–43, lines 1395–1427](https://arxiv.org/pdf/1508.04823v5#page=42) | The initial metric in line 1395 should be $\omega_0$. The positivity stated for the potential difference in line 1421 does not follow directly. At a maximum it suffices that both actual flow metrics in the numerator and denominator of line 1418 are positive definite and that the numerator matrix is bounded above by the denominator matrix. |
| [Page 49, Proposition 5.7, line 1581](https://arxiv.org/pdf/1508.04823v5#page=49) | When the canonical bundle of the fiber is trivial, Serre duality gives $H^1(X_y,T^{1,0}X_y)^\ast \simeq H^{d-1}(X_y,\Omega^1_{X_y})$. Use the fiber dimension $d$ and retain the dual. For a comparison of dimensions only, taking the dual leaves the dimension unchanged. |
| [Pages 62–63, lines 2075–2082](https://arxiv.org/pdf/1508.04823v5#page=62) | To combine the trace and determinant errors, take the smaller exponent $\min(\eta,1/4)$. Apply 5.18 where the error is below 1, then enlarge the constant. The matrix step appears above. The required input estimates for the flow still need verification. |
| [Pages 75–76, lines 2493–2525](https://arxiv.org/pdf/1508.04823v5#page=75) | The definition $\lambda_t(y,z)=(y,e^{t/2}z)$ gives inverse $\lambda_{-t}$. The map $\lambda_{1/t}$ in lines 2524–2525 fails the inverse identity. For a nontrivial lattice covering the full preimage $p^{-1}(K')$ is generally noncompact. Choose the compact image $K$ under a local inverse on one sheet over an evenly covered neighborhood. All $\lambda_{-t}(K)$ lie in the compact image of $[0,1]\times K$ under $(s,y,z)\mapsto(y,sz)$. |
| [Page 9, line 260](https://arxiv.org/pdf/1508.04823v5#page=9), [p. 26, lines 853–856](https://arxiv.org/pdf/1508.04823v5#page=26) and [pp. 78–79, lines 2582 and 2600](https://arxiv.org/pdf/1508.04823v5#page=78) | With the earlier real Riemannian volume convention, $V=\int_X\omega^n/n!$. Later uses of the top-degree integral should make the change of normalization explicit. The constant factor does not affect boundedness, collapse or growth order. The exponent $n-2$ in line 2604 requires $n\ge2$. On a connected curve, vanishing of the top-degree integral directly implies vanishing of the class. |

### Two machine-checked matrix arguments and alternative proofs

**Equation (4.4).** The [one-dimensional counterexample and correction](../../../LeanGeometry/KahlerRicciFlow/BarrierHessian.lean#L26) use $H=1$, $\alpha=1/2$, $T=1$, $\varepsilon=1/2$ and zero barrier Hessian. For any $\delta\gt 0$ take $t=T+\delta$. The printed intermediate lower bound is $1/2$, while the actual value is $1/2-\delta/2$. Use $\varepsilon H+(t-T)\chi$ and then openness of the background positivity condition and compactness to obtain the bound $\varepsilon H/2$ on a two-sided neighborhood. The [full type test](../../../test/LeanGeometryTests/Kahler/Lecture/Checks/BarrierHessian.lean) covers the negation of the original inference and the final estimate.

**Equation (4.5).** The [counterexample](../../../LeanGeometry/KahlerRicciFlow/WeightedBarrier.lean#L29) for each $\nu\gt 1$ uses $H=\alpha=1$, $\varepsilon=1$, zero barrier Hessian and approximate potential Hessian $(\nu-1)^{-1}$. The weighted matrix at the endpoint is zero. Taking $\mu=\min(1,\nu)$ allows one to [construct the approximate potential from nefness](../../../LeanGeometry/KahlerRicciFlow/WeightedBarrier.lean#L103) and retain the estimate on a full time neighborhood. The [tests](../../../test/LeanGeometryTests/Kahler/Lecture/Checks/WeightedBarrier.lean) check both results.

Both counterexamples address the inference of a matrix lower bound from one-sided inequalities. Neither supplies a compact Kähler manifold refuting a global existence statement, so the project does not count them as two further refutations of original conclusions. The [direct proof of Proposition 4.15](../../../LeanGeometry/KahlerRicciFlow/SingularPotential.lean) uses 4.10. Given the speed bound $\dot\varphi\ge A\psi-A$, set $r=\max(0,T-\nu/A)$. On $[r,T)$ we have $(t-r)A\le\nu$ and $\psi\le0$, so $\varphi(t)\ge\varphi(r)+\nu\psi-\nu$. On the earlier compact time interval, continuity and uniqueness give a common constant. Finally absorb the constant from shifting the barrier. The [scalar version](../../../LeanGeometry/KahlerRicciFlow/SingularApplication.lean#L95) allows an unnormalized barrier as input.

### 6. Further checks of the shift argument on page 15 and the constant on page 18

[HolderShift](../../../LeanGeometry/Analysis/PDE/HolderShift.lean) and its [full type test](../../../test/LeanGeometryTests/Kahler/Lecture/Checks/HolderShift.lean) establish that for every $0\lt \beta\lt 1$, the time function $\max(0,t-1/2)^\beta$ is Hölder continuous with constant 1 and vanishes identically near the initial time. For every $0\lt \varepsilon\le1/2$, the difference between its zero-filled right shift and the original function has a Hölder quotient exactly equal to 1, so the seminorm cannot tend to zero. For a function $f$ with values in any normed additive commutative group, if $f(0)=0$ and on $[0,1]$ it has Hölder exponent $\gamma\gt \beta$ with constant $C$, the verified bounds are

$$
\Vert f_\varepsilon-f\Vert_\infty\le C\varepsilon^\gamma,
\qquad [f_\varepsilon-f]_\beta\le 2C\varepsilon^{\gamma-\beta}.
$$

The counterexample targets the inference of translation continuity from membership in the general function space. For the specific residual in the notes the [coordinate version](../../../LeanGeometry/KahlerRicciFlow/ShiftJets.lean#L489) proves convergence under shifts on a fixed finite cover by compact chart sets. Comparison with the norm in the notes using background covariant derivatives and parallel transport remains open. See [subsequent progress](NewResults.md) and the [itemized checklist](Checklist.md). Theorem 3.5 remains incomplete.

The [proof of Lemma 3.7](https://arxiv.org/pdf/1508.04823v5#page=18) requires $A\gt 0$, but the proposed value $1+\sup\log(\hat\omega_t^n/\Omega)$ need not be positive under arbitrary rescaling of the volume form. With the volume form fixed, the [formal proof](../../../LeanGeometry/KahlerRicciFlow/PotentialBound.lean#L83) uses compactness to bound the absolute value of the logarithm by $M$, then takes $A=\max(M,1)$ and applies the non-strict comparison principle. This changes a detail of the proof. The initial metric version chooses the background and uniform constant together. It does not require one constant valid for every normalization.

### Further checks of Chapter 5

- In the [argument for (5.6)](https://arxiv.org/pdf/1508.04823v5#page=40), lower semicontinuity alone cannot guarantee an absolute minimum on a noncompact time interval. Take an extremum on an arbitrary finite closed spacetime cylinder, check the cases of time zero and positive time, and show that the resulting constant is independent of the terminal time. The [machine-checked proof](../../../LeanGeometry/KahlerRicciFlow/NormalizedLower.lean) includes the poles. This fills a step in the proof.
- The [initial data comparison on pp. 42–43](https://arxiv.org/pdf/1508.04823v5#page=42) has the issues noted above with the initial metric subscript and positivity of the potential difference. The [version for ordered initial data](../../../LeanGeometry/KahlerRicciFlow/NormalizedOrder.lean) directly compares the two flow metrics. A separate proof for two arbitrary initial values uses one fixed positive parameter and two limits. These arguments do not verify the integral formula for total mass.
- In [Lemma 5.6, p. 47](https://arxiv.org/pdf/1508.04823v5#page=47), the pulled-back top wedge trivializes the determinant of the conormal bundle. Pulling back the m coordinate one-forms trivializes the rank m conormal bundle itself. An independent review of the adjunction isomorphism supplied a direct proof using determinants of coordinate changes. The issue concerns the wording of the original proof and leaves the conclusion intact.

## IV. A sufficient geometric criterion proposed by the project

**Theorem.** Let $\pi:(M,g_M)\to(B,g_B)$ be a smooth fiber bundle between nonempty closed connected Riemannian manifolds, with connected fibers. Let $g_t$ be a family of Riemannian metrics on $M$ and set $h=\pi^\ast g_B$. In addition to $\delta_t=\Vert g_t-h\Vert_{C^0(g_M)}\to0$, suppose there exist $0\le\eta_t\lt 1$ with $\eta_t\to0$ such that for all sufficiently large $t$ and all real tangent vectors,

$$
g_t\ \ge\ (1-\eta_t)^2 h.
$$

Then $(M,g_t)$ converges to $(B,g_B)$ in the Gromov–Hausdorff sense. This theorem adds a substantive hypothesis and is therefore recorded separately.

**Proof.** Take the horizontal distribution to be the orthogonal complement of the vertical distribution with respect to $g_M$. On each horizontal space $d\pi$ is a linear isomorphism. Compactness gives a uniform bound $A$ on the norms of its inverses. The horizontal lift of any minimizing geodesic in the base from a prescribed starting point exists up to the endpoint, since horizontal lifts satisfy a smooth ordinary differential equation and the total space is compact. Its background length is at most $A$ times the base length.

Any two points in a fiber can be joined by a vertical path of background length at most $H$, with $H$ independent of the fiber. Indeed, cover the base by finitely many open sets whose closures lie in trivializing neighborhoods. Choose an auxiliary Riemannian metric on each fixed compact connected model fiber. On the product of each closure with its model fiber the vertical metric is uniformly bounded above. Take the maximum of the resulting length comparison constants times the corresponding model fiber diameters.

Given any $x,y\in M$, horizontally lift a minimizing geodesic from $\pi x$ to $\pi y$ starting at $x$, then join its endpoint to $y$ within the final fiber. The resulting path projects to a path of length $b=d_B(\pi x,\pi y)$ and has background length at most $AD+H$, where $D=\operatorname{diam}B$. For $b=0$ a vertical path alone suffices. The tensor error gives, for every tangent vector $v$,

$$
(1-\eta_t)|d\pi v|_{g_B}\le |v|_{g_t}
\le |d\pi v|_{g_B}+\sqrt{\delta_t}|v|_{g_M}.
$$

Integrate the left inequality over all joining paths and take the infimum. Integrating the right inequality only over the path just constructed gives

$$
(1-\eta_t)b\le d_t(x,y)\le b+\sqrt{\delta_t}(AD+H).
$$

Set $q_t=\max(\eta_tD,\sqrt{\delta_t}(AD+H))\to0$. Take $F=\pi$ and choose a point in each fiber to obtain a section $G$. The inequality just proved bounds the distance distortion of $F$ by $q_t$. Applying it to endpoints in the image of $G$ gives the same bound for $G$. Also $FG=\mathrm{id}$ and $d_t(x,GFx)\le q_t$. This proves all of [equations (2.5)–(2.8) on p. 10](https://arxiv.org/pdf/1508.04823v5#page=10).

### A conditional application to the flow in the notes, on paper and independent of 5.17

[Page 71, lines 2390–2392](https://arxiv.org/pdf/1508.04823v5#page=71) seeks to deduce the distance convergence in 5.5 from (5.20) and 5.23. Here we consider only the case in the notes without singular fibers. The base and total space are nonempty, connected and compact, and the fibers are connected. Write $\omega_t$ for the normalized flow in [equation (5.19) on p. 51](https://arxiv.org/pdf/1508.04823v5#page=51) and set $\beta=f^\ast \omega_Y$. We list the estimates used explicitly. **The project has not proved these estimates for this flow in Lean.**

**Lower bound.** Let $\lambda_1,\ldots,\lambda_m$ be the positive eigenvalues of $\beta$ relative to $\omega_t$. By [equation (5.45) on p. 61](https://arxiv.org/pdf/1508.04823v5#page=61), the estimate for $F$ on [p. 69, lines 2313–2329](https://arxiv.org/pdf/1508.04823v5#page=69) and (5.59), we have the uniform bounds

$$
\sum_{i=1}^m\lambda_i\le m+Ce^{-t/8},\qquad
\prod_{i=1}^m\lambda_i=F e^{-\varphi-\dot\varphi}=1+O(e^{-ct})
$$

where we may decrease $c\gt 0$. The product identity follows from the wedge expansion in line 2323 and uses only two-sided control of $F$, without line 2355. For sufficiently large times, apply Lemma 5.18 to the positive definite diagonal matrix of size $m$ formed by these eigenvalues. This gives $\max_i\lambda_i\le1+r_t$, where $r_t\ge0$ is independent of the point and tends to zero. Thus $\omega_t\ge b_t\beta$ with $b_t=(1+r_t)^{-1}\to1$. Integration along any path in the total space gives $d_t(x,y)\ge\sqrt{b_t}\thinspace d_Y(fx,fy)$. If (5.20) has been proved independently, the corrected theorem above applies directly with $\eta_t=1-\sqrt{b_t}$.

**An upper distance bound without (5.20).** Set $Q_t=\omega_t-b_t\beta\ge0$ and $u_t=\operatorname{tr}(\omega_0^{-1}Q_t)$. [Page 54, lines 1757–1759](https://arxiv.org/pdf/1508.04823v5#page=54) give the cohomological evolution formula, and [equation (5.44) on p. 60](https://arxiv.org/pdf/1508.04823v5#page=60) gives $\omega_t\le C\omega_0$. By the [trace and wedge formula](https://arxiv.org/pdf/1508.04823v5#page=7), Stokes’ theorem and $[\omega_{\rm SRF}]=[\omega_0]$,

$$
\int_Xu_t\thinspace \omega_0^n
=n\int_X\bigl(e^{-t}\omega_0+(1-e^{-t}-b_t)\beta\bigr)\wedge\omega_0^{n-1}
\longrightarrow 0.
$$

Fix endpoints $x,y$ and use the lifting construction above to obtain a piecewise smooth path $\gamma$ whose projection has length $d_Y(fx,fy)$. Subdivide it into finitely many segments, each with image compactly contained in one chart. In each chart independently translate the corresponding segment by a coordinate vector $a$ in a ball of radius $\rho$, choosing $\rho$ sufficiently small. Write $\gamma_a$ for the translated segment. All such segments stay in fixed compact subsets of the charts and have uniformly bounded speed. Use the associated real quadratic form to define path length for a semipositive form. Since $0\le Q_t\le u_t\omega_0$, Fubini’s theorem and coordinate volume comparison give

$$
\int_{|a|\lt \rho}L_{Q_t}(\gamma_a)\thinspace da
\le C_\gamma\int_X \sqrt{u_t}\thinspace \omega_0^n\longrightarrow0 .
$$

Indeed, for each path parameter, the map from the translation variable to the coordinate point has Jacobian 1. Take the speed bound outside the integral, then use Cauchy–Schwarz and the $L^1$ convergence above. Fix $\rho$ first. For each segment choose a translation depending on $t$ so that its $Q_t$ length tends to zero. The $\beta$ length of each segment varies continuously under translation, so its difference from the original length is uniformly $o_{\rho\downarrow0}(1)$. Insert short straight coordinate segments between the original and translated endpoints. By $\omega_t\le C\omega_0$ the total length of all these connectors is $O_\gamma(\rho)$. Apply $L_{\omega_t}\le \sqrt{b_t} L_\beta+L_{Q_t}$, let $t\to\infty$ and then $\rho\downarrow0$, obtaining $\limsup d_t(x,y)\le d_Y(fx,fy)$.

Since $d_t\le\sqrt C\thinspace d_0$, these distance functions are equicontinuous on the compact space $X\times X$. The pointwise upper and lower bounds and approximation by finite nets imply uniform convergence. Again take $f$ and any section to get the four required approximation relations. Returning to the original time $s=e^t-1$ by [p. 38, lines 1268–1269](https://arxiv.org/pdf/1508.04823v5#page=38) gives $\widetilde\omega(s)/s=(1+1/s)\omega_t$ for the original solution. The extra factor tends to one and the diameters are uniformly bounded. This establishes distance convergence alone. Neither tensor $C^0$ convergence nor Theorem 5.17 follows.

**Lean coverage.** [ghConverges_of_path_comparison](../../../LeanGeometry/Geometry/Metric/LengthComparison.lean#L26) verifies the abstract path length criterion. Horizontal lifts, uniform fiber diameter bounds, control of lengths by tensors and the specific application to the flow remain arguments on paper. Neither the full geometric correction nor the geometric refutation of the original theorem has a complete machine-checked proof.

## V. Convention-dependent cases in Section 2

* **Connectedness.** If [Lemma 2.1, p. 4, lines 109–112](https://arxiv.org/pdf/1508.04823v5#page=4) permits disconnected manifolds, take the disjoint union of two copies of the same nonempty compact Kähler manifold. The zero potential and the potential taking values $0,1$ on the two copies both give the zero form, yet their difference is not a single global constant. We suggest interpreting uniqueness up to a constant on each connected component or making the usual connectedness convention explicit. [potential_unique_on_component](../../../LeanGeometry/Geometry/Kahler/Pluriharmonic.lean#L174), [potential_nonunique_of_not_preconnected](../../../LeanGeometry/Geometry/Kahler/Pluriharmonic.lean#L218) and [potential_unique_iff_preconnected](../../../LeanGeometry/Geometry/Kahler/Pluriharmonic.lean#L246) give componentwise uniqueness, a disconnected counterexample construction and the exact necessary and sufficient condition in the compact case (allowing the empty space), respectively. [General existence and componentwise uniqueness](../../../LeanGeometry/Geometry/Kahler/Potential.lean) have been proved. For each fixed exact form the single-constant conclusion holds if and only if X is preconnected. The [disconnected examples](../../../LeanGeometry/Geometry/Kahler/Disconnected.lean) include the two-point space and the disjoint union of two copies of any nonempty compact Kähler manifold. Under the connected-manifold convention the entire original statement holds. The checklist conservatively counts the counterexample and correction under the literal reading allowing disconnected manifolds.
* **Dimension zero and the empty space.** [Page 5, line 126](https://arxiv.org/pdf/1508.04823v5#page=5) claims $\mathcal C_X\cap(-\mathcal C_X)=\varnothing$. If dimension zero is allowed, a point has no nonzero tangent vectors, so the zero form satisfies the positive definiteness criterion and the zero class belongs to both cones. The empty space poses the same problem. In positive dimension on a nonempty manifold, if a positive class and its negative both had positive representatives, their sum would be a strictly positive $dd^c\varphi$, contradicting negative semidefiniteness of the complex Hessian at a maximum. [zero_mem_kahlerCone_iff](../../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L77) and [kahlerCone_disjoint_neg_iff](../../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L94) give the exact conditions in the current model of coordinate forms and quotient classes. The latter’s right-hand side is $\operatorname{Nonempty}(X)\land 0\lt n$. [zero_dimensional_witness](../../../LeanGeometry/Geometry/Kahler/Boundary.lean#L12) constructs the counterexample explicitly on the one-point space $\mathrm{Fin}(0)\to\mathbb C$. This leaves open whether the author implicitly excluded the degenerate cases.
* **The empty analytic set.** The literal definition on [p. 8, lines 242–250](https://arxiv.org/pdf/1508.04823v5#page=8) includes the empty set, which cannot be written as a union of two proper analytic subsets. It is therefore irreducible under this definition, but its singular locus cannot be a proper subset of it. Statements about proper inclusion and dimension need an explicit nonemptiness condition or a convention for the dimension of the empty set. Lean verifies [analyticity of the empty set](../../../LeanGeometry/Geometry/Complex/AnalyticOperations.lean#L33) and [irreducibility under the literal definition](../../../LeanGeometry/Geometry/Complex/AnalyticOperations.lean#L190). The general singular locus theorem remains unformalized.
* **When the space of sections has dimension zero.** If $h^0=0$ in some degrees, the $\limsup$ on [pp. 9–10, lines 274–279](https://arxiv.org/pdf/1508.04823v5#page=9) requires the extended real convention $\log0=-\infty$, or one must take the upper limit over degrees admitting nonzero sections. A nonzero section in one degree has positive integral powers yielding infinitely many such degrees. The first term $\ell=1$ may be omitted. Lean still needs a proof that the chosen expression agrees with the convention. The default value of the real logarithm at zero cannot be used directly.
