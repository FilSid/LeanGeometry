# From the terminal time problem in Section 3 to volume growth in Section 6

This page distinguishes proved mathematical consequences, estimates still to be derived from the original hypotheses and corrections proposed by the project. Numbering follows [Tosatti’s lecture notes, v5](https://arxiv.org/pdf/1508.04823v5). The [itemized checklist](Checklist.md) counts conclusions in the original text. New lemmas with independent applications do not add to the count of original theorems.

## 1. The growth exponent in Section 6

Let $X$ be a nonempty compact Kähler manifold of complex dimension $n$ with initial Kähler form $\omega_0$. Following [pp. 78–79 of the notes](https://arxiv.org/pdf/1508.04823v5#page=78), write $V(t)=\int_X\omega(t)^n$. The real Riemannian volume is $V(t)/n!$.

For a nef class $c$ and any representative $a$, set

$$
I_j=\int_X\omega_0^{n-j}\wedge a^j,\qquad
\nu(c)=\max\lbrace j\in\lbrace0,\ldots,n\rbrace:I_j\ne0\rbrace.
$$

We use [McCleerey’s mixed intersection definition following (1.1)](https://intlpress.com/site/pub/files/_fulltext/journals/pamq/2018/0014/0003/PAMQ-2018-0014-0003-a009.pdf#page=2). See also the [public preprint](https://arxiv.org/abs/1905.02858). That paper discusses the boundary of the pseudoeffective cone. The definition above also allows $j=n$. Lean’s finite supremum function can be evaluated on every class. The project interprets it as numerical dimension only for nef classes on nonempty compact Kähler manifolds and makes no extension to general pseudoeffective classes.

- The [mixed intersection numbers](../../../LeanGeometry/Geometry/Kahler/Intersections.lean) use the alternating top-degree wedge product with a set of $j$ slots. [Coefficient extraction](../../../LeanGeometry/Geometry/Kahler/MixedPolynomial.lean#L23) gives $\binom nj I_j$ and proves that $I_j$ is independent of the choice of $a$.
- [Monotonicity](../../../LeanGeometry/Geometry/Kahler/VolumeMonotonicity.lean) gives a uniform volume comparison constant for the same nef ray with two backgrounds. The constant is chosen before the slope and time. Together with [estimates for positive polynomials](../../../LeanGeometry/Analysis/Polynomial/PositivePolynomial.lean), this proves [independence of the numerical dimension from the background](../../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean#L101), as well as $\nu(c)=0$ if and only if $c=0$ and $\nu(c)=n$ if and only if the nef class is big.
- Given a Kähler–Ricci flow on $[0,\infty)$, the class $c=-c_1(X)$ is automatically nef. Set $d=\nu(c)$ and take $[a]=c$, keeping the factor $2\pi$ separate from $a$. The [theorem on the leading term and remainder](../../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean#L57) gives $I_d\gt 0$ and

$$
V(t)=\binom nd(2\pi)^d I_d t^d+O(t^{d-1}).
$$

If $d=0$ the remainder vanishes identically. For each prescribed natural number $k$, the following three conditions are equivalent. The constants in the bounds may differ.

1. $k=\nu(-c_1(X))$.
2. $\exists C\gt 0,\ \forall t\ge 0,\ C^{-1}(1+t)^k\le V(t)\le C(1+t)^k$.
3. $\exists C\gt 0,\ \forall t\ge 1,\ C^{-1}t^k\le V(t)\le Ct^k$.

[Both implications and independence from the initial data](../../../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean#L22) hold directly for the actual flow. See the [leading term test](../../../test/LeanGeometryTests/Kahler/Integration/Checks/CanonicalGrowth.lean) and the [tests of quantifiers and equivalences](../../../test/LeanGeometryTests/Kahler/Integration/Checks/NumericalDimension.lean).

**Relation to Conjecture 6.3.** The notes use Kodaira dimension $\kappa(X)$ and state the unshifted power bound down to $t=0$. The project [proves for every given immortal flow on a nonempty manifold](../../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean#L49) that the upper bound at time zero with a positive integer exponent contradicts $V(0)\gt 0$. The two treatments of time above are corrections proposed by the project. Lean has yet to supply an explicit geometric counterexample with $\kappa\gt 0$ or a proof of $\kappa\ge0$, $\kappa=\nu$ or the abundance conjecture. The result for 6.3 is still partial.

Proposition 6.4 needs none of these additional conclusions. The [direct proof](../../../LeanGeometry/KahlerRicciFlow/CalabiYau.lean) covers all complex dimensions and allows disconnected manifolds. For $n\ge2$, the [specialization to the quadratic mixed term in the notes](../../../LeanGeometry/KahlerRicciFlow/IntersectionGrowth.lean) deduces from boundedness of the actual total volume that the quadratic mixed intersection number of the canonical class and the first Chern class both vanish. This includes the argument for choosing two slots. The proof first uses the Poisson equation on each component and trace rigidity to show that the class vanishes, then deduces vanishing of all positive-degree mixed terms. An [independent client](../../../test/LeanGeometryTests/Kahler/Integration/Checks/Growth.lean) checks this direction.

## 2. Short-time existence in Theorem 3.5

The [initial compatibility argument](../../../LeanGeometry/KahlerRicciFlow/InitialJets.lean) determines initial derivatives of arbitrary order from the equation and constructs a smooth trial potential before any actual solution is given. The [coordinate version of (3.7)](../../../LeanGeometry/KahlerRicciFlow/ShiftJets.lean#L489) proves convergence of shifts of the actual log-determinant residual in the parabolic Hölder norm on a fixed finite cover by compact chart sets. The cover stays fixed while the smooth trial potential can depend on the prescribed order. See the [independent test](../../../test/LeanGeometryTests/Kahler/Lecture/Checks/ShiftJets.lean). Open steps include comparison with the norm defined in the notes by background covariant derivatives and parallel transport, construction of the corresponding Banach spaces, the linear parabolic initial value isomorphism and regularity of the nonlinear solution. Short-time existence for arbitrary initial data remains unproved.

## 3. The limiting potential and positivity at the terminal time in Section 3.4

Following the notes, assume for contradiction that $0\lt T_{\max}\lt T_{\rm class}$. First choose $S\gt T_{\max}$, the background slope, a positive volume form and an error constant $A$. Only then apply the speed bound for the potential to each solution. Using [compactness at the terminal time](../../../LeanGeometry/KahlerRicciFlow/TerminalJets.lean), the [terminal time theorem](../../../LeanGeometry/KahlerRicciFlow/TerminalMetric.lean#L65) proves that if spatial derivatives of every positive order are eventually bounded on compact subsets of each chart, there is a unique smooth limiting potential. The zeroth-order error is at most $A(T_{\max}-t)$, and spatial derivatives of every order converge uniformly on compact subsets of charts. The Hessian limit and the two-sided comparison of Corollary 3.10 imply positive definiteness of the terminal metric. For the metric itself the direct conclusion is pointwise convergence. The [full type](../../../test/LeanGeometryTests/Kahler/Lecture/Checks/TerminalMetric.lean) includes the positive-order derivative bounds as an additional input.

This step does not derive the estimates on the entire time interval with the precise dependence of constants required by Theorem 3.6. General short-time existence, matching time derivatives on both sides of the terminal time and smooth continuation remain gaps in Theorem 3.1.

## 4. Convergence in Section 5

[Page 38 of the notes](https://arxiv.org/pdf/1508.04823v5#page=38) first fixes a solution for all time. For negative first Chern class, [compactness of closed forms](../../../LeanGeometry/Geometry/Complex/ClosedFormCompactness.lean) and [identification of the limit](../../../LeanGeometry/KahlerRicciFlow/FlowCompactness.lean) reduce convergence and uniqueness in Theorem 5.2 to local derivative bounds of all orders and also prove the converse implication. The required compactness follows from the local derivative bounds without assuming a candidate limit or a convergent subsequence.

[Time rescaling](../../../LeanGeometry/KahlerRicciFlow/TimeSlab.lean) yields a common two-sided comparison of metrics for every starting time and handles zeroth-order coordinate norms without further conditions. The [final reduction](../../../LeanGeometry/KahlerRicciFlow/Midpoint.lean#L19) still requires an interior estimate of positive order. For unnormalized flows with arbitrary initial data satisfying a fixed two-sided comparison, the derivative bound at the midpoint of a unit time interval must be independent of the initial data. See the [independent client](../../../test/LeanGeometryTests/Kahler/Integration/Checks/Midpoint.lean). This is part of what Theorem 3.11 requires and remains unproved. Constructing a solution for all time from arbitrary initial data also requires Theorem 3.1.

## 5. Review record

The source links above point to current providers. This independent statement review used the first 12 characters of the SHA-256 hashes of four [historical files](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/README.md). The numerical dimension is a different choice of exponent from the one in the notes. The additional positive-order derivative bounds are still to be proved. See the [verification report](Verification.md) for separate results on compilation, axiom traversal and kernel checking.

| File | SHA-256 prefix |
|---|---|
| CanonicalGrowth.lean | 3d2d1eb69374 |
| NumericalDimension.lean | fcaf4d4f0374 |
| TerminalMetric.lean | 09657993fb72 |
| TerminalJets.lean | e417a4f8d8b8 |
