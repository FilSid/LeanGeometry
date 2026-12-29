# Independent expectation for Xu–Zhang, Corollary 1.4

Reviewer `rigidity_review` in a fresh context. The lead confirmed selection
of `fork_turns="none"`. Initial context included the user’s side-thread request
for source-faithful proof, with its strategy suggestions. No candidate code,
candidate types, earlier reports or author account examined at this stage.
Preserve this first record separately from judgments and subsequent evidence.

## Source and client before seeing the candidate

Tongxin Xu and Zhenlei Zhang, *On the Structure of Kähler-Ricci Shrinkers*,
supplied undated `references/manuscript.tex`, SHA-256
`0f1758e9293cca53b79d0df8d3b2886a8b7530718785c48e6069b307c092f5cf`.
Use lines 123–136 (any positive shrink rate), 159–165 (Theorem 1.2),
186–192 (Corollary 1.4 and rigidity), 233–256 (unit normalizations),
300 (flow completeness), 778–793 (global product), 795–818 (proof).
[Z.-H. Zhang, arXiv:0807.1581v3, Theorem 1.3(i) and §2](https://arxiv.org/pdf/0807.1581v3#page=2)
confirms that flow completeness needs no Ricci bound, and identifies the
constant in the unnormalized Hamilton identity.
[Petersen–Wylie, arXiv:0710.3174v1, p. 1](https://arxiv.org/pdf/0710.3174v1#page=1)
describes the Gaussian and quotient convention. The operative definition
is Xu–Zhang line 192, in particular finiteness.

Given any complex dimension n, complete smooth connected Kähler manifold
(X,g,J) of complex dimension n, smooth real f with holomorphic gradient Q,
real a > 0, Ric_g + Hess_g f = a g, and constant scalar curvature, obtain
rigidity of X. Constancy may take the form of equality at every pair of
points or a single real c with R_g(x)=c everywhere. Scalar curvature must be
the trace of the actual Ricci tensor, and completeness for the given metric.
Connected nonempty manifolds are the usual convention implicit in the
global splitting. No sign or boundedness for curvature, noncompactness,
pre-normalization of f, distinguished point, pre-existing flow, product,
fibration, simple connectivity or conclusion of Theorem 1.2 is a further
input. Include compact and entirely Gaussian cases and zero-dimensional
factors.

The prewritten client goal is the existence of an Einstein factor N and a
Euclidean Gaussian factor of some real dimension m, a finite isometric group
action on their product and a global isometry of X with the quotient. A
stronger global product supplies the quotient by the one-element group.
For the manuscript's proof the same k, 0 ≤ k ≤ n, and compact connected
Kähler factor N of complex dimension n-k should work throughout. Require
a holomorphic isometric product X ≃ ℂ^k × N from 1.2, Ric_N=a g_N,
the standard Gaussian with potential a|z|²/2 up to additive constant and
translation, and m=2k under real identification of the Euclidean space.
If a quotient is encoded via a map from the product, verify surjectivity,
identification of fibers with orbits, and the quotient metric or equivalent
Riemannian local-isometry data. An equivalence of sets, pointwise tangent
splitting, local product or universal-cover product alone would not suffice.
The original X, soliton and metric must actually participate in the claim.

## Argument to inspect

1. With real trace R=c derive R+|Q|²−2af=B constant. On the Q-flow,
   f∘Φ_s = b+exp(2as)(f−b), with b=(c−B)/(2a). This allows any
   potential shift. A complete flow must be derived before using Ric ≥ 0.
   For instance |Q|²∘Φ_s=exp(2as)|Q|² gives control on finite intervals.
2. Holomorphic pullback and variation of the Kähler form give
   ∂_s Φ_s*ω=2 exp(2as) i∂∂̄f. Integration gives
   a Φ_s*ω=Ric(ω)+exp(2as)i∂∂̄f. Equivalently use the real symmetric
   tensor a Φ_s*g=Ric_g+exp(2as) Hess_g f, with the Kähler naturality
   justified. Positivity and s→−∞ force Ric_g≥0 pointwise on every
   tangent vector. An explicit antiderivative and derivative uniqueness
   suffice for integration. A curvature sign inserted in a helper must be
   discharged without circularity.
3. Apply the proved Theorem 1.2 to those data. Use geometric product
   scalar curvature and flatness to transfer c to N. In real convention
   Δ_N f_N = 2a(n−k)−c. The expression n−k−c on line 817 uses complex
   trace with a=1 if c also denotes complex trace. Do not mix that
   convention with the real Hamilton identity.
4. Integrate on compact boundaryless N to make the constant Laplacian
   vanish. Use integration by parts or harmonic rigidity and connectedness
   to conclude f_N is constant and hence N Einstein. Check that the
   volume has finite positive mass and no default value of an integral
   can stand in for a missing integrability result. Conclude the stated
   rigidity on X using that same factor. No independent rigidity
   classification replaces this argument in the requested scope.

Check the actual public import, a typed application from only those source
inputs, proof dependencies, strict diagnostics, placeholder and transitive
axiom evidence, revision and pending claims separately. Conditional
ingredients can have independent mathematical value without delivering
this client. This expectation is not a verdict or author confirmation.
