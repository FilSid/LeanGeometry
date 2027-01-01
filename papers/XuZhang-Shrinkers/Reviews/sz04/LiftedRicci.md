# The Ricci pairing on a uniformizing chart

## Source expectation

A new independent reviewer first read Sun–Zhang v2, pp. 5–12, focusing on
(3.2)–(3.16), and Xu–Zhang, lines 259–303, 539–552 and 778–784.
The [source digests](Ratio.md#expectation-from-the-sources) agree.
No correction was adopted. Fix the same effective perturbed circle
from the soliton torus, with $\eta=J\nabla u$ and $u$ proper, bounded
below and normalized by (3.2). Use every nonempty regular level,
without a positivity or rationality condition on the level. By
(3.13)–(3.15) the derivative $\mathcal L_{J\eta}F=-2z$ fixes the constant.

On the ordinary quotient the expected Ricci current is the sum of
$\omega_z-z\partial_z\omega_z+i\partial\bar\partial(-f+\log|\nabla u|^2)$
and $2\pi$ times the weighted divisor with generic coefficient $1-1/r$.
Use every compactly supported smooth form of complementary bidegree.
The reviewer expected that on a finite cover of degree $N$ the smooth
Ricci term and the ramification term would both be pushed forward and
divided by $N$. In $w=t^r$ the Jacobian contributes $r-1$ upstairs.
The complex orientation takes $1,i$ in this order, with
$i\partial\bar\partial\log|t|^2=2\pi[0]$. A divisor of generic order
$r$ downstairs requires the sum of the generic component degrees upstairs
to be $N/r$. The resulting class identity (3.16) would be a real
identity. The algebraicity and simple connectivity arguments are separate.

## Judgment before comparison

Over `e5fbc833` the independent reviewer accepted the ten modules and
their tests in tree `f16f4674c7ccde19ca628b69c50dae28ea1206eb` for the
local conclusion. The [formula](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleRicciTestForm.lean#L63)
pulls the second density back by the first projection. The potential
pairs with the complex Hessian of every compactly supported complex-valued
real $2m$-form on the full lifted overlap in dimension $m+1$. The result
is the smooth height expression wedged with the test, plus
$$
  2\pi\sum_D(r_D-1)\int_D\varphi .
$$
All integrability assertions are proved. A test may meet intersections.
The ordered real basis has product Lebesgue measure. The identity
$\det_{\mathbb R} L=|\det_{\mathbb C}L|^2$ and the positively oriented
normal area form cancel the inverse Jacobian. The tangential exceptional
sets use the intrinsic Haar measures of the individual hyperplanes.

## Reconciliation and checks

After the initial decision the reviewer compared [the earlier](RegularReduction.md)
[overlap](Ratio.md) and [test form](TestForms.md) judgments, the
[checkpoint](../../BranchPause.md) and the earlier volume and arrangement
reviews. The decision stands. The reviewer contributed only an isolated
client, starting from a regular orbit of the effective action. It fixes
a chart and a neighborhood before choosing a test, uses the true level
derivative at unit scale there and verifies the normalized weights
$(1-1/r_D)(r_D/N)$. It also tests pullback without local invertibility.
The lead strictly checked the unchanged client separately with exit zero
in `.research/independent/<sha256>/IndependentSZ85.lean`, SHA-256
`f27dbcb5ea17c4528a04f57f9b7e2e2dea80d7524bf029929e7468ccc8abf7d0`.

The reviewed tree is the tree of `e5196422`. SZ86Ricci attempt 1 passed
on input `73ffd2b053235934d46c8cfed08912374f6dbcebdeedb6ebee01fb6a6c6b1161`
from `handoff-base`. It checked 19 modules and 19 clients and audited
2,850 declarations, 1,243 private, in 171 modules. The only axioms were
`Quot.sound`, `Classical.choice` and `propext`.

Both densities still use the same projection. The arithmetic of weights
does not identify the integral over the divisor downstairs. Change of
cover, normalized pushforward, identification on the ordinary quotient,
global gluing and exclusion of residual terms there remain open. Keep
the actual derivative restricted to a suitable neighborhood and the
isolation hypothesis on a power chart. Zero dimensional reduction
is separate. The codimension on p. 6 and gradient sign on p. 8 remain
textual issues. The global claims and paper endpoints remain pending.
