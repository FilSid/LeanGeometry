# Independent review of the smooth prerequisites

I recorded [the source expectations](PrerequisiteExpectation.md) first.
This is my initial judgment as `prereq_review` on
`5fb0aaf5f00e20a1a3d78afe2aa2473e2a38fc9f`, before reading prior
judgments. I inspected [the proposed scope](Prerequisites.md), the
eight modules below and the matching `Shrinker*` test files. I did
not develop the Lean code or rerun compilation or the axiom audit.

**Verdict.** The narrower analytic targets serve the smooth application.
The reviewed Lean statements support the intermediate deductions listed
below under their explicit hypotheses. **The three prerequisites and
the main results remain open.** The two proposed analytic arguments
are plausible with the conditions below. Neither argument is a Lean
proof. This review does not freeze declarations or cover the singular
theorem, earlier dependencies in full, external drafts or later edits.

## Fibration and local geometry

- `HomogeneousGradient` derives a unique descended flow, diagonal formula,
  ambient holomorphic germs and invariance of regular values. The equation
  is for the **real gradient**. Holomorphicity converts the source's
  $J\nabla f$ eigenvalue $i\lambda$ to $\lambda$. Complex weights are
  legitimate for this descent alone. The proof uses the weight at time
  zero at every point, the flow law and separation on a quotient.
- `RegularFiber` supplies the complex manifold and injective inclusion
  differential by local analytic level sets and a left inverse.
  `PrimitiveBall` produces one ball, the entire open preimage, compact
  preimages of compact subsets, a submersion and a holomorphic section
  through the chosen point. The definition of regularity tests every
  point of the fibre and uses an embedded chart with a local
  holomorphic left inverse. A regular value alone need not be in
  the image. The ball result takes an actual point.
- These calls assume a projection and regular data. They give neither
  the Sun–Zhang construction nor connected fibres, a conull regular
  preimage or simple connectedness. The latter may be bypassed only
  by proving a global product on the original manifold. A
  Ricci-nonnegative analytic projection would suffice here if all
  these remaining uses were justified. It would cover only part of
  Sun–Zhang's scope.

## Variance along the lifted orbit

The selected direction suffices for the use of Lemma 3.2 at line 620.
Let $S=S_0-ar$ where $S_0$ is the complex scalar along the orbit,
$Q=\nabla f$, $R=\mathrm{Ric}_g(Q,Q)$ there. The volume derivative
is $2(an-S_0)$ before the factor $e^{-2adt}$, so $\rho'=-2S\rho$,
$S'=R$ and $(\log\int\rho)''=4\operatorname{Var}(S)-2\mathbb E R$.
These formulas use the transported **ambient** volume relative to a
fixed base frame, including the horizontal Jacobian.

A necessary distinction concerns the proposed Levi identity. If
$\rho$ is relative to a fixed fibre measure of density $m_0(z)$, the
weight in holomorphic coordinates is $-\log(\rho m_0)$.
Dropping $m_0$ can change its vertical curvature. For instance a fixed
positive-curvature fibre with $\rho=1$ has zero Levi form of
$-\log\rho$. One must justify the complex-time holomorphic lift,
the nonvanishing ambient Jacobian and invariance under imaginary time.
Then for $\zeta=t+i\tau$ the weight's complex Hessian has
$\zeta\bar\zeta$ entry $R/2$, mixed entries $\bar\partial S$ and
vertical block $B$. Semipositivity gives
$|\partial S(Z)|^2\le (R/2)B(Z,Z)$. This is the compatibility
condition needed for a general weighted inequality. Arbitrary smooth
positive densities or complex observables alone carry no such bound.

For $T u=-\operatorname{div}_{\rho m_0}Z$ with $Z$ the metric dual
of $\bar\partial u$, the required integrated complex Bochner estimate
is $\int B(Z,Z)\le\int |Tu|^2$ in this same measure. The nonnegative
remainder uses the Kähler symmetry of the differentiated gradient.
Together with integration by parts and density of the range in mean-zero
complex $L^2$, the block estimate gives $2\operatorname{Var}(S)\le
\mathbb E R$. The smooth real observable suffices for this application.
This directional argument need not establish arbitrary-rank Nakano
positivity or even positivity in all base directions.

- `FiberVarianceStokes` proves smoothness and zero complex integral of
  the weighted divergence on a compact Hausdorff Kähler manifold.
  Reweighting by the volume ratio and using $-i Z$ for the imaginary
  part matches the factor $2\operatorname{Re}$ in real divergence.
  Finiteness and positive measure of nonempty open sets are proved.
  Weak kernel regularity, the Bochner estimate and its use with the
  specific fibre weight remain additional obligations.
- `FiberLogConcavity` proves concavity on $[0,\infty)$ from the
  variance bound for $t>0$ and the two differential identities. A
  nonzero finite measure, compact space, positive density and joint
  continuity ensure finite moments and positive denominators.
  The test of the quotient derivative centers at a fixed time.

## Static alternative to the Li–Zhang estimate

This comparison works mathematically under real soliton conventions
with $a>0$, Hamilton-normalized proper $F\ge0$,
$L=\Delta_g-\nabla F\cdot\nabla$, $LF=2a(n-F)$ and
$|\nabla F|^2\le2aF$. These inputs, especially properness, must be
available at the call. Take a real rate $\lambda$, $u=\operatorname{Re}h$,
$\Delta_g u=0$, $\nabla F\cdot\nabla u=\lambda u$ and $W=|\nabla u|^2$.

1. For $0<\tau\le1$, $L_\tau=\Delta_g-\tau\nabla F\cdot\nabla$
   gives $L_\tau F\le2a(n-\tau F)$. Integrating the weighted divergence
   of $\chi_R(F)u^2\nabla F$ with a decreasing cutoff, equal to one
   through $R$ and zero above $2R$, bounds
   $\int\chi_R(F)(a\tau F-an-\lambda)u^2 e^{-\tau F}\le0$.
   The negative part lies in a fixed compact sublevel. Hence $u$
   is square integrable. Testing $L_\tau u=-\tau\lambda u$ against
   $\chi_R^2 u$ gives $\int W e^{-\tau F}<\infty$, since the squared
   cutoff gradient is $O(1/R)$. Integrals here use Riemannian volume.
2. Bochner gives $LW=2|\nabla^2u|^2+2(a-\lambda)W$. Ordinary Kato
   yields $L\sqrt W\ge(a-\lambda)\sqrt W$ on $W>0$. Write
   $q=(\lambda/a-1)/2$. For $q>0$, $P=(F-C)^q$ on $F>2C$ satisfies
   $$(L+2aq)P=q(F-C)^{q-1}
     \left[2a(n-C)+(q-1)|\nabla F|^2/(F-C)\right]<0$$
   when $C>n+2\max(q-1,0)$. Hence with $v=\sqrt W/P$,
   $\operatorname{div}_F(P^2\nabla v)=P L\sqrt W-\sqrt W LP\ge0$.
3. Choose $M>0$ strictly above $v$ on an inner compact collar. For
   $s=v-M$, $\psi=s_+^2/(1+s_+)$ is $C^1$ with
   $\psi^2/\psi'=s^3/(2+s)\le s^2$ on $s>0$. Test with
   $\chi_R^2\psi$. Its support stays away from $W=0$ and the
   exterior boundary. Cauchy–Schwarz bounds
   $\int_{s>0}\chi_R^2 P^2\psi'|\nabla v|^2 e^{-F}$ by
   $4\int W|\nabla\chi_R|^2 e^{-F}\to0$. Use a divergence theorem
   accepting $C^1$ tests or justify approximation. Thus $v$ is locally
   constant above $M$, impossible there by the strict drift.
   For $\lambda=a$ take $P=1$ globally and anchor $M$ strictly above
   one point on the connected manifold. A higher constant level
   would be both open and closed. For $\lambda<a$ use $P=1$ and
   every $M>0$ with strict drift, giving $W=0$.
4. Consequently $W\le C'(1+F)^{\lambda/a-1}$ for $\lambda\ge a$.
   The squared dual norm of $du$ in $e^{-2at}\Phi_t^*g$ is
   $e^{-2(\lambda-a)t}W(\Phi_t x)$. Since
   $F(\Phi_t x)\le e^{2at}F(x)$ for $t\ge0$, this gives a uniform
   bound on compact preimages, also for imaginary parts and finite
   tuples. Different norm conventions in finite dimension only change
   the constant. The original $W$ barrier uses exponent $2q$.
   Its suggested $e^{F/2}$ adjoint test needs the extra
   $\tau=1/2$ integrability above and control of positive-part
   smoothing. The square-root comparison avoids that extra weight.

## Limit and saturation

- `MatrixEvolution` differentiates the rescaled matrix with derivative
  twice the rescaled $Df$ matrix minus $2a$ times the rescaled metric.
  The same pullback is used throughout. The hypotheses include the
  gradient flow, holomorphicity and joint regularity.
- `PrimitiveLower` needs a bound uniform in nonnegative time at each
  regular point, weaker than the Li–Zhang compact-set bound. The
  section and local inverse force injectivity in section directions.
  Monotonicity gives a genuine matrix limit. Positivity and a positive
  determinant follow for the section matrix. Identification with a
  weak base Hessian needs separate work.
- `PrimitiveRigidity` gives a common positive constant for the vertical
  pushforward and all normalized projected measures, plus almost
  everywhere saturation upstairs for $d>0$. The proof exploits lower
  bounds at countably many times and compares representatives at each
  fixed time. It assumes the positive limiting determinant, weak
  Hessian input, domination and a family of representatives with
  almost everywhere concave log trajectories. Its positivity, domination
  and local upper bound hypotheses on the approximating forms quantify
  over **all real** indices. In applying it, clamp the family at
  $\max(t,0)$ because the forward upper bound alone does not cover
  negative times. The constant is relative to chart Lebesgue measure.
  Identification with the manuscript's normalized fibre integral and
  the case $d=0$ require separate arguments.

Each of the eight like-named tests is registered and invokes its public
statement with `assert_no_sorry` checks. Those calls check the partial
interfaces. They do not instantiate them from a complete shrinker.

## Comparison after recording the initial judgment

The [earlier smooth review through b29101b1](Review.md#independent-smooth-source-review-through-b29101b1)
agrees about the missing analytic inputs, the scope of the variance
argument and the common constant. In the matrix convention above,
$D|z|^2$ is twice Euclidean area on each complex line. Thus the
expected constant relative to chart Lebesgue measure is $2^d V_F$.
The full fibre density distinction above clarifies which negative
logarithm has the required curvature. I found no conflicting verdict.
Build evidence for earlier revisions does not certify this one.
