# Transfer of a unit tangent

## Statement and scope

Let $E$ be any finite-dimensional real inner product space with its Borel
structure. Fix $m\in\mathbb N$ (including zero), a linear $m$-plane $P$,
$x\in E$, and Borel sets $N\subseteq M$. Write $H$ for Euclidean
Hausdorff $m$-measure, normalized as in $\mu_{HE}[m]$. For a set $S$,
unit blow-up at $x$ to $P$ means $H|_S$ is finite on some neighbourhood
of $x$ and, for every real-valued $\varphi\in C_c(E)$,
$$
 I_S(r)=r^{-m}\int_S\varphi((y-x)/r)\,dH(y)
 \longrightarrow \int_P\varphi\,dH\qquad(r\downarrow0).
$$

Assume $H|_M$ is finite on some neighbourhood of $x$, $N$ has this unit
blow-up, and $H((M\setminus N)\cap B_r(x))/r^m\to0$ in $[0,\infty]$
through positive real radii, using open balls. Then $M$ has the same
unit blow-up. This is the pointwise theorem
`LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff`. It
requires neither membership of $x$ nor rectifiability. Existence of
tangents almost everywhere is outside its scope.

## Argument and sources

Take $R,C>0$ with the support of $\varphi$ in $B_R(0)$ and $|\varphi|\le C$. For small
$r>0$, the rescaled test vanishes outside $B_{Rr}(x)$ and the part of
$M$ in this ball has finite measure. Hence the restricted tests are
integrable and subtraction leaves only the integral over the difference.
With $a(t)=H((M\setminus N)\cap B_t(x))$, we obtain
$$
 |I_M(r)-I_N(r)|\le C r^{-m}a(Rr)=C R^m\frac{a(Rr)}{(Rr)^m}\to0.
$$
Here $a(Rr)$ is finite before real conversion. Continuity of conversion
at zero gives the real limit of the quotient. For $m=0$ the powers are
one. Adding the limit for $N$ proves the assertion.

This follows the hint in `roadmap/gmt-and-mcf.md` and the support
localization in `LeanGeometry/GMT/Rectifiable/Density.lean`. The integral steps use
`setIntegral_eq_of_subset_of_forall_sdiff_eq_zero`, `setIntegral_sdiff`
and `norm_setIntegral_le_of_norm_le_const`. The baseline
`LeanGeometry/GMT/Rectifiable/TangentPlane.lean` supplies the predicates and
`hasUnitTangentAt_plane`. The pinned Tau Ceti
`MeasurableTangent.lean` uses a related almost-everywhere closed-ball
estimate for a cone condition. No matching transfer theorem was found
in the baseline.

## Boundary checks

Work in $\mathbb R^2$ with $m=1$, $x=0$, $N=P$ the horizontal axis.
Here $H$ on a line is length. Both carriers are closed in each example.

* **Distant disk.** Add the closed unit disk centred at $(0,3)$ to
  $P$. For $0<r<2$ the omitted mass vanishes and $M$ has length $2r$ in
  the ball. Every neighbourhood of the disk centre contains a square
  inside the disk with positive side length. Countably many disjoint
  parallel segments of that length inside the square give infinite
  length by countable additivity. Thus local finiteness fails there.
* **Inclusion.** Take $M$ to be the nonnegative horizontal ray. Then
  $M\setminus N$ is empty and $M$ has length $r$ in the ball. With
  $\varphi(z)=\max(0,1-\|z\|)$, scaling gives
  $I_M(r)=\int_0^1(1-t)\,dt=1/2$ at every positive radius, while the
  plane integral is $1$. The failure of unit blow-up also follows from
  `not_hasFlatTangentAt_halfPlane` in `LeanGeometry/GMT/Rectifiable/HalfPlane.lean`.
* **Order of the error.** Add the vertical axis to $P$. Their intersection
  is a single point of zero length. The ball contains total length $4r$,
  with $2r$ in $M\setminus N$, so the omitted mass is $O(r)$ and its
  quotient by $r$ equals $2$. For the same test each axis contributes
  $1$, giving $I_M(r)=2$ instead of the required $1$.
