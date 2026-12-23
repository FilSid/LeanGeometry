# When enlarging a set preserves its unit tangent

## Statement and scope

Let \(E\) be any finite-dimensional real inner product space with its Borel
σ-algebra, \(m\in\mathbb N\) (including zero), \(P\) a linear \(m\)-plane,
\(x\in E\), and \(N\subseteq M\) Borel sets. Write \(\mu=\mu_{\rm HE}[m]\)
for Euclidean \(m\)-dimensional Hausdorff measure. For a set \(S\),
a unit tangent \(P\) at \(x\) means that \(\mu|_S\) is finite on some
neighbourhood of \(x\) and that for every real \(\varphi\in C_c(E)\),
\[
  r^{-m}\int_S \varphi((y-x)/r)\,d\mu(y)
  \longrightarrow \int_P\varphi\,d\mu \qquad(r\downarrow0).
\]

Assume \(N\) has this unit tangent, \(\mu|_M\) is finite on some
neighbourhood of \(x\), and, for open balls,
\[
  q(r)=\frac{\mu((M\setminus N)\cap B(x,r))}
                 {(\operatorname{ofReal}r)^m}
  \longrightarrow 0\quad\text{in }[0,\infty]\qquad(r\downarrow0).
\]
Then \(M\) has the same unit tangent. There is no centre membership,
rectifiability, or global local finiteness assumption. The limit uses
all positive scales tending to zero.

## Argument and sources

Take \(R>0\) with \(\operatorname{supp}\varphi\subset B(0,R)\) and
\(C\ge\|\varphi\|_\infty\). For all sufficiently small \(r>0\),
\(B(x,rR)\) lies in a neighbourhood of finite \(M\)-mass. Both test
integrals localize there and are absolutely integrable. Subtraction gives
the integral over the omitted part of that ball, whose measure is finite.
Thus the absolute difference after normalization is at most
\(C R^m q(rR)\), with a finite ratio and positive denominator. This tends
to zero, including for \(m=0\), when the denominator is one.

The statement uses the predicate in
`LeanGeometry/GMT/Rectifiable/TangentPlane.lean` at revision `f919e7f`.
The argument adapts the compact support localization in
`LeanGeometry/GMT/Rectifiable/Density.lean` to open balls and uses
`setIntegral_sdiff`, `norm_setIntegral_le_of_norm_le_const` and
`ENNReal.tendsto_toReal`. The client uses `hasUnitTangentAt_plane`.
The transfer statement is `LeanGeometry.GMT.hasUnitTangentAt_of_subset_of_tendsto_zero`.

## Three checks in the Euclidean plane

Take \(m=1\), \(x=0\), \(P=L=\mathbb R\times\{0\}\), and \(N=L\).
Length on \(L\) has unit tangent \(L\) by dilation. Each choice of \(M\) is closed.

**Distant closed disk.** Let \(M=L\cup\overline B((0,3),1)\).
The gap is empty in \(B(0,r)\) for \(r<2\), where the mass is \(2r\).
Every neighbourhood of the disk centre contains a square of positive
side length inside the disk. Countably many disjoint horizontal segments
spanning that square each have the same positive length, so the
neighbourhood has infinite one-dimensional measure. The conclusion holds
even though local finiteness fails there.

**Dropping inclusion.** Take \(M=[0,\infty)\times\{0\}\).
The gap \(M\setminus N\) is empty and the ray has mass \(r\) in \(B(0,r)\).
For \(\varphi(z)=\max(0,1-4|z-(-1,0)|)\) every rescaled ray integral
is zero, while the integral on \(L\) is positive. The endpoint fails
the claimed conclusion.

**Replacing little-o by big-O.** Take \(M=L\cup(\{0\}\times\mathbb R)\).
The crossing point has zero length. The added length in \(B(0,r)\)
is \(2r\) and the total is \(4r\), so the ratio is constantly two.
For \(\varphi(z)=\max(0,1-|z|)\), each line contributes one at every
normalized scale by substitution, giving two where the target requires one.
