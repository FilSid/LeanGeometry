# R-Volume (Max) · XZ03 · Stage 1 independent expectation

Recorded before seeing a candidate, proof, check, review, or handoff. This is a source expectation and proposed test of applicability. It gives no verdict on any implementation.

## Sources and scope

* Song Sun and Junsheng Zhang, *Kähler-Ricci shrinkers and Fano fibrations*, arXiv 2410.09661v2 as assigned, local `../references/sun--zhang.pdf`, SHA-256 9c1819291ef306dd40064316e616e7fe02cc0aa40d1a7b34b384b7947ecef069. Inspected printed pp. 5–7, especially the setting after Lemma 3.3, (3.3), Lemma 3.4, (3.4)–(3.15) and its use in (3.16).
* Tongxin Xu and Zhenlei Zhang, *On the Structure of Kähler-Ricci Shrinkers*, supplied `../references/manuscript.tex`, SHA-256 0f1758e9293cca53b79d0df8d3b2886a8b7530718785c48e6069b307c092f5cf. Relevant passages are lines 159–208, 233–314, 319–338 and 743–793.
* The requested ordered targets are Xu–Zhang Theorem 1.2, Corollaries 1.3 and 1.4, and Theorem 1.5. The item here is one prerequisite of the smooth structure theorem quoted in their preliminaries. No correction to the printed source was agreed. No input from other papers cited in the two texts is assumed to have been checked.

## Data and quantifiers

In the noncompact case of Sun–Zhang Theorem 3.1, take an arbitrary complete smooth Kähler–Ricci shrinker of complex dimension \(n\), in the convention
\(\operatorname{Ric}(\omega)+i\partial\bar\partial f=\omega\).
There is no Ricci sign hypothesis for this result. Set \(\xi=J\nabla f\), use its compact torus, and keep the choice of normalized Hamiltonians in (3.1)–(3.2). For an eligible nearby \(\eta\) generating an effective circle, use the same proper, bounded-below \(u=u_\eta\) with
\[
\eta=J\nabla u,\qquad \iota_\eta\omega=-du,\qquad
\Delta_\omega u+u+\tfrac12(J\eta)\cdot f=0 .
\]
An additive shift of \(u\) cannot be made independently of the level parameter. The normalization of \(f\) in (3.1) must be reconciled with any different additive convention at a caller. Neither \(\eta=\xi\) nor a periodic soliton field is required.

For **each regular value \(z\) in the image**, take the reduction of \(u^{-1}(z)\) by that circle, with its induced normal quotient \(X_z\) of complex dimension \(m=n-1\), quotient singularities, reduced orbifold Kähler metric \(\omega_z\), boundary \(D_z\) and associated orbifold Hermitian line bundle \(L_z\). This is a compact connected level in the source setting. The action is locally free there and can have finite stabilizers. Use the same family of reductions in local holomorphic identifications near this regular level to interpret \(\partial_z\omega_z\). The printed curvature of \(L_z\) is \(-i\partial_z\omega_z\). The \(f\) and \(|\nabla u|^2\) on the quotient are the descended restrictions of the original invariant functions. Regularity gives \(|\nabla u|^2>0\) there. No globally free action, smooth coarse space, global choice of volume frame, or deletion of the branch set should be needed.

## Printed statement and an issue to retain

In (3.3), \(D_z=\sum_\alpha(1-1/r_{z,\alpha})D_{z,\alpha}\) is the effective rational divisor, with \(r_{z,\alpha}\) the generic stabilizer order along that component and cone angle \(2\pi/r_{z,\alpha}\). The singular set of the coarse space is also allowed. The current of integration has the **same** weights, using each reduced component once.

Page 6 immediately below (3.3) literally says “complex codimension 2 loci (in X)” for the nontrivial-stabilizer loci corresponding to the divisor. There is a dimensional difficulty. At a regular level, a fixed stratum of a finite subgroup has \(\eta\) and \(J\eta\) tangent, so \(u\) restricts to a submersion there. Intersecting the level and dividing by the circle removes two real dimensions both on the stratum and on \(X\). A stratum of complex codimension \(c\) therefore projects in complex codimension \(c\). A generic branch divisor corresponds locally to **real** codimension two, or complex codimension one, upstairs. Complex codimension two would generally produce no divisor there. Preserve this printed qualification as unresolved. The divisor calculation below uses the components on the quotient in (3.3) with their stated orders and angles. It does not justify the printed upstairs identification or authorize silently changing it. Any claim covering that identification needs an explicit resolution.

## Metric volume and weak equality required

1. On the free locus, use the volume density of the actual reduced metric. In the local holomorphic frame \(\Omega_R\) of pp. 6–7,
   \[
   \omega_z^m=V\,i^{m^2}\Omega_R\wedge\overline{\Omega_R},\qquad
   \operatorname{Ric}(\omega_z)=-\tfrac12d_Rd_R^c\log V=-i\partial\bar\partial\log V.
   \]
   The total-space calculation uses \(h^{-1}=|\nabla u|^2\), \(h^{-1}V\) in (3.8) and \(F=f-\log(h^{-1}V)\). The apparent constant in (3.12) is removed using (3.2), (3.13)–(3.15). The coefficient in the final identity must be \(-z\), with no free shift. Positive constant changes of volume normalization do not affect its log curvature. Using an unrelated density would require a proved comparison.
2. The metric volume on the coarse quotient must agree with its orbifold lifts, including at nonfree orbits. In an effective uniformizing chart \(q:\widetilde U\to U=\widetilde U/G\) the expected measure is \( |G|^{-1}q_*(\widetilde\omega_z^m)\), using the same top-power convention on both sides. The relation must hold for the induced metric and glue on overlaps, with no arbitrary extra mass on exceptional sets. This operation differs from pushing forward the ambient shrinker volume. The latter is used much later for a different map in Xu–Zhang.
3. A local test at a smooth generic branch component is \(q(a,y)=(s=a^r,y)\) in a transverse coordinate with stabilizer of order \(r\). For compatible volume frames the downstairs density satisfies
   \[
   V(q(a,y))\,r^2|a|^{2(r-1)}=\widetilde V(a,y)
   \quad (a\ne0).
   \]
   Thus \(V=|s|^{-2(1-1/r)}B\) where \(B\circ q=\widetilde V/r^2\) is smooth positive upstairs. Smoothness of \(B\) in coarse coordinates need not follow. Both this volume and its logarithmic density are locally integrable in the model. The sign and multiplicity follow from
   \(i\partial\bar\partial\log|s|^2=2\pi[s=0]\).
   The coarse log-volume Ricci current contains **positive** \(2\pi(1-1/r)[s=0]\) in addition to the descended smooth orbifold Ricci term. A purely orbifold Ricci form omits this correction.
4. The conclusion must include all finite quotient charts, intersections and higher-codimension singular sets. Page 6 moves to the free locus for the computation. Equality there alone cannot select a current extension, since a divisor current vanishes on that locus. A sufficient check would establish local logarithmic integrability and transformation under volume frames, and prove the ramification formula on finite charts with no residual current. For example, one can compare in a local nonvanishing frame of a Cartier multiple \(kK_{X_z}\), account for the logarithm of its pullback Jacobian divided by \(k\), and push down the ramification current with the chart degree. The order upstairs over a generic component is \(k(r-1)\), and the degree-normalized pushforward after division by \(k\) gives \(1-1/r\). This describes a mathematical check, not an extra printed assumption. An equivalent rigorous extension is sufficient. None of these steps follows merely from equality almost everywhere of smooth Ricci coefficients.
5. For every such reduction, Lemma 3.4 gives on **all of \(X_z\)** the equality of \((1,1)\)-currents
   \[
   \operatorname{Ric}(\omega_z)
      =2\pi\delta_{D_z}+\omega_z-z\,\partial_z\omega_z
        +i\partial\bar\partial\bigl(-f+\log|\nabla u|^2\bigr).
   \]
   In particular against every admissible compactly supported smooth test form of bidegree \((m-1,m-1)\), the first summand pairs as
   \(2\pi\sum_\alpha(1-1/r_{z,\alpha})\int_{D_{z,\alpha}}\phi\).
   The last summand acts by testing the indicated descended function against \(i\partial\bar\partial\phi\). A formulation via charts must entail this identity for the coarse current. For a free action the boundary contribution is zero. A zero-dimensional quotient has no divisor or nonzero \((1,1)\)-term and should not force a new restriction on the eventual shrinker theorem.

## Independent client

Use (3.4) on the very same reduction to remove the global exact term in cohomology. With the stated Chern normalization the required consequence is
\[
[\omega_z]/(2\pi)=-(K_{X_z}+D_z)+zL_z>0
\]
in the sense of classes of (3.16). This requires the actual canonical and divisor classes and \([\partial_z\omega_z]=2\pi c_1(L_z)\), together with positivity of the reduced metric. A client that already assumes the weak equality, the missing branch term, or (3.16) would not test the descent. The regular-level assertion precedes the separate compactness claim for the zero set of \(\eta\). After that claim, the same class inequality is used on a common polarized pair for every sufficiently high level, then for rational levels and nefness in the construction on p. 7.

The outer client is Sun–Zhang Theorem 3.1 as cited at manuscript lines 279–282, yielding the polarized Fano fibration and quasi-projectivity for a smooth shrinker without an extra curvature assumption. Xu–Zhang then use that fibration for flow descent and the regular-base analysis leading to Theorem 1.2 and its corollaries. This isolated current identity supplies neither the entire fibration theorem nor the separate simple-connectivity input at manuscript lines 778–779. Theorem 1.5 concerns singular shrinkers on an already given polarized Fano cone and is not a license to restrict the present reduction to that setting.

## Independence

The session began with standing instructions, the assigned stage and automatically supplied general memory context. That context included broad project history and pointers, with no candidate for this item. No historical file, handoff, roadmap, prior review, proposed type, source code, proof or search result for this item was opened. Only the designated primary passages and standing instructions informed this expectation. No Lean command was run, and no repository file was changed.
