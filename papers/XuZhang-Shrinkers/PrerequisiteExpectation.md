# Smooth prerequisites expected from the sources

Independent first reading by `prereq_review`, before exposure to any candidate
or prior judgment. The supplied Xu–Zhang *On the Structure of Kähler-Ricci
Shrinkers* has no printed date. Line references below use the supplied TeX
(SHA-256 prefix `0f1758e9293cca53`), with numbering from the PDF
(`12128f335a675925`). These are the calls for Theorem 1.2, hence also for
Corollaries 1.3 and 1.4. Theorem 1.5 uses a separate singular definition
(lines 305–315) citing Sun–Zhang **II**, a different paper from the supplied
Sun–Zhang. The three smooth inputs do not imply the singular claim.

## Common conventions

For a smooth connected complete Kähler shrinker of complex dimension
$n$, use $D=i\partial\bar\partial$, $\omega(U,V)=g(JU,V)$,
$\mathrm{Ric}(\omega)+Df=\omega$ and real holomorphic $\nabla_g f$.
The real soliton equation gives $J\nabla_g f$ holomorphic Killing.
The scale is Definition 2.1 (lines 233–243). For the introduction's
$\lambda>0$, replace $g$ by $\lambda g$ and scale back at the end.
Shift the potential by a constant to have $R_g+|\nabla f|^2=2f$.
Here $R_g$ is the real scalar curvature, $\Delta_g f+R_g=2n$.
The shift needs justification since the equation alone is invariant
under constant shifts. The fibration, flow and estimates use one metric,
one gradient and one fibration throughout.

## Sun–Zhang

*Kähler-Ricci Shrinkers and Fano Fibrations*, arXiv:2410.09661v2,
(1.1), §2, Theorem 3.1 and Proposition 3.10 (pp. 1, 3–5, 12).
For **every** such smooth shrinker, independently of Ricci sign, obtain
both simple connectedness of $X$ and a compatible quasi-projective
structure with a polarized Fano fibration $\pi:X\to Y$. The latter has
normal varieties, a projective surjection, $\pi_*\mathcal O_X=\mathcal O_Y$,
klt $X$ and relatively ample $\mathbb Q$-Cartier $-K_X$. A compact real
torus acts equivariantly, with $\xi=J\nabla f$ on $X$. Its normal affine
base is $\operatorname{Spec}\Gamma(X,\mathcal O_X)$ for **regular**
functions, with unique fixed point and strictly positive $\xi$-pairing
on every occurring nonzero weight. A point base is allowed.

For lines 259–303, 540–555, 663–667 and 778–792, the caller must be
able to use the associated proper holomorphic surjection with compact
connected fibres over an affine base, and the simple connectedness of
the whole manifold for de Rham. Keep the following additional deductions
visible. Over the smooth regular values $S$ (full rank at **every**
point of the fibre), restriction is a proper surjective holomorphic
submersion, with $d=\dim_\mathbb C Y$, $r=n-d$. Generic smoothness gives
a nonempty open locus with dense conull preimage. Remmert reduction,
flow completeness and uniqueness give the descended one-parameter
group preserving $S$. These deductions and the existence of homogeneous
embedding coordinates used below need proof if absent from the inputs.
Allow $r=0$ and $d=0$. Simple connectedness cannot be replaced by
finiteness of the fundamental group for the claimed global product.

## Berndtsson

*Curvature of vector bundles associated to holomorphic fibrations*,
Ann. Math. 169 (2009), Theorem 1.2 (pp. 532–533), §4 (p. 544).
For a smooth holomorphic fibration with compact fibres, Kähler total
space and smooth Hermitian holomorphic line bundle $L$ with semipositive
curvature on the total space, the holomorphic direct image
$E=\pi_*(K_{X/Y}\otimes L)$, with fibres $H^0(X_y,K_{X_y}\otimes L|_{X_y})$
and the fibre integral metric, is Nakano semipositive. Strict positivity
gives the strict version. The squared norm integrates
$i^{r^2}u\wedge\bar u\,e^{-\phi}$ for local weight $\phi$.
The base can be taken connected locally. In general $E$ can have
higher rank.

The actual smooth client (lines 321–359, 620–633) requires only the
following consequence for **any** proper surjective holomorphic
submersion with connected fibres from a Kähler manifold with
$\mathrm{Ric}(\omega)\ge0$. The volume
$\mu=\pi_*(\omega^n/n!)$ is smooth positive and, writing
$\mu=m\,d\lambda_y$ in any holomorphic coordinates,
$\Theta_\mu=-D\log m\ge0$. No completeness or shrinker assumption
is needed here. Use $L=K_X^{-1}$ with the induced metric. The projection
formula and connected compact fibres identify $E$ with $K_Y^{-1}$.
The squared frame norm is the fibre integral of the total volume
density, up to a fixed positive factor if coordinate normalizations
differ. The vertical determinant cancels. This is not the integral
of the induced fibre volume alone. The curvature comes from **Lemma
3.2**, although line 620 cites Lemma 3.3, which assumes that sign.
The identity $\mu_s=e^{-2ds}\Psi_s^*\mu$, invariance under $JW$
and logarithmic concavity require separate arguments.

## Li–Zhang

*Gromov–Hausdorff Limits of Noncollapsed Kähler–Ricci Flows and the
Geometry of Ricci Shrinkers*, arXiv:2607.25644v1, §4.1 and Proposition
4.4 (pp. 19–20, 23–25). Take a **noncompact** smooth complete Kähler
shrinker with its Sun–Zhang fibration. Fix a torus-equivariant affine
embedding $\iota:Y\hookrightarrow\mathbb C^N$ by nonconstant homogeneous
generators. For $h=\iota\circ\pi$ the weights satisfy
$\xi h_a=i\lambda_a h_a$, $\lambda_a>0$, and
$\pi^*\omega_Y=i\sum_a\partial h_a\wedge\bar\partial\bar h_a$.
For each compact $K\subset Y$ there is one $C_K>0$ such that
$|t|(\psi^t)^*\omega\ge C_K^{-1}\pi^*\omega_Y$ on **all** of
$\pi^{-1}(K)$ for **all** $-1\le t<0$. There is no Ricci-sign,
bounded-curvature, circle-action or generically biholomorphic hypothesis.
The biholomorphic locus of their Corollary 4.5 can be empty for $r>0$.

In (4.1), $R_\omega=R_g/2$, $|\nabla^{1,0}f|^2=|\nabla f|^2/2$,
$f_{\rm LZ}=f-n$, $\rho^2=f$. With $t=-e^{-2s}$, $s\ge0$,
$ds/dt=1/(2|t|)$ gives $\psi^t=\Phi_s$ for the real gradient flow
starting at $s=0$. Thus the estimate is for exactly
$\omega_s=e^{-2s}\Phi_s^*\omega$. Li–Zhang set aside the Gaussian when
assuming $\rho>0$. There $\omega_s=\omega$ and compactness of
$\pi^{-1}(K)$ supplies the bound. For compact shrinkers one may
take the point base, or split with $k=0$ directly.

For lines 591–618, on a coordinate ball $B\Subset S$ compare the
embedding form with the fixed flat chart form on a compact neighbourhood
of $K\Subset B$. Pass to the weak limit $\alpha=\pi^*\beta$ and use
submersion coordinates to infer $\beta\ge c_K\omega_B$ almost everywhere
on $K$, with $c_K>0$. This descent and limit passage are additional
steps. The proposition supplies the time-uniform bound upstairs.
Neither smoothness of $\beta$ nor the volume identity is an input.
