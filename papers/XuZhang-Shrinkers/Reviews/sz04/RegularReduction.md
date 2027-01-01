# Regular reductions and the Ricci current

## Source expectation before disclosure

A fresh independent reviewer read the March 2025 Sun–Zhang paper,
pp. 5–12, especially (3.2)–(3.16), and Xu–Zhang, lines 259–303, 539–552
and 778–784. The reviewer had no access to the proposed argument or
earlier assessments at this stage. The following is the reviewer's
expectation, translated from Chinese. No textual correction was adopted.

Fix a holomorphic isometric effective circle with generator
$\eta=J\nabla u$ in the torus of a noncompact shrinker. The proper
Hamiltonian $u$ is bounded below and satisfies (3.2). The soliton
field need not itself generate a circle. For each regular value $z$
in the image, form $X_z=u^{-1}(z)/S^1$ and take the level derivative
on the same local complex quotient. No sign of $z$ or of the Ricci
tensor is imposed. Finite isotropy is allowed.

The required identity on the ordinary quotient is
$$
\operatorname{Ric}(\omega_z)
=2\pi[D_z]+\omega_z-z\partial_z\omega_z+
i\partial\bar\partial(-f_z+\log |\nabla u|_z^2).
$$
Here the coefficient of each component in $D_z$ is $1-1/r$, where
$r$ is the generic stabilizer order. Both terms in the last potential
descend from the same level and $|\nabla u|_z^2>0$. The equality has
to hold against compactly supported forms of complementary bidegree
and commute with restriction. Higher codimension strata contribute
no further term. The codimension in the sentence following (3.3)
requires separate attention.

In free coordinates $w'=A(w)$ the densities satisfy
$V_w=(V_{w'}\circ A)|\det_{\mathbb C} DA|^2$.
The logarithmic correction is pluriharmonic. Changes of coordinates
depending on the level require care in the derivative. By contrast,
$w=s^r$ gives a term $-(1-1/r)\log |w|^2$ in the coarse log density
and hence a positive $2\pi(1-1/r)$ in the Ricci current.
Pushforwards under finite maps must account for their degrees.
The calculation on the free locus and the cancellation of the
constant by (3.2) and (3.13)–(3.15) alone do not imply extension.

The intended application is (3.16) for the same family, with
$\partial_z[\omega_z]=2\pi c_1(L_z)$. Large levels enter Theorem 3.1,
and levels near zero enter Lemma 3.7 and Proposition 3.10.
Xu–Zhang need the associated fibration, descent of the flow, a proper
holomorphic submersion over the regular set, and simple connectivity
of the original manifold. These global conclusions require further work.

## Initial judgment

The independent reviewer accepted the five local results in tree
`2afc435dcb04352ac7dd884afdf9c4a4f6f775e6` over `handoff-base`.
This is the exact tree of `ebc11516`. The review concerns a fixed level
and a quotient of positive complex dimension. The same action, Hamiltonian,
level, lifts and transverse change of coordinates occur throughout.
Preconnectedness is imposed on the ambient manifold
in the earlier construction of the charts.

Write $P_C$ for the full product and $G_C$ for the reduced matrix.
On one neighborhood the [same map](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleRamificationTransition.lean#L83)
gives both
$$
\det G_C=|\det DA|^2(\det G_D)\circ A,\qquad P_D\circ A=hP_C.
$$
The function $d_C=|P_C|^2/\operatorname{Re}\det G_C$ is a corrected
inverse density. It descends continuously to the orbit chart and vanishes
exactly over the reflecting hyperplanes. On an open image $d_D=H d_C$,
where $H$ is positive and continuous and lifts to $|h\det DA|^2$.
The equality extends to the zero set by density and openness.
The logarithmic identity holds almost everywhere upon lifting.
The two weak pairings use the first projection, a common neighborhood
and arbitrary compactly supported real $C^2$ tests on it.
Their integrability is proved separately.

## Reconciliation and checks

Only after the initial assessment did the reviewer compare the
[previous checkpoint](../../BranchPause.md#first-open-use-on-resumption)
and the earlier volume and arrangement judgments in [the index](../../Review.md).
No objection remains to the stated local results. The reviewer wrote
an independent test and did not prove or integrate any part of the candidate.

The [registered client](../../../../test/LeanGeometryTests/ShrinkerCircleRamificationOverlap.lean#L46)
uses the height expression at arbitrary positive scale. At unit scale the
separate client `IndependentSZ81.lean` combines the actual derivative
$-t\partial_t\omega_t$, the transition and the full ramification term
on a smaller neighborhood of the center. The lead checked it separately
with `scripts/research.py check` after a final simplification of the client,
without changing its statement. Its SHA-256 is
`1d81801f9413aee634e8e61b285c35702c20c3416910f2a5fa4294d07b49d2dd`.
It is retained under `.research/independent/<sha256>/`.

SZ81Overlap attempts 1 and 2 checked the candidate and then the
commit, with the same source digest
`68aa4e5742a0e2161867a86de51b98f43c7f9ff34eb8e6a6beaf6413fea27c83`.
The strict build covers five library modules and five registered tests.
The joint audit covers 2,620 declarations, including 1,114 private
declarations, in 156 modules. Only `Quot.sound`, `Classical.choice`
and `propext` occur.

The isolated power chart comparison still requires its isolation
hypothesis. The full current requires complementary forms, changes of
variables, the effective covering degree, identification with the ordinary
Ricci current and the absence of residual currents on exceptional strata.
The zero dimensional quotient is separate. The codimension on p. 6 and
the two gradient signs on p. 8 remain textual issues. No general claim
or paper endpoint has been accepted on this evidence.
