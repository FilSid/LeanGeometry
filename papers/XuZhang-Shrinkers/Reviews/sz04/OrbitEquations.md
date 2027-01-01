# Equations for the image of a quotient chart

## Source expectation

The independent reviewer first read [the original passages](Ratio.md#expectation-from-the-sources).
Keep one perturbed normalized Hamiltonian and its effective circle for
all nonempty regular levels. Allow finite stabilizers, any sign of the
level and no Ricci sign assumption. For (3.3)–(3.7) a local model for
the ordinary quotient should be a relatively closed analytic subset of
an open set in some complex affine space. Both inclusions are necessary.
The topology and the analytic structure must be compared with those on
the finite quotient. The source does not mandate a choice of coordinates.

For instance, the sign quotient in two complex dimensions has coordinates
$(x^2,xy,y^2)$ with image $ac=b^2$. At its isolated singularity there is
no divisorial coefficient. A power map on a line gives a smooth ordinary
curve with nontrivial boundary coefficient. The two sides of a type I
wall can have the same ordinary curve and different coefficients.
For quotient dimension $m>0$ the intended test bidegree is $(m-1,m-1)$.

## Initial judgment

For tree `b9d365f1e8e2465f3d9e9068c85d67fdbaf5e2bd` over `ec4d4164` the reviewer
accepted the [exact image calculation](../../../../LeanGeometry/Geometry/Complex/OrbitMomentZeroLocus.lean).
Each coordinate is integral over the image of the substitution by
the orbit polynomials. Indeed, coordinate power sums through the group
order occur among these polynomials. Newton's identities and Vieta's
formula give the monic equations. For a common zero of the relations,
the corresponding maximal ideal extends to a proper ideal. A maximal
ideal over it gives a preimage by the Nullstellensatz. Noetherianity
then gives finitely many defining polynomials.

The [actual chart](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleOrbitEquations.lean)
uses one ambient map $P$, open set $W$ and finite family $s$ of
polynomials. Properness and orbit separation give $P(V)=W\cap Z(s)$
on the invariant chart. The restriction to $V$ is a topological
embedding. This includes points with nontrivial stabilizer. The local
inverse in the registered example is used only at free lifts.

The independent client starts from a regular value and an arbitrary
representative. For the same chart, equations and open set it checks
compactness and containment of the full lifted preimages of compact
sets within the prescribed ambient domain. The byte-identical copy
`.research/independent/<sha256>/IndependentSZ103.lean` passed the
lead's strict check with exit zero. Its SHA-256 is
`43ef9953a684ed66801ba9ef12641c44e8ab0e03c8a439552d291e08060a9773`.

## Reconciliation and checks

The reviewer upheld the judgment after checking nineteen prior reviews
and [the checkpoint](../../BranchPause.md). Intersecting the ambient open
set with the complement of the image of the closed exterior of the
slice retains the entire chart image. The compact preimage argument
only requires a bound on supports. It does not require equality of
supports under pullback.

SZ103Equations attempt 1 at `c3c4272c` passed from `handoff-base`, source
digest `776ed95fca600ea8f1cd9a4f245fb2fff8c7242dc5382112d611787db1c09784`.
All 121 affected modules, 121 registered clients and the joint import
passed. The nineteen earlier independent clients passed again. The
audit covered 5,162 declarations including 2,502 private declarations
in 378 modules. Only `Quot.sound`, `Classical.choice` and `propext` occurred.

The cusp example still requires us to compare the structure sheaf
with invariant holomorphic germs. Normality and compatibility on
overlaps remain open. The earlier support conditions, generic order,
chart restrictions and isolation conditions remain in force. The cutoff
limits do not settle arbitrary extensions across deeper strata. The full
test space, prime divisors and ordinary Ricci current, including possible
residual terms, require further proof. The textual issues on pp. 6 and 8
remain open. This review does not establish (3.4), (3.16), Sun–Zhang
3.1 or 3.10 or any of the four Xu–Zhang conclusions.
