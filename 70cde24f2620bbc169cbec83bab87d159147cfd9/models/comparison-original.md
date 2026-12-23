# C1 independent mathematical review of the original adapters

Reviewer Codex P6-BC /root/review_models. Original author Hong-Rui.
I derived target.md at f2d5ae9cb53fabfc375861db1970cb97fe18b293 before reading the
adapter code or prior reviews. An intervening change to the license descriptions in
README.md and roadmap/README.md produced 264de5e3c42f1ccb393d8792227fb0087e05295c.
I checked that diff. The seven declarations, dependencies, static specification and
tests were unchanged. The precheck logs refer to the latter revision. These notes
are independent mathematical judgments for specific imports. The lead handles the
strict main-library build, tests, library axiom audit and formal issuance.

## Plane models

The intended ambient E is arbitrary in Type u, with NormedAddCommGroup, real
InnerProductSpace and FiniteDimensional instances. These are exactly the ambient
conventions of the model types. The only additional parameter of the PaperLib
adapter is m : ℕ. The two-plane adapter fixes 2. The four simp lemmas universally
quantify a plane on the appropriate side, with E and (if present) m implicit.
They do not require a basis, a frame, an orientation, m positive, a proper
subspace, a dimension bound, a nonempty Grassmannian, or a measurable space on E.

I traced the original OpenGA 91145620382c5e7d138ebaa77f921b316161b95d
Grassmannian file and its generated OpenGACompat copy. The module patch changes
export visibility and imports. The underlying point is a submodule with a proof
of its real finrank. Its projection is the ambient orthogonal projection. The
metric is induced by this injective map into continuous endomorphisms and the
measurable space is Borel. Both target types inherit the ambient operator norm
on a subtype. Hence distance preservation by the stated forward maps holds by
definition. This is stronger than mere topological equivalence. No assertion of
equality with a Hilbert–Schmidt or matrix Frobenius norm is appropriate here.

### LeanGeometry.Compat.Grassmannian.PaperLib

Lines 21–24 use the actual submoduleEquivProjectionGrassmannian from FormalPapers,
not a separate proof of bijectivity. Lines 28–32 reduce to the underlying maps.
I checked PaperLib/MeasureTheory/Geometric/ProjectionGrassmannian.lean lines
348–453 at 91adefe6461210c45db016e24d90cbff62062886. Its codomain requires
self-adjointness, idempotence and trace equal to the cast of the rank. An
orthogonal projection has these properties. Conversely for such an operator Q,
Qx belongs to the range and x − Qx is orthogonal to Qy for each y by self-adjointness
and Q² = Q. This identifies Q with the orthogonal projection onto its range.
The trace formula and injectivity of ℕ → ℝ then identify the range's dimension.
The other inverse identity is range of starProjection equals its subspace.
The inverse .val.range in the adapter is definitionally LinearMap.range of the
underlying linear map. No ambient operator outside the subtype is accepted.

Paper.lean verifies the exact bundle, projection, range, inverse laws, three
algebraic conditions, distance formula, measurable equivalence, the nonempty
iff m ≤ finrank criterion and the concrete preimage of PaperLib's horizontal
rank-one projector. Its fixed-vector and nonzero-rank kernel tests separate
the given map from e.g. passing to orthogonal complements at half dimension.
The criterion includes rank zero, the full rank and empty out-of-range models.
The pin's submodule correspondence supplies an Equiv. The adapter contributes
the isometry on the OpenGA metric and simp endpoints in the OpenGA vocabulary.
In particular Compat/Varifold/Basic.lean consumes the projection membership.

### LeanGeometry.Compat.Grassmannian.Surface

LeanGeometry/GMT/Varifold/Surface.lean publicly imports Ilmanen1995/SurfaceVarifold.lean.
The latter's lines 15–30 store an ambient operator and a mere existential proving
that it is some two-dimensional subspace's star projection. The record itself
contains no preferred subspace. Lines 19–32 of the adapter build the forward
map by ofSubmodule. Its inverse uses the range directly and uses the existential
only to show the rank and the right inverse. The left inverse follows from
range_starProjection. The right inverse substitutes the witness and rewrites
the range of that projection to the same submodule, then uses subtype extensionality.
There is no choice of basis or ambiguity of inverse. Lines 36–40 are the actual
reduction rules. The special rank is forced by SurfacePlane, with no assumption
of ambient dimension two or greater.

Surface.lean checks both directions, the fixed-vector characterization, distances,
Borel equivalence and the preimage of every SurfacePlane.ofSubmodule. It excludes
the kernel even where the dimensions could agree. It proves the exact
nonemptiness criterion by restricting a standard orthonormal basis when possible.
The new bundle relates a local existential model to OpenGA and is not supplied
by the upstream trace-based correspondence.

Each narrow import supports conversion to a measurable equivalence without
additional instance parameters on E. The PaperLib adapter publicly imports
the Borel structure on continuous linear maps. The surface model explicitly
takes the Borel measurable space. Joint.lean also checks agreement on every
vector in both conversion orders and equality after pushing an arbitrary
surface-plane measure through the composition and back. This last fact follows
from the two Borel structures, map_map and map_id. It is a client, not an
additional export. The seven names do not by themselves assert varifold
integrality, orientation, tangent existence, pushforward identities on position
and plane, or equivalence with arbitrary operator-valued measures.

## LeanGeometry.Compat.Rectifiable.Surface, original statement

The original theorem takes E : Type u with NormedAddCommGroup, NormedSpace ℝ,
FiniteDimensional ℝ, MeasurableSpace and BorelSpace. It is an unconditional iff
on every A : Set E. This covers the finite-dimensional inner product target
and also non-Hilbert real normed targets such as ℝ × ℝ with its max norm.
It is more restrictive than the common domain of the two predicates. The
local IsCountablySurfaceRectifiable needs only the normed additive group
and Borel structures. The TauCeti predicate uses any Borel extended metric
space. The original finite-dimensional restriction enters through a global
extension step in the reverse proof.

I traced Ilmanen1995/IntegralSurfaceVarifold.lean lines 38–44 and TauCeti's
Rectifiable/Basic.lean lines 43–60 at d91980bdc255e6e50506be147ad9bcb88eb9fcc0.
The former quantifies a countable small index type, domains in ℝ × ℝ, total
maps into E and nonnegative Lipschitz constants per domain. The latter
quantifies domains indexed by ℕ in EuclideanSpace ℝ (Fin 2) and maps on the
domain subtypes, each with its own nonnegative Lipschitz bound. Both use
the same normalized μHE[2] on the missed subset of A, evaluated even without a
measurability assumption. Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Geometry/Euclidean/Volume/Measure.lean lines 61–74, uses a positive Haar
normalization of Hausdorff measure in the ambient metric. No comparison of
areas across distinct parameter norms is required. Neither a measurable set,
finite area, surjectivity onto A, exclusion of points outside A, a tangent
field nor multiplicity is part of the claim.

The original adapter at lines 23–34 chooses a continuous linear equivalence
using finrank two of both parameter spaces. Each direction is Lipschitz and
surjective. The full product plane is the image of Euclidean space, so all
domains are TauCeti rectifiable by monotonicity. On-domain Lipschitz maps
give rectifiable images. Countable unions, including the empty union, and
mono_ae pass to A using precisely the original null omission. I checked
TauCeti's image lemma, which restricts to parameter points mapping into
the given domain and bounds the image of the remaining null set. No
measurability or global Lipschitz assumption slips into this direction.

Lines 35–40 of the old proof use TauCeti's exists_lipschitzWith_cover (lines
227–256). Each subtype map is extended to a global Lipschitz map in a
finite-dimensional real normed target. That extension can enlarge its
image. Measure monotonicity preserves the null conclusion even when the
exceptional set shrinks. Precomposition with the inverse coordinate change
preserves the extended image by surjectivity. This suffices for the iff.
The reparameterization observation in the module documentation applies
to fixed patches. It does not give preservation of the original exceptional
set by global extension or identify witnesses across the two definitions.

Rect.lean verifies the equivalence and extracts the raw existential conclusions
both ways. It checks arbitrary subsets of both planes, empty indices on every
null set and invariance under equality almost everywhere. A diagonal vector
shows that the coordinate map from the Euclidean plane to the product plane
is not an isometry. A singleton and an empty patch show how extension can
change the exceptional set without changing its nullity. Both controls are
proved rather than inferred from elaboration failures.

The prior preliminary discussion in P6-review/math-review.md, point 1,
agrees on the null omission and on the absence of an almost-everywhere
tangent theorem. I found no earlier independent certificate of these
seven claims in the supplied scope. A broader iff is under review separately.
The unchanged Group.lean client in before-general/ fails on the old
theorem because the real normed-space instances are absent. GroupInputs.lean
succeeds for its positive-area example, so this restriction affects an actual
case allowed by both definitions.

## Reproduction and limits

All evidence here stays outside the checkout. The command for a fresh
preliminary run at 264de5e is
`bash run.sh fresh Paper Surface Rect GroupInputs Joint` in models/.
It invokes lean with autoImplicit false, warningAsError true and one thread
on each independent file. precheck/inputs.log records toolchain, pins, current
head, LEAN_PATH and hashes. The five clients passed. Each of the seven target
names individually reported propext, Classical.choice and Quot.sound only.
A second command `bash run.sh old-limit GroupInputs Group` intentionally fails
on the old theorem, as recorded in before-general/. Earlier draft and
trial-group logs record corrections to my test terms. They are not acceptance
runs. No Lake build, source edit, publication or certificate issuance by this
reviewer. The final revision requires comparison and reruns.
