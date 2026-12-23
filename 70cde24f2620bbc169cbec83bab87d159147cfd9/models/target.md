# C1 · Independent specification before inspecting the three adapters

Reviewer Codex /root/review_models. Starting LeanGeometry f2d5ae9cb53fabfc375861db1970cb97fe18b293.
Scope is the seven named entries in scope.tsv. The specification comes from the static
conventions of roadmap/gmt-and-mcf.md and the following models.

* OpenGA 91145620382c5e7d138ebaa77f921b316161b95d,
  OpenGALib/GeometricMeasureTheory/Grassmannian.lean lines 28–75,
  including the module visibility adaptation in OpenGACompat.
* FormalPapers 91adefe6461210c45db016e24d90cbff62062886,
  PaperLib/MeasureTheory/Geometric/ProjectionGrassmannian.lean lines 348–453.
* TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0,
  TauCeti/Geometry/MeasureTheory/Rectifiable/Basic.lean lines 43–60.
* LeanGeometry/Ilmanen1995/SurfaceVarifold.lean lines 15–30 and
  LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean lines 23–44 at the starting revision.

### OpenGA to operator models

For every real finite-dimensional inner product space E in any universe, and each natural m,
require an isometric equivalence OpenGA.Grassmannian E m ≃ᵢ ↥(MeasureTheory.projectionGrassmannian E m).
For E as above and m fixed at 2, also require an isometric equivalence
OpenGA.Grassmannian E 2 ≃ᵢ LeanGeometry.Ilmanen1995.SurfacePlane E.
For each equivalence e respectively the caller must get

1. (e P).val = P.projection (= P.plane.starProjection) for every plane P,
2. (e.symm Q).plane = LinearMap.range Q.val.toLinearMap for every operator Q.

Here the first operator model includes exactly real self-adjoint idempotents with trace ↑m.
The second includes exactly orthogonal projections onto real subspaces of dimension 2.
Both are subtypes in the ambient continuous endomorphisms with operator norm.
The subspaces are unoriented. No choice of frame survives either map.
The equalities specify which isometry is meant, even where orthocomplementation happens
to preserve dimension. The inverse is the image, not the kernel. Include the empty
Grassmannian (m larger than ambient dimension), the zero plane and full plane. Do not
assume m > 0, an upper bound, or a Borel structure on E. A bundled isometry should give
both inverse identities and continuity. Measurability follows on the induced Borel models
where those structures are available. Check the actual instance/import requirements,
separating any such consequences from the seven exports. No equality of other
projection norms, pushforward theorem, affine model or oriented variant is expected.

### Countable rectifiability

For every E in the local surface convention with its Borel structure and every A : Set E,
require LeanGeometry.Ilmanen1995.IsCountablySurfaceRectifiable A ↔
TauCeti.CountablyRectifiable 2 A. Neither A nor its parameter domains need be
measurable. No mass bound or tangent premise. The same target-space null ideal
μHE[2] is used on A minus the union, with no converse inclusion required.
On the left an arbitrary countable small index type (including empty) supports one
domain in ℝ × ℝ per index, a total map Lipschitz on that domain and a nonnegative
constant per map. On the right the index is ℕ and the domains are subsets of
EuclideanSpace ℝ (Fin 2) with Lipschitz functions on the subtypes. These parameter
metrics differ. A bi-Lipschitz change suffices. Patches, index set, constants and the
exceptional set may change between sides. Neither an isometry between parameter spaces
nor a measurable tangent, a representation of measures or a multiplicity assertion
is entailed. Check whether typing of the original local predicate allows weaker E.
