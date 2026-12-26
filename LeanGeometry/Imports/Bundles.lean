/- The general trivial-connection regularity proof below is adapted from Qin's
DifferentialGeometry (13c41a632efb8fbf93101c8a20f2a9214ab33240).
Copyright 2026 The DifferentialGeometry contributors; Apache-2.0.
See external/differential-geometry/LICENSE and external/differential-geometry/NOTICE. -/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Bundle connections

Use Mathlib's `CovariantDerivative` API. On a finite-dimensional real
`C²` manifold with a `C¹` Riemannian metric, `leviCivitaConnection` in that
namespace constructs the connection on the tangent bundle.
For a trivial vector bundle, use TauCeti's canonical connection. Its
`CovariantDerivative.trivial_apply` computes the manifold derivative of a section.
The instance below preserves the generality of Qin's original regularity proof
without introducing a second connection.
-/

public section

open Bundle
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [IsManifold I 1 M] (n : ℕ∞ω)

/-- The canonical trivial connection is smooth to every order over a
nontrivially normed field on a `C¹` manifold. The proof is adapted from
`DifferentialGeometry/Geometry/Connection/Trivial.lean` in Qin's
`13c41a632efb8fbf93101c8a20f2a9214ab33240` (Apache-2.0). This instance
is a fallback to TauCeti's real-manifold instance. -/
instance (priority := 900) trivial_contMDiff :
    ContMDiffCovariantDerivative (trivial (I := I) (M := M) F) n where
  contMDiff := by
    constructor
    intro σ hσ
    rw [contMDiffOn_univ] at hσ ⊢
    intro x₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hσ' : ContMDiffAt I 𝓘(𝕜, F) (n + 1) σ x₀ :=
      (contMDiffAt_section_iff (F := F) (E := Bundle.Trivial M F) x₀).mp (hσ x₀)
    have h := hσ'.mfderiv_const (m := n) (le_refl _)
    convert h using 1
    ext x v
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      TangentBundle.continuousLinearMapAt_model_space,
      trivial_apply, mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq]
    rfl

end CovariantDerivative

end
