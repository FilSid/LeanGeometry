module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitEmbedding
public import LeanGeometry.Geometry.Complex.OrbitMoments

/-! # Finite dimensional ambient coordinates on a circle quotient chart -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set Topology
open KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- The orbit space of the uniformizer embeds topologically in a finite
dimensional complex vector space. Its coordinate functions lift to
holomorphic polynomials. -/
theorem exists_orbitMoments_comp_proj :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ P : Q → (H ⊕ H → Option (Fin n)) → ℂ,
      (∀ z ∈ C.U, P (C.proj z) = orbitMoments C.ρ z) ∧
      IsEmbedding (fun q : C.V ↦ P q.val) ∧
      ContDiffOn ℂ ω (P ∘ C.proj) (C.U : Set (Fin (n + 1 - 1) → ℂ)) := by
  let := C.finite
  let := Fintype.ofFinite H
  obtain ⟨P, hP, he⟩ := C.exists_isEmbedding_comp_proj_of_isProperMap
    (orbitMoments C.ρ) (isProperMap_orbitMoments C.ρ) (orbitMoments_eq_iff C.ρ)
  refine ⟨P, hP, he, ?_⟩
  exact (contDiff_orbitMoments C.ρ).contDiffOn.congr hP

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
