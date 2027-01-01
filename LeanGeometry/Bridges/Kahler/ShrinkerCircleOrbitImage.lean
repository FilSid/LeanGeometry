module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitMoments

/-! # The image of a quotient chart in orbit moment coordinates -/

public section
namespace LeanGeometry

open Set Topology

private theorem exists_isOpen_image_eq_inter_range_of_saturated
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {F : A → B} (hF : IsClosedMap F) {U : Set A} (hU : IsOpen U)
    (hs : ∀ x ∈ U, ∀ z, F x = F z → z ∈ U) :
    ∃ W : Set B, IsOpen W ∧ F '' U = W ∩ range F := by
  refine ⟨kernImage F U, isClosedMap_iff_kernImage.mp hF hU, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun z hz ↦ hs x hx z hz.symm, x, rfl⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, hy (x := x) rfl, rfl⟩

namespace Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

/-- The image of the quotient chart is relatively open in the full image
of the orbit moment map. Only the values of the coordinates on the chart matter. -/
theorem exists_isOpen_image_eq_inter_range_orbitMoments (P : Q → Y) :
    letI := C.finite
    letI := Fintype.ofFinite H
    (∀ z ∈ C.U, P (C.proj z) = orbitMoments C.ρ z) →
    ∃ W : Set Y, IsOpen W ∧ P '' C.V = W ∩ range (orbitMoments C.ρ) := by
  let := C.finite
  let := Fintype.ofFinite H
  intro hP
  have he : P '' C.V = orbitMoments C.ρ '' (C.U : Set (Fin (n + 1 - 1) → ℂ)) := by
    rw [← C.image_proj, image_image]
    exact image_congr hP
  rw [he]
  refine exists_isOpen_image_eq_inter_range_of_saturated
    (isProperMap_orbitMoments C.ρ).isClosedMap C.isOpen_U ?_
  intro z hz v hv
  obtain ⟨g, rfl⟩ := (orbitMoments_eq_iff C.ρ z v).mp hv
  let : SMul H (Fin (n + 1 - 1) → ℂ) := (linearSliceAction C.ρ).toSMul
  exact C.U.smul_mem' g hz

end Kahler.IsPositiveForm.CircleQuotientChart
end LeanGeometry
