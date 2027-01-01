module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitImage
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Set Topology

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

example :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ P : Q → Y, IsEmbedding (fun q : C.V ↦ P q.val) ∧
      (∀ z ∈ C.U, P (C.proj z) = orbitMoments C.ρ z) ∧ IsLocallyClosed (P '' C.V) := by
  let := C.finite
  let := Fintype.ofFinite H
  obtain ⟨P, hP, he, -⟩ := C.exists_orbitMoments_comp_proj
  obtain ⟨W, hW, hw⟩ := C.exists_isOpen_image_eq_inter_range_orbitMoments P hP
  refine ⟨P, he, hP, W, range (orbitMoments C.ρ), hW, ?_, hw⟩
  simpa only [image_univ] using (isProperMap_orbitMoments C.ρ).isClosedMap _ isClosed_univ

assert_no_sorry exists_isOpen_image_eq_inter_range_orbitMoments

end Kahler.IsPositiveForm.CircleQuotientChart
end LeanGeometry
