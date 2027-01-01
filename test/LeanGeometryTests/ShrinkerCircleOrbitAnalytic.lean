module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitAnalytic
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology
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

local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

example :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ P : Q → Y, IsEmbedding (fun q : C.V ↦ P q.val) ∧
      ∀ O : Set Q, IsOpen O → O ⊆ C.V → ∀ f : Q → ℂ,
        AnalyticOnNhd ℂ (f ∘ C.proj) ((C.U : Set (Fin (n + 1 - 1) → ℂ)) ∩ C.proj ⁻¹' O) ↔
          ∀ q ∈ O, ∃ F : Y → ℂ, AnalyticAt ℂ F (P q) ∧
            ∀ᶠ r in 𝓝[O] q, F (P r) = f r := by
  let := C.finite
  let := Fintype.ofFinite H
  obtain ⟨P, -, -, he, -, -, -, -, h⟩ := C.exists_orbitMoments_analyticAt_iff
  refine ⟨P, he, fun O ho hv f ↦ ?_⟩
  constructor
  · intro hf q hq
    have hm := hv hq
    rw [← C.image_proj] at hm
    obtain ⟨z, hz, rfl⟩ := hm
    rw [ho.nhdsWithin_eq hq]
    exact (h z hz f).mp (hf z ⟨hz, hq⟩)
  · rintro hf z ⟨hz, hq⟩
    have hh := hf (C.proj z) hq
    rw [ho.nhdsWithin_eq hq] at hh
    exact (h z hz f).mpr hh

assert_no_sorry exists_orbitMoments_analyticAt_iff

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
