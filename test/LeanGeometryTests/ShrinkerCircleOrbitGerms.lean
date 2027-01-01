module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitGerms
import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitDifferential
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology KAWA MulAction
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

-- At free points the extension theorem gives the converse on the quotient
-- for the same embedding throughout the chart.
example :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ P : Q → Y, IsEmbedding (fun q : C.V ↦ P q.val) ∧
      ∀ z ∈ C.U, orbitStabilizer (C.proj z) = ⊥ → ∀ f : Q → ℂ,
        AnalyticAt ℂ (f ∘ C.proj) z ↔
          ∃ F : Y → ℂ, AnalyticAt ℂ F (P (C.proj z)) ∧
            ∀ᶠ q in 𝓝 (C.proj z), F (P q) = f q := by
  let := C.finite
  let := Fintype.ofFinite H
  obtain ⟨P, hi, hP, h⟩ := C.exists_orbitMoments_extend_of_free
  refine ⟨P, hi, fun z hz hs f ↦ ?_⟩
  constructor
  · intro hf
    obtain ⟨F, hF, he⟩ := h z hz hs (f ∘ C.proj) hf.contDiffAt
    refine ⟨F, hF.analyticAt, (C.eventually_orbitMoments_eq_iff f hz P hP F).mp ?_⟩
    filter_upwards [C.isOpen_U.eventually_mem hz, he] with y hy hey
    rw [← hP y hy]
    exact hey
  · rintro ⟨F, hF, he⟩
    exact C.analyticAt_comp_proj_of_orbitMoments f hz P hP F hF he

assert_no_sorry eventually_comp_proj_eq_of_fix
assert_no_sorry map_nhds_proj
assert_no_sorry eventually_orbitMoments_eq_iff
assert_no_sorry analyticAt_comp_proj_of_orbitMoments

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
