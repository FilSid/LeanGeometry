module

public import LeanGeometry.Bridges.Kahler.ConeIntegration
import LeanGeometry.Geometry.Kahler.ConeTransition
import LeanGeometry.Geometry.Kahler.ConeSupport
import LeanGeometry.Geometry.Kahler.ConeCutoffBounds
import LeanGeometry.Geometry.Kahler.DriftContinuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Energy decay from a logarithmic exhaustion at the singular set

Test against the gradient of ℓ using both the outer transition in f
and the inner logarithmic transition. The mixed term is bounded by
the derivative of ℓ along the soliton field. The drift lower bound
controls the remaining term by the same finite mass.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Geometric cutoff construction for the two tests of the cone argument.
No bound on the norm of ∇ℓ near the singular set enters this estimate. -/
theorem hasSublevelCutoffs_of_log (hw : IsPositiveForm w) (f ℓ : FunR)
    (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    (hk : ∀ b a : ℝ, IsCompact {x | f x ≤ b ∧ a ≤ ℓ x})
    {C : ℝ} (hC : 0 ≤ C) (hdr : ∀ x, -C ≤ hw.driftLaplacian f ℓ x)
    (hp : ∀ x, |hw.gradientPair f ℓ x| ≤ C) :
    hw.HasSublevelCutoffs f := by
  intro b
  let μ := hw.weightedVolume f
  let : IsFiniteMeasure μ := hm
  let χ := sublevelCutoff f ℓ b
  let H (j : ℕ) (x : X) :=
    χ j x * hw.driftLaplacian f ℓ x + hw.gradientPair (χ j) ℓ x
  obtain ⟨hc,hχ,hs,hl⟩ := sublevelCutoff_properties f ℓ hk b
  obtain ⟨M,D,hM,he⟩ := hw.sublevelCutoff_bounds f ℓ b hC hdr hp
  have hi (j : ℕ) : Integrable (H j) μ := hw.integrable_drift_test f ℓ (χ j) (hc j)
  have hz (j : ℕ) : (∫ x, H j x ∂μ) = 0 := hw.integral_driftLaplacian f ℓ (χ j) (hc j)
  have hw' (j : ℕ) : Integrable (hw.gradientSq (χ j)) μ :=
    (hw.gradientSq_continuous (χ j)).integrable_of_hasCompactSupport
      (hw.gradientSq_hasCompactSupport (χ j) (hc j))
  have hK : MeasurableSet {x | f x ≤ b} :=
    measurableSet_le f.contMDiff.continuous.measurable measurable_const
  obtain ⟨E,hE,hlim⟩ := cutoff_energy_bounds (W := fun j ↦ hw.gradientSq (χ j)) (C := D)
    hK hM hG hi hz (fun j x ↦ (he j x).1) hw' (fun j ↦ hw.gradientSq_nonneg (χ j))
    (fun j x ↦ (he j x).2.1) (fun j x hx ↦ (he j x).2.2 hx)
  exact ⟨b + 2,E,χ,hc,hχ,hs,hl,hE,hlim⟩

end LeanGeometry.Kahler.IsPositiveForm
