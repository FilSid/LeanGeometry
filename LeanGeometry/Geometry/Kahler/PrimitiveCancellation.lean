module

public import LeanGeometry.Geometry.Kahler.PrimitiveVolumeError
public import LeanGeometry.Geometry.Kahler.FiberDensity

/-! # Cancellation of two projected measures

A vertical weight pushes forward to a constant multiple of the base
measure. If the projected volume has density given by the same constant
times a base determinant, the pointwise determinant bound is saturated
almost everywhere. No choice of measurable frames is needed.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set Filter
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {π : X → E} {ν : Measure X} {μ : Measure E} [SigmaFinite μ]

/-- Cancel a common base measure against an almost everywhere bounded
product of a vertical weight and a base multiplier. -/
theorem ae_mul_eq_one_of_map_density (hπ : Measurable π) {v : X → ℝ}
    (hv : Measurable v) (hn : ∀ x, 0 ≤ v x)
    {c : ℝ} (hc : 0 ≤ c)
    (hV : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π = ENNReal.ofReal c • μ)
    {g : E → ℝ} (hg : AEMeasurable g μ)
    (h₀ : ν.map π = μ.withDensity (fun y ↦ ENNReal.ofReal (c * g y)))
    (hb : ∀ᵐ x ∂ν, v x * g (π x) ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂ν, v x * g (π x) = 1 := by
  have : SigmaFinite (ν.map π) := by
    rw [h₀]
    exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  let a := hg.mk g
  have ha : Measurable a := hg.measurable_mk
  have hac : ν.map π ≪ μ := h₀.symm ▸ withDensity_absolutelyContinuous _ _
  have he : ∀ᵐ x ∂ν, g (π x) = a (π x) := ae_of_ae_map hπ.aemeasurable (hac.ae_eq hg.ae_eq_mk)
  have h := ae_eq_one_of_map_withDensity_prod_eq (ν := ν) (a := fun x (_ : Unit) ↦ v x * a (π x))
    hπ (by simp only [Fintype.prod_unique]; exact hv.mul (ha.comp hπ)) (by
      filter_upwards [he,hb] with x hx hx' _
      rwa [← hx]) (by
      simp only [Fintype.prod_unique]
      rw [map_density_mul_base hπ hv hn hc hV ha,h₀]
      apply withDensity_congr_ae
      filter_upwards [hg.ae_eq_mk] with y hy
      rw [show a y = g y from hy.symm])
  filter_upwards [he,h] with x hx h'
  exact hx.symm ▸ h' ()

end LeanGeometry.Kahler
