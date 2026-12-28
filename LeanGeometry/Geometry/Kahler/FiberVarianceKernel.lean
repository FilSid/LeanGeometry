module

public import LeanGeometry.Geometry.Kahler.FiberVariance
public import LeanGeometry.Geometry.Kahler.FiberVarianceEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The annihilator of a complex fiber Laplacian

Smooth representatives of weak solutions can be tested against
themselves. The positive integration by parts identity kills their
antiholomorphic derivative, so compactness and connectedness force them
to be constant. This removes the density hypothesis from the variance
estimate.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set
open scoped Manifold ContDiff ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

/-- Complex scalar multiplication on the real-smooth complex test functions. -/
noncomputable scoped instance complexSmoothModule : Module ℂ FunC := by
  letI : SMul ℂ FunC := ⟨fun c u ↦
    let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
    ⟨c • (u : X → ℂ), (contMDiff_iff_contDiff.mpr L.contDiff).comp u.contMDiff⟩⟩
  exact Function.Injective.module ℂ
    (ContMDiffMap.coeFnAddMonoidHom : FunC →+ X → ℂ)
    ContMDiffMap.coe_injective (fun _ _ ↦ rfl)

theorem complexSmoothModule_apply (c : ℂ) (u : FunC) (x : X) : (c • u) x = c * u x := rfl

namespace IsPositiveForm

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [PreconnectedSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {w : ↥(closedForms n X)}

/-- A smooth representative of an annihilator of the test image is
constant when testing that representative gives its own energy. -/
theorem ae_eq_const_of_barEnergy_identity (hw : IsPositiveForm w)
    (F : FunC → X → ℂ)
    (hibp : ∀ u : FunC, (∫ x, conj (u x) * F u x ∂μ).re = ∫ x, hw.barEnergy u x ∂μ)
    {g : X → ℂ} (hg : ∀ u, (∫ x, conj (g x) * F u x ∂μ) = 0)
    (u : FunC) (hu : g =ᵐ[μ] (u : X → ℂ)) :
    ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c := by
  have hz : (∫ x, conj (u x) * F u x ∂μ) = 0 :=
    (integral_congr_ae (hu.mono fun x hx ↦ by rw [hx])).trans (hg u)
  have hzero : (∫ x, hw.barEnergy u x ∂μ) = 0 := by rw [← hibp, hz, Complex.zero_re]
  have hc := hw.barEnergy_continuous u
  have hi : Integrable (hw.barEnergy u) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : X) : hw.barEnergy u x = 0 := by
    by_contra hn
    exact hzero.not_gt (integral_pos_of_integrable_nonneg_ne_zero (x := x)
      hc hi (hw.barEnergy_nonneg u) hn)
  obtain ⟨c, h⟩ := hw.exists_eq_const_of_barEnergy_eq_zero u he
  exact ⟨c, hu.mono fun x hx ↦ hx.trans (h x)⟩

/-- The unnormalized variance inequality on a compact connected fiber
from regularity of the weak adjoint equation and two smooth-test estimates. -/
theorem complex_fiber_variance_le_of_regular_kernel (hw : IsPositiveForm w)
    {S : X → ℂ} (hS : MemLp S 2 μ) (F : FunC →ₗ[ℂ] (X → ℂ))
    (hF : ∀ u, MemLp (F u) 2 μ)
    (hreg : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ u, (∫ x, conj (g x) * F u x ∂μ) = 0) → ∃ u : FunC, g =ᵐ[μ] (u : X → ℂ))
    (hibp : ∀ u : FunC, (∫ x, conj (u x) * F u x ∂μ).re = ∫ x, hw.barEnergy u x ∂μ)
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ u, ‖∫ x, conj (S x) * F u x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F u x‖ ^ 2 ∂μ) :
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ cost := by
  refine complex_fiber_variance_le_of_annihilator hS F hF ?_ hcost hbound
  intro g hg hg0
  obtain ⟨u, hu⟩ := hreg g hg hg0
  exact hw.ae_eq_const_of_barEnergy_identity F hibp hg0 u hu

/-- Real-observable version of the weak kernel criterion. -/
theorem fiber_variance_le_of_regular_kernel (hw : IsPositiveForm w)
    {S : X → ℝ} (hS : MemLp S 2 μ) (F : FunC →ₗ[ℂ] (X → ℂ))
    (hF : ∀ u, MemLp (F u) 2 μ)
    (hreg : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ u, (∫ x, conj (g x) * F u x ∂μ) = 0) → ∃ u : FunC, g =ᵐ[μ] (u : X → ℂ))
    (hibp : ∀ u : FunC, (∫ x, conj (u x) * F u x ∂μ).re = ∫ x, hw.barEnergy u x ∂μ)
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ u, ‖∫ x, (S x : ℂ) * F u x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F u x‖ ^ 2 ∂μ) :
    (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ cost := by
  refine fiber_variance_le_of_annihilator hS F hF ?_ hcost hbound
  intro g hg hg0
  obtain ⟨u, hu⟩ := hreg g hg hg0
  exact hw.ae_eq_const_of_barEnergy_identity F hibp hg0 u hu

end IsPositiveForm
end LeanGeometry.Kahler
