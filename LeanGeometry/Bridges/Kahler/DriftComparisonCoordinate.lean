module

public import LeanGeometry.Bridges.Kahler.DriftComparisonCoordinateNorm
public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.Geometry.Kahler.ProductScalar
import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierGrowth
import LeanGeometry.Bridges.Kahler.DriftBochnerBarrier
import LeanGeometry.Bridges.Kahler.DriftCoordinate
import LeanGeometry.Bridges.Kahler.DriftEigenfunction
import LeanGeometry.Geometry.Kahler.GradientComposition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! # Differential bounds for homogeneous holomorphic coordinates -/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix
open scoped Manifold ContDiff ComplexOrder Topology

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [SigmaCompactSpace X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Homogeneous holomorphic coordinates have polynomial differential growth
in the original metric. A common shifted potential works for all rates, and
each coordinate of subcritical rate has zero differential. -/
theorem IsKahlerRicciShrinker.exists_homogeneous_coordinate_differential_bounds
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (h : X → Fin m → ℂ)
    (hF : ∀ t, IsCompact {x | f x ≤ t}) (hR : ∀ x, 0 ≤ hs.positive.scalar x)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (fun y ↦ h (e.val.symm y) i) z (hs.positive.chartGradient f e z) =
        (rate i : ℂ) * h (e.val.symm z) i) :
    ∃ (F : FunR) (b : ℝ), (∀ x, F x = f x + b) ∧ (∀ x, 1 ≤ F x) ∧
      (∀ x, hs.positive.gradientSq f x ≤ 2 * a * F x) ∧
      (∀ i, rate i < a → ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
        fderiv ℂ (fun y ↦ h (e.val.symm y) i) z v = 0) ∧
      ∀ i, a ≤ rate i → ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
        ‖fderiv ℂ (fun y ↦ h (e.val.symm y) i) z v‖ ^ 2 ≤
          C * (F (e.val.symm z)) ^ (rate i / a - 1) *
            (star v ⬝ᵥ (metricMatrix w e z *ᵥ v)).re := by
  let hw := hs.positive
  obtain ⟨F, b, κ, hFb, hF₁, hFG, hLF⟩ := hs.exists_drift_potential hR
  have hFc (t : ℝ) : IsCompact {x | F x ≤ t} := by
    convert hF (t - b) using 1
    ext x
    change F x ≤ t ↔ f x ≤ t - b
    rw [hFb, le_sub_iff_add_le]
  have hshift (u : FunR) (x : X) : hw.gradientPair F u x = hw.gradientPair f u x := by
    have he : ⇑F = (fun s : ℝ ↦ s + b) ∘ f := funext hFb
    rw [hw.gradientPair_comp_left f u F he.eventuallyEq ((hasDerivAt_id' _).add_const b), one_mul]
  have hfG (x : X) : hw.gradientSq f x ≤ 2 * a * F x := by
    rw [← hw.gradientPair_self, ← hshift f, hw.gradientPair_comm F f, ← hshift F,
      hw.gradientPair_self]
    exact hFG x
  have hhol (i : Fin m) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
      ContDiffAt ℂ ω (fun y ↦ h (e.val.symm y) i) z :=
    (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).contDiff.contDiffAt.comp z (hh e z hz)
  have hUV (i : Fin m) :
      ∃ u v : FunR, (∀ x, u x = (h x i).re) ∧ (∀ x, v x = (h x i).im) ∧
        ((∀ x, hw.gradientPair F u x = rate i * u x) ∧
          (∀ x, hw.driftLaplacian f u x = -(rate i) * u x)) ∧
        ((∀ x, hw.gradientPair F v x = rate i * v x) ∧
          (∀ x, hw.driftLaplacian f v x = -(rate i) * v x)) := by
    obtain ⟨u, v, hu, hv, ⟨huG, huL⟩, ⟨hvG, hvL⟩⟩ :=
      hw.exists_holomorphic_drift_eigenfunction_components f (fun x ↦ h x i)
        (fun e _ hz ↦ hhol i e hz) (fun e z hz ↦ hRate e z hz i)
    exact ⟨u, v, hu, hv, ⟨fun x ↦ (hshift u x).trans (huG x), huL⟩,
      ⟨fun x ↦ (hshift v x).trans (hvG x), hvL⟩⟩
  refine ⟨F, b, hFb, hF₁, hfG, ?_, ?_⟩
  · intro i hi
    obtain ⟨u, v, hu, hv, ⟨huG, huL⟩, ⟨hvG, hvL⟩⟩ := hUV i
    have ha := mul_pos zero_lt_two hs.scale_pos
    have hFG' (x : X) : hw.gradientSq F x ≤ (2 * a) * (1 + F x) :=
      (hFG x).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha.le)
    obtain ⟨_, _, _, huE, _⟩ :=
      hw.integrable_sq_and_gradientSq_of_drift_eigenfunction f F u hFc ha hLF huG huL
    obtain ⟨_, _, _, hvE, _⟩ :=
      hw.integrable_sq_and_gradientSq_of_drift_eigenfunction f F v hFc ha hLF hvG hvL
    intro e z hz r
    have hb := hw.norm_sq_fderiv_le_of_components (fun x ↦ h x i) u v hu hv e hz
      ((hhol i e hz).differentiableAt (by simp)) r
    rw [hs.gradientSq_eq_zero_of_drift_eigenfunction_rate_lt F u ha.le hi hFc hFG' huL huE,
      hs.gradientSq_eq_zero_of_drift_eigenfunction_rate_lt F v ha.le hi hFc hFG' hvL hvE,
      add_zero, mul_zero, zero_mul] at hb
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _)))
  · intro i _
    obtain ⟨u, v, hu, hv, ⟨huG, huL⟩, ⟨hvG, hvL⟩⟩ := hUV i
    obtain ⟨Cu, hCu, hboundU⟩ :=
      hs.exists_gradientSq_le_rpow_of_eigenfunction F u hFc hF₁ hFG hLF huG huL
    obtain ⟨Cv, hCv, hboundV⟩ :=
      hs.exists_gradientSq_le_rpow_of_eigenfunction F v hFc hF₁ hFG hLF hvG hvL
    refine ⟨2 * (Cu + Cv), mul_nonneg zero_le_two (add_nonneg hCu hCv), fun e z hz r ↦ ?_⟩
    have hnonneg : 0 ≤ (star r ⬝ᵥ (metricMatrix w e z *ᵥ r)).re :=
      (Complex.nonneg_iff.mp ((hw.posDef e hz).posSemidef.dotProduct_mulVec_nonneg r)).1
    have hsum := add_le_add (hboundU (e.val.symm z)) (hboundV (e.val.symm z))
    rw [← add_mul] at hsum
    calc
      _ ≤ 2 * (hw.gradientSq u (e.val.symm z) + hw.gradientSq v (e.val.symm z)) *
          (star r ⬝ᵥ (metricMatrix w e z *ᵥ r)).re :=
        hw.norm_sq_fderiv_le_of_components (fun x ↦ h x i) u v hu hv e hz
          ((hhol i e hz).differentiableAt (by simp)) r
      _ ≤ _ := by
        rw [mul_assoc 2 (Cu + Cv)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum zero_le_two) hnonneg

end LeanGeometry.Kahler
