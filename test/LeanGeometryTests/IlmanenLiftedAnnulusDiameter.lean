module

import LeanGeometry.Ilmanen1995.LiftedAnnulusDiameter
import LeanGeometry.Ilmanen1995.NormalLiftVelocity
import LeanGeometry.Ilmanen1995.ThinDiskCollar
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Control a prescribed annulus by the velocity of a normal lift -/

namespace LeanGeometryTests.IlmanenLiftedAnnulusDiameter

open Function Metric Set TopologicalSpace Topology LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r R C : ℝ} {c : E2}

example (F : E2 → E) (hr : 0 < r) (hC : 0 ≤ C)
    (hv : ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, dist (γ t) c ∈ Ioo r R →
      DifferentiableAt ℝ (F ∘ γ) t ∧ ‖deriv (F ∘ γ) t‖ ≤ C * ‖deriv γ t‖)
    {z w : E2} (hz : dist z c ∈ Ioo r R) (hw : dist w c ∈ Ioo r R) :
    dist (F z) (F w) ≤ 10 * C * R :=
  dist_le_of_annulus_velocity F hr hC hv hz hw

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace Plane N]

-- Even when the chart enlargement is arbitrarily thin, the speed estimate on
-- the original annulus controls the entire prescribed collar about every center.
example (X : ProperImmersedSurfaceSlice M E) (hX : ContMDiff IP 𝓘(ℝ, E) ∞ X.position)
    (Φ : N → M) (f : N → E) (O : OpenPartialHomeomorph N E2)
    (hO : ContMDiffOn IP I2 ∞ O O.source) (hO' : ContMDiffOn I2 IP ∞ O.symm O.target)
    (hr : 0 < r) (hrR : r < R) (hR : closedBall c R ⊆ O.target)
    (hC : 0 ≤ C) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) (1 / 2))
    (hret : ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, dist (γ t) c ∈ Ioo r R →
      let α := Φ ∘ O.symm ∘ γ
      let β := f ∘ O.symm ∘ γ
      ContMDiffAt IR IP ∞ α t ∧ ‖deriv β t‖ ≤ C * ‖deriv γ t‖ ∧
      ∃ A : E → E, DifferentiableAt ℝ A (X.position (α t)) ∧
        A ∘ X.position ∘ α =ᶠ[𝓝 t] β ∧
        ‖fderiv ℝ A (X.position (α t)) - (X.tangentPlane (α t)).val‖ ≤ ρ) :
    ∃ (T : Opens N) (k : Diffeomorph IP IP T CollaredRegion.modelDisk ∞)
      (e : OpenPartialHomeomorph N ℂ),
      (T : Set N) = O.symm '' ball c R ∧ e.source = T ∧ e.target = ball 0 (9 / 4) ∧
      (∀ y : T, e y.val = Complex.equivRealProdCLM.symm (k y).val) ∧
      IsLocalDiffeomorphOn IC IP ∞ e.symm collarAnnulus ∧ InjOn e.symm collarAnnulus ∧
      ∀ z ∈ collarAnnulus, ∀ a > 10 * (2 * C) * R,
        MapsTo (Φ ∘ e.symm) collarAnnulus (X.position ⁻¹' ball (X.position (Φ (e.symm z))) a) := by
  obtain ⟨T, k, e, hT, hs, ht, he, _, _, hd, hi, hm⟩ :=
    CollaredRegion.exists_thinDiskCollar_of_chart O hO hO' c hr hrR hR
  rw [hT] at hm
  have hv (γ : ℝ → E2) (hγ : ContDiff ℝ ∞ γ) (t : ℝ) (h : dist (γ t) c ∈ Ioo r R) :
      let α := Φ ∘ O.symm ∘ γ
      DifferentiableAt ℝ (X.position ∘ α) t ∧ ‖deriv (X.position ∘ α) t‖ ≤ 2 * C * ‖deriv γ t‖ := by
    intro α
    let β := f ∘ O.symm ∘ γ
    obtain ⟨hα, hβ, A, hA, heq, hclose⟩ := hret γ hγ t h
    obtain ⟨hg, hvel⟩ := velocity_error_of_retraction X hX hα hA heq hclose hρ.1 hρ.2
    refine ⟨hg, ?_⟩
    linarith only [norm_sub_norm_le (deriv (X.position ∘ α) t) (deriv β t), hvel, hβ,
      mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg (deriv β t))]
  refine ⟨T, k, e, hT, hs, ht, he, hd, hi, fun z hz a ha w hw ↦ ?_⟩
  exact (dist_le_of_annulus_velocity_image (X.position ∘ Φ) O.symm hr
    (mul_nonneg zero_le_two hC) hv (hm hw) (hm hz)).trans_lt ha

assert_no_sorry dist_le_of_annulus_velocity
assert_no_sorry dist_le_of_annulus_velocity_image

end LeanGeometryTests.IlmanenLiftedAnnulusDiameter
