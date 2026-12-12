module

public import LeanGeometry.GMT.QValued.DLSComplexSlices
import LeanGeometry.GMT.QValued.DLSEmbedExtension
import LeanGeometry.GMT.QValued.DLSTraceBall
import TauCeti.Analysis.Sobolev.W1p.Density
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Approximation on almost every concentric circle

Smooth approximants converge pointwise almost everywhere. By the polar
formula, a subsequence of the gradients converges in L¹ along almost every
circle. These two statements suffice to pass the fundamental theorem on arcs
to the weak limit.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace TauCeti
open scoped Topology ENNReal Distributions Gradient

local notation "X" => (Source 2)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝓓₀" => (𝓓((⊤ : Opens X), ℝ))

variable {c : X} {R : ℝ}

private theorem angles_subseq {u : ℕ → X → X}
    (hu : ∀ k, IntegrableOn (u k) (ball c R))
    (ht : Tendsto (fun k => eLpNorm (u k) 1 (volume.restrict (ball c R))) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      Tendsto (fun k => ∫ t in 𝓘, ‖u (σ k) (dlsCirclePoint c r t)‖) atTop (𝓝 0) := by
  let S (k : ℕ) (r : ℝ) := dlsSurfaceIntegral c r (fun y => ‖u k y‖)
  have hS (k : ℕ) : IntegrableOn (S k) (Ioo 0 R) := (dls_integrable_spheres (hu k).norm).2
  have he (k : ℕ) : eLpNorm (S k) 1 (volume.restrict (Ioo 0 R)) =
      eLpNorm (u k) 1 (volume.restrict (ball c R)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hS k).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm (hu k).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hS k),← ofReal_integral_norm_eq_lintegral_eNorm (hu k),
      dls_integral_ball_spheres (hu k).norm]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (integral_nonneg fun _ => norm_nonneg _))
  have hm : TendstoInMeasure (volume.restrict (Ioo 0 R)) S atTop (0 : ℝ → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    simpa only [sub_zero,he] using (show Tendsto (fun k => eLpNorm (S k) 1
      (volume.restrict (Ioo 0 R))) atTop (𝓝 0) from ht.congr' (.of_forall fun k => (he k).symm))
  obtain ⟨σ,hσ,h⟩ := hm.exists_seq_tendsto_ae
  refine ⟨σ,hσ,?_⟩
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo,ae_all_iff.mpr fun k =>
    dls_integrable_angles (hu k).norm] with r hr hp hs
  have ht' := hr.const_mul r⁻¹
  simp only [Pi.zero_apply,mul_zero] at ht'
  exact ht'.congr' (.of_forall fun k => by
    change r⁻¹ * dlsSurfaceIntegral c r _ = _
    rw [(hs (σ k)).2,inv_mul_cancel_left₀ hp.1.ne'])

private theorem gradient_convergence {U : Set X} (hb : Bornology.IsBounded U)
    {g : ℕ → X → X} (hg : ∀ k, MemLp (g k) 2 (volume.restrict U))
    (ht : Tendsto (fun k => eLpNorm (g k) 2 (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (g k) 1 (volume.restrict U)) atTop (𝓝 0) := by
  let μ := volume.restrict U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let a := 1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal
  have ha : 0 ≤ a := by norm_num [a]
  have ht' := ENNReal.Tendsto.mul_const ht (b := (μ univ)^a)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg ha (measure_ne_top _ _)))
  rw [zero_mul] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => bot_le) (fun k => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      (hg k).aestronglyMeasurable)

theorem dls_planar_approximation (w : W1p volume ⟨ball c R,isOpen_ball⟩ 2) :
    ∃ φ : ℕ → 𝓓₀, ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      (∀ᵐ t ∂volume.restrict 𝓘, Tendsto (fun k => φ k (dlsCirclePoint c r t))
        atTop (𝓝 (W1p.value w (dlsCirclePoint c r t)))) ∧
      Tendsto (fun k => ∫ t in 𝓘, ‖∇ (φ k : X → ℝ) (dlsCirclePoint c r t) -
        W1p.gradient w (dlsCirclePoint c r t)‖) atTop (𝓝 0) := by
  let U : Opens X := ⟨ball c R,isOpen_ball⟩
  let μ := volume.restrict (ball c R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨v,hv⟩ := dls_w1p_extension_all (p := 2) isBounded_ball
    (IsDLSLipschitzDomain.ball (n:=1) c R).charts w
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (by norm_num) v)
  choose ψ hψ using hu
  let z (k : ℕ) := W1p.restrictL (le_top : U ≤ ⊤) (u k)
  have hz : Tendsto z atTop (𝓝 w) := hv ▸
    ((W1p.restrictL (le_top : U ≤ ⊤)).continuous.tendsto v).comp ht
  have h₁ := (W1p.valueL.continuous.tendsto w).comp hz
  have h₂ := (W1p.gradientL.continuous.tendsto w).comp hz
  simp only [Function.comp_def,W1p.valueL_apply,W1p.gradientL_apply] at h₁ h₂
  have hval (k : ℕ) : (W1p.value (z k) : X → ℝ) =ᵐ[μ] ψ k := by
    refine (W1p.value_restrictL_ae (le_top : U ≤ ⊤) _).trans ?_
    rw [← hψ k,W1p.value_ofTestFunctionₗ]
    have h := testFunctionLp_apply_ae (mu := volume) (2:ℝ≥0∞) (ψ k)
    simp only [Opens.coe_top,Measure.restrict_univ] at h
    exact ae_restrict_of_ae h
  have hg (k : ℕ) : (W1p.gradient (z k) : X → X) =ᵐ[μ] ∇ (ψ k : X → ℝ) := by
    refine (W1p.gradient_restrictL_ae (le_top : U ≤ ⊤) _).trans ?_
    rw [← hψ k,W1p.gradient_ofTestFunctionₗ]
    have h := gradientTestFunctionLp_apply_ae (mu := volume) (2:ℝ≥0∞) (ψ k)
    simp only [Opens.coe_top,Measure.restrict_univ] at h
    exact ae_restrict_of_ae h
  let G (k : ℕ) := ∇ (ψ k : X → ℝ) - (W1p.gradient w : X → X)
  have hi (k : ℕ) : MemLp (G k) 2 μ :=
    ((Lp.memLp (W1p.gradient (z k))).ae_eq (hg k)).sub (Lp.memLp _)
  have hlim : Tendsto (fun k => eLpNorm (G k) 2 μ) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp h₂).congr'
      (.of_forall fun k => eLpNorm_congr_ae ((hg k).sub EventuallyEq.rfl))
  obtain ⟨σ,hσ,hgrad⟩ := angles_subseq (fun k => (hi k).integrable (by norm_num))
    (gradient_convergence isBounded_ball hi hlim)
  obtain ⟨τ,hτ,hpt⟩ := (tendstoInMeasure_of_tendsto_Lp (h₁.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun k => ψ (σ (τ k)),?_⟩
  have hp : ∀ᵐ x ∂μ, Tendsto (fun k => ψ (σ (τ k)) x) atTop (𝓝 (W1p.value w x)) := by
    filter_upwards [hpt,ae_all_iff.mpr hval] with x hx he
    exact hx.congr' (.of_forall fun k => he (σ (τ k)))
  filter_upwards [dls_ae_angles hp,hgrad] with r hr hgr
  exact ⟨hr,hgr.comp hτ.tendsto_atTop⟩

end LeanGeometry.QValued
