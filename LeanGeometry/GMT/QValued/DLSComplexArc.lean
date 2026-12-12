module

public import LeanGeometry.GMT.QValued.DLSComplexApproximation
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # The fundamental theorem on almost every arc

After restricting a scalar weak gradient to a circle, its tangential
component gives the derivative of a closed absolutely continuous
representative. The equality holds for almost every concentric circle.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace TauCeti
open scoped Topology ENNReal Distributions Gradient RealInnerProductSpace

local notation "X" => (Source 2)
local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "μ" => (volume.restrict 𝓘)
local notation "𝓓₀" => (𝓓((⊤ : Opens X), ℝ))

variable {c : X} {R r : ℝ} {n : ℕ}

private theorem period_nonneg : 0 ≤ 𝓛 := by positivity

private theorem scalar_memLp_angles {f : X → ℝ} (hf : MemLp f 2 (volume.restrict (ball c R))) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), MemLp (f ∘ dlsCirclePoint c r) 2 μ := by
  let : IsFiniteMeasure (volume.restrict (ball c R)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  filter_upwards [dls_integrable_angles (hf.integrable (by norm_num)),
    dls_integrable_angles hf.integrable_sq] with r hr hsq
  exact (memLp_two_iff_integrable_sq hr.1.aestronglyMeasurable).mpr hsq.1

theorem dls_memLp_angles {f : X → Source n} (hf : MemLp f 2 (volume.restrict (ball c R))) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), MemLp (f ∘ dlsCirclePoint c r) 2 μ := by
  filter_upwards [ae_all_iff.mpr (fun i => scalar_memLp_angles (hf.eval_piLp i))] with r hr
  exact MemLp.of_eval_piLp hr

/-- Unit tangent in the real Euclidean plane. -/
@[expose] def dlsUnitTangent (t : ℝ) := dlsPlane (dlsTangent t)

theorem dlsUnitTangent_norm (t : ℝ) : ‖dlsUnitTangent t‖ = 1 :=
  (dlsPlane.norm_map _).trans (dlsTangent_norm t)

theorem dlsUnitTangent_continuous : Continuous dlsUnitTangent :=
  dlsPlane.continuous.comp (continuous_const.mul dlsPhase_smooth.continuous)

theorem dlsCirclePoint_deriv (c : X) (r t : ℝ) :
    HasDerivAt (dlsCirclePoint c r) (r • dlsUnitTangent t) t := by
  have h := dlsPlane.hasFDerivAt.comp_hasDerivAt t (dlsPhase_deriv t)
  exact (h.const_smul r).const_add c

private theorem angle_deriv_memLp {G : ℝ → X} (hG : MemLp G 2 μ) (hr : 0 < r) :
    MemLp (fun t => ⟪G t,r • dlsUnitTangent t⟫) 2 μ := by
  refine (hG.norm.const_mul r).mono'
    (hG.aestronglyMeasurable.inner
      (dlsUnitTangent_continuous.const_smul r).aestronglyMeasurable) ?_
  filter_upwards with t
  exact (norm_inner_le_norm _ _).trans_eq (by
    rw [norm_smul,dlsUnitTangent_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr,mul_comm])

private theorem smooth_arc_deriv (φ : 𝓓₀) (c : X) (r t : ℝ) :
    HasDerivAt (fun s => φ (dlsCirclePoint c r s))
      ⟪∇ (φ : X → ℝ) (dlsCirclePoint c r t),r • dlsUnitTangent t⟫ t := by
  rw [inner_gradient_left]
  exact ((φ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
    (dlsCirclePoint_deriv c r t)

private theorem smooth_arc_integrable (φ : 𝓓₀) (c : X) (r x y : ℝ) :
    IntervalIntegrable (fun t => ⟪∇ (φ : X → ℝ) (dlsCirclePoint c r t),r • dlsUnitTangent t⟫)
      volume x y := by
  simp only [inner_gradient_left]
  have hF := φ.contDiff.continuous_fderiv (by simp)
  have hc : Continuous (dlsCirclePoint c r) :=
    continuous_iff_continuousAt.mpr fun t => (dlsCirclePoint_deriv _ _ t).continuousAt
  exact ((hF.comp hc).clm_apply (dlsUnitTangent_continuous.const_smul r)).intervalIntegrable _ _

private theorem arc_limit (hr : 0 < r) {G : ℝ → X} {φ : ℕ → 𝓓₀}
    (hG : MemLp G 2 μ)
    (hφ : Tendsto (fun k => ∫ t in 𝓘, ‖∇ (φ k : X → ℝ) (dlsCirclePoint c r t) - G t‖)
      atTop (𝓝 0)) {x y : ℝ} (hx : x ∈ 𝓘) (hy : y ∈ 𝓘) :
    Tendsto (fun k => φ k (dlsCirclePoint c r y) - φ k (dlsCirclePoint c r x)) atTop
      (𝓝 (∫ t in x..y, ⟪G t,r • dlsUnitTangent t⟫)) := by
  let A (k : ℕ) (t : ℝ) := ∇ (φ k : X → ℝ) (dlsCirclePoint c r t)
  let B (t : ℝ) := r • dlsUnitTangent t
  have hs : uIoc x y ⊆ 𝓘 := uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy)
  have hg : IntervalIntegrable (fun t => ⟪G t,B t⟫) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le period_nonneg |>.mpr
      ((angle_deriv_memLp hG hr).integrable (by norm_num))).mono_set
        (by rw [uIcc_of_le period_nonneg]; exact uIcc_subset_Icc hx hy)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := hφ.const_mul r
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
  have ha := smooth_arc_integrable (φ k) c r x y
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => smooth_arc_deriv (φ k) c r t) ha
  rw [← he,← intervalIntegral.integral_sub ha hg]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hc : Continuous (A k) := by
    have hF := (φ k).contDiff.continuous_fderiv (by simp)
    have hc : Continuous (dlsCirclePoint c r) :=
      continuous_iff_continuousAt.mpr fun t => (dlsCirclePoint_deriv _ _ t).continuousAt
    exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hF.comp hc)
  have hi : IntegrableOn (fun t => r * ‖A k t - G t‖) 𝓘 :=
    ((hc.integrableOn_Icc.sub (hG.integrable (by norm_num))).norm).const_mul r
  rw [← integral_const_mul]
  refine (integral_mono_ae (ha.sub hg).norm.def' (hi.mono_set hs) ?_).trans
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => mul_nonneg hr.le (norm_nonneg _))
      (Eventually.of_forall fun _ h => hs h))
  filter_upwards with t
  change ‖⟪A k t,B t⟫ - ⟪G t,B t⟫‖ ≤ r * ‖A k t - G t‖
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans_eq (by
    unfold B
    rw [norm_smul,dlsUnitTangent_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr,mul_comm])


/-- A scalar Sobolev function restricts to an absolutely continuous loop,
and the angular derivative is the tangential weak gradient times the radius. -/
theorem dls_scalar_circle_restriction (w : W1p volume ⟨ball c R,isOpen_ball⟩ 2) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∃ h : ℝ → ℝ,
      AbsolutelyContinuousOnInterval h 0 𝓛 ∧ h 𝓛 = h 0 ∧
      MemLp (deriv h) 2 μ ∧
      (∀ᵐ t ∂μ, h t = W1p.value w (dlsCirclePoint c r t) ∧
        HasDerivAt h ⟪W1p.gradient w (dlsCirclePoint c r t),r • dlsUnitTangent t⟫ t) := by
  obtain ⟨φ,hφ⟩ := dls_planar_approximation w
  have hgr : MemLp (W1p.gradient w : X → X) 2 (volume.restrict (ball c R)) := Lp.memLp _
  filter_upwards [hφ,ae_restrict_mem measurableSet_Ioo,dls_memLp_angles hgr] with r hr hr' hg
  let G (t : ℝ) := W1p.gradient w (dlsCirclePoint c r t)
  let D (t : ℝ) := ⟪G t,r • dlsUnitTangent t⟫
  have hmem : MemLp D 2 μ := angle_deriv_memLp hg hr'.1
  have hd := (intervalIntegrable_iff_integrableOn_Icc_of_le period_nonneg).mpr
    (hmem.integrable (by norm_num))
  have hn : μ ≠ 0 := by simp [Measure.restrict_eq_zero,Real.volume_Icc]; positivity
  let : NeZero μ := ⟨hn⟩
  obtain ⟨a,ha,h₀⟩ := ((ae_restrict_mem measurableSet_Icc).and hr.1).exists
  let b := W1p.value w (dlsCirclePoint c r a)
  let h (t : ℝ) := (∫ s in a..t, D s) + b
  have ha' : a ∈ uIcc 0 𝓛 := (uIcc_of_le period_nonneg).symm ▸ ha
  have hh : AbsolutelyContinuousOnInterval h 0 𝓛 :=
    (hd.absolutelyContinuousOnInterval_intervalIntegral ha').add
      ((contDiff_const (c:=b)).contDiffOn.absolutelyContinuousOnInterval)
  have hl (t : ℝ) (ht : t ∈ 𝓘) :
      Tendsto (fun k => φ k (dlsCirclePoint c r t)) atTop (𝓝 (h t)) := by
    have hi := (arc_limit hr'.1 (G:=G) hg hr.2 ha ht).add h₀
    exact hi.congr' (.of_forall fun _ => sub_add_cancel _ _)
  have he : h 𝓛 = h 0 := by
    have he' : dlsCirclePoint c r 𝓛 = dlsCirclePoint c r 0 := by
      change c + r • dlsPlane (dlsPhase 𝓛) = c + r • dlsPlane (dlsPhase 0)
      rw [dlsPhase_zero,dlsPhase_period]
    exact tendsto_nhds_unique (hl _ (right_mem_Icc.mpr period_nonneg))
      (by rw [he']; exact hl _ (left_mem_Icc.mpr period_nonneg))
  have ht : ∀ᵐ t ∂μ, HasDerivAt h (D t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hd.ae_hasDerivAt_integral]
      with t ht ht'
    exact (ht' ((uIcc_of_le period_nonneg).symm ▸ ht) _ ha').add_const b
  refine ⟨h,hh,he,hmem.ae_eq (ht.mono fun _ h => h.deriv.symm),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,hr.1,ht] with t h₁ h₂ h₃
  exact ⟨tendsto_nhds_unique (hl t h₁) h₂,h₃⟩

end LeanGeometry.QValued
