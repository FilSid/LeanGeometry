module

public import LeanGeometry.Ilmanen1995.StaticShrinkerSpatialTangents
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.NormNum

/-! # Identifying the marked planes of a stationary surface varifold

An affine support condition on the *weight* determines the marks by
first variation. The argument does not require rectifiability. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem divergence_smul_test {f : E → ℝ} {Y : E → E}
    (hf : ContDiff ℝ 1 f) (hY : ContDiff ℝ 1 Y) (q : SurfaceVarifoldPoint E) :
    surfaceVarifoldDivergence (fun x ↦ f x • Y x) q =
      f q.1 * surfaceVarifoldDivergence Y q + fderiv ℝ f q.1 (q.2.val (Y q.1)) := by
  have hr : ((fderiv ℝ f q.1).smulRight (Y q.1)).toLinearMap ∘ₗ q.2.val.toLinearMap =
      ((fderiv ℝ f q.1).toLinearMap ∘ₗ q.2.val.toLinearMap).smulRight (Y q.1) := by
    ext v
    rfl
  simp only [surfaceVarifoldDivergence,
    fderiv_fun_smul (hf.differentiable_one _) (hY.differentiable_one _),
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.add_comp, LinearMap.smul_comp, map_add, map_smul, hr,
    LinearMap.trace_smulRight, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]

variable [MeasurableSpace E] [BorelSpace E]
  {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]

private theorem mark_normal_of_vanishing_test
    (hW : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      (∀ᵐ q ∂W, Y q.1 = 0) → surfaceVarifoldFirstVariation W Y = 0)
    {f : E → ℝ} {g : E → E} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hd : ∀ x v, fderiv ℝ f x v = ⟪g x, v⟫_ℝ)
    {U : Set E} (hU : IsOpen U)
    (hz : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ U → f x = 0)
    {p : SurfaceVarifoldPoint E} (hp : p ∈ W.support) (hpU : p.1 ∈ U) :
    p.2.val (g p.1) = 0 := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU p.1 hpU
  let χ : ContDiffBump p.1 := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let Y (x : E) := χ x • g x
  let T (x : E) := f x • Y x
  have hY : ContDiff ℝ 1 Y := χ.contDiff.smul hg
  have hT : ContDiff ℝ 1 T := hf.smul hY
  have hcY : HasCompactSupport Y := χ.hasCompactSupport.smul_right
  have hcT : HasCompactSupport T := hcY.smul_left
  have hpos : ∀ᵐ q ∂W, q.1 ∈ (surfaceVarifoldMass W).support :=
    ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ x ∂surfaceVarifoldMass W, x ∈ (surfaceVarifoldMass W).support from
        Measure.support_mem_ae)
  have hzero : ∀ᵐ q ∂W, T q.1 = 0 := by
    filter_upwards [hpos] with q hq
    by_cases h : χ q.1 = 0
    · simp [T,Y,h]
    · have hmem : q.1 ∈ support χ := h
      rw [χ.support_eq] at hmem
      simp [T,hz _ hq (hball hmem)]
  have hdv (q : SurfaceVarifoldPoint E) (hq : q.1 ∈ (surfaceVarifoldMass W).support)
      (hqu : q.1 ∈ U) :
      surfaceVarifoldDivergence T q = χ q.1 * ‖q.2.val (g q.1)‖^2 := by
    obtain ⟨K,_,hK⟩ := q.2.property
    have hi := K.starProjection_inner_eq_zero (g q.1) (K.starProjection (g q.1))
      (K.starProjection_apply_mem _)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hi
    rw [divergence_smul_test hf hY, hz _ hq hqu, zero_mul, zero_add, hd, ← hK]
    simp only [Y, map_smul, real_inner_smul_right, hi]
  have hn : 0 ≤ᵐ[W] surfaceVarifoldDivergence T := by
    filter_upwards [hpos] with q hq
    change 0 ≤ surfaceVarifoldDivergence T q
    by_cases h : q.1 ∈ U
    · rw [hdv _ hq h]
      exact mul_nonneg χ.nonneg (sq_nonneg _)
    have hχ : χ q.1 = 0 := notMem_support.mp (by rw [χ.support_eq]; exact mt (@hball _) h)
    have hχd : fderiv ℝ χ q.1 = 0 :=
      (χ.nonneg' |> fun hn ↦ (show IsMinOn χ univ q.1 from
        fun x _ ↦ hχ ▸ hn x).isLocalMin (univ_mem)).fderiv_eq_zero
    rw [divergence_smul_test hf hY]
    simp only [Y,divergence_smul_test (χ.contDiff (n := 1)) hg,hχ,hχd,
      zero_mul, mul_zero, zero_apply, zero_smul, map_zero, add_zero, le_refl]
  have hc := continuous_surfaceVarifoldDivergence hT
  have hae : surfaceVarifoldDivergence T =ᵐ[W] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn
      (hc.integrable_of_hasCompactSupport (hasCompactSupport_surfaceVarifoldDivergence hcT))).mp
      (hW T hT hcT hzero)
  have hP : p.1 ∈ (surfaceVarifoldMass W).support :=
    Measure.support_subset_of_isClosed
      (Measure.isClosed_support.preimage continuous_fst) hpos hp
  have he : surfaceVarifoldDivergence T p = 0 :=
    Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) hae hp
  rw [hdv _ hP hpU,χ.eventuallyEq_one.eq_of_nhds, Pi.one_apply, one_mul,
    sq_eq_zero_iff,norm_eq_zero] at he
  exact he


omit [BorelSpace E] [IsFiniteMeasureOnCompacts W] in
private theorem weakStatic_vanishing_test (hW : IsWeakStaticSurfaceShrinker W)
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hK : HasCompactSupport Y)
    (h0 : ∀ᵐ q ∂W, Y q.1 = 0) : surfaceVarifoldFirstVariation W Y = 0 := by
  rw [hW Y hY hK, integral_eq_zero_of_ae, mul_zero]
  filter_upwards [h0] with q hq
  simp [surfaceVarifoldDriftTest, hq]

private theorem mark_gradient_local
    (hW : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      (∀ᵐ q ∂W, Y q.1 = 0) → surfaceVarifoldFirstVariation W Y = 0)
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hz : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ U → f x = 0)
    {p : SurfaceVarifoldPoint E} (hp : p ∈ W.support) (hpU : p.1 ∈ U) :
    p.2.val (gradient f p.1) = 0 := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hpU)
  let χ : ContDiffBump p.1 := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hχ : tsupport χ ⊆ U := by rw [χ.tsupport_eq]; exact hball
  let F : E → ℝ := fun x ↦ χ x * f x
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact χ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hχ hx)))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    simp [F, image_eq_zero_of_notMem_tsupport hy]
  have hg : ContDiff ℝ 1 (gradient F) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hF.fderiv_right (by norm_num))
  have hEq : F =ᶠ[𝓝 p.1] f := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    simp [F, hx]
  have hgrad : gradient f p.1 = gradient F p.1 := by
    unfold gradient
    rw [hEq.fderiv_eq]
  rw [hgrad]
  apply mark_normal_of_vanishing_test hW (hF.of_le (by norm_num)) hg
    (fun _ _ ↦ inner_gradient_left.symm) hU _ hp hpU
  intro x hx hxu
  simp [F, hz x hx hxu]

/-- A weak static shrinker's marked planes annihilate the gradient of every C²
constraint satisfied locally by its weight. This holds at *each* joint support point. -/
public theorem IsWeakStaticSurfaceShrinker.mark_gradient_eq_zero
    (hW : IsWeakStaticSurfaceShrinker W) {f : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hz : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ U → f x = 0)
    {p : SurfaceVarifoldPoint E} (hp : p ∈ W.support) (hpU : p.1 ∈ U) :
    p.2.val (gradient f p.1) = 0 :=
  mark_gradient_local (weakStatic_vanishing_test hW) hU hf hz hp hpU

/-- The same local constraint test applies to arbitrary stationary tangent varifolds. -/
public theorem IsStationarySurfaceVarifold.mark_gradient_eq_zero
    (hW : IsStationarySurfaceVarifold W) {f : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hz : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ U → f x = 0)
    {p : SurfaceVarifoldPoint E} (hp : p ∈ W.support) (hpU : p.1 ∈ U) :
    p.2.val (gradient f p.1) = 0 :=
  mark_gradient_local (fun Y hY hK _ ↦ hW Y hY hK) hU hf hz hp hpU

private theorem mark_eq_of_affine_vanishing_test
    (hW : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      (∀ᵐ q ∂W, Y q.1 = 0) → surfaceVarifoldFirstVariation W Y = 0)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2) (y : E)
    {U : Set E} (hU : IsOpen U)
    (hS : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ U → x - y ∈ L)
    {p : SurfaceVarifoldPoint E} (hp : p ∈ W.support) (hpU : p.1 ∈ U) :
    p.2 = SurfacePlane.ofSubmodule L hL := by
  obtain ⟨K,hK,hP⟩ := p.2.property
  have hLK : Lᗮ ≤ Kᗮ := by
    intro v hv
    rw [← K.starProjection_apply_eq_zero_iff, hP]
    let f : E → ℝ := fun x ↦ innerSL ℝ v x - innerSL ℝ v y
    have hf : ContDiff ℝ 1 f := (innerSL ℝ v).contDiff.sub contDiff_const
    have hd (x w : E) : fderiv ℝ f x w = ⟪v, w⟫_ℝ := by
      rw [show fderiv ℝ f x = innerSL ℝ v from
        ((innerSL ℝ v).hasFDerivAt.sub_const _).fderiv, innerSL_apply_apply]
    apply mark_normal_of_vanishing_test hW hf (g := fun _ ↦ v) contDiff_const hd hU _ hp hpU
    intro x hx hxu
    simpa only [f, innerSL_apply_apply, inner_sub_right] using
      (L.mem_orthogonal' v).mp hv _ (hS x hx hxu)
  have hKL := Submodule.orthogonal_le_orthogonal_iff.mp hLK
  have he := Submodule.eq_of_le_of_finrank_eq hKL (hK.trans hL.symm)
  subst K
  exact Subtype.ext hP.symm

/-- For a stationary surface varifold, even a local affine two-plane condition
on the weight identifies all joint marks over that open set. -/
public theorem IsStationarySurfaceVarifold.mark_eq_of_support_subset_affinePlane
    (hW : IsStationarySurfaceVarifold W)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2) (y : E)
    {U : Set E} (hU : IsOpen U)
    (hS : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ U → x - y ∈ L)
    {p : SurfaceVarifoldPoint E} (hp : p ∈ W.support) (hpU : p.1 ∈ U) :
    p.2 = SurfacePlane.ofSubmodule L hL :=
  mark_eq_of_affine_vanishing_test (fun Y hY hK _ ↦ hW Y hY hK) L hL y hU hS hp hpU

/-- Flat support identifies the entire joint measure, without assuming
rectifiability, density bounds or a prior graph representation. -/
public theorem IsStationarySurfaceVarifold.eq_map_of_support_subset_affinePlane
    (hW : IsStationarySurfaceVarifold W)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2) (y : E)
    (hS : ∀ x ∈ (surfaceVarifoldMass W).support, x - y ∈ L) :
    W = (surfaceVarifoldMass W).map (fun x ↦ (x, SurfacePlane.ofSubmodule L hL)) := by
  unfold surfaceVarifoldMass
  have hm : Measurable (fun x : E ↦ (x, SurfacePlane.ofSubmodule L hL)) :=
    measurable_id.prodMk measurable_const
  rw [Measure.map_map hm measurable_fst]
  conv_lhs => rw [← Measure.map_id (μ := W)]
  apply Measure.map_congr
  filter_upwards [Measure.support_mem_ae (μ := W)] with p hp
  exact Prod.ext rfl (hW.mark_eq_of_support_subset_affinePlane L hL y isOpen_univ
    (fun x hx _ ↦ hS x hx) hp (mem_univ _))

end LeanGeometry.Ilmanen1995
