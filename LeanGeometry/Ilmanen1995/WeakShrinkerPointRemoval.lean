module

public import LeanGeometry.Ilmanen1995.WeakStaticShrinkerLimit
import LeanGeometry.Ilmanen1995.WeakShrinkerAreaDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Removing a point from the weak static shrinker equation

The cutoff step in Ilmanen's proof of Theorem 2 (p. 28) concerns the
measure of an individual sheet. It uses a local area bound, independently
of density estimates that already require the full shrinker equation.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_shrinker_cutoff (q : E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r : ℝ, 0 < r →
      ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ χ =ᶠ[𝓝 q] 1 ∧ tsupport χ ⊆ ball q r ∧
        (∀ x, ‖χ x‖ ≤ 1) ∧
        ∀ x ∈ ball q r, ∀ v : E, ‖fderiv ℝ χ x v‖ ≤ L / r * ‖v‖ := by
  let b : ContDiffBump (0 : E) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hb.continuous_fderiv (by decide)).continuousOn
  refine ⟨|L|, abs_nonneg _, fun r hr ↦ ?_⟩
  let g (x : E) := r⁻¹ • (x - q)
  have hg : ContDiff ℝ 1 g := contDiff_const.smul (contDiff_id.sub contDiff_const)
  have hgq : Tendsto g (𝓝 q) (𝓝 0) := by
    simpa only [show g q = 0 by simp [g]] using hg.continuous.tendsto q
  have hnorm (x : E) : ‖g x‖ = r⁻¹ * dist x q := by
    rw [dist_eq_norm]
    simp [g, norm_smul, abs_of_pos hr]
  refine ⟨b ∘ g, hb.comp hg, b.eventuallyEq_one.comp_tendsto hgq, ?_, ?_, ?_⟩
  · refine Subset.trans (b := closedBall q (r / 2)) (closure_minimal ?_ isClosed_closedBall)
      (closedBall_subset_ball (half_lt_self hr))
    intro x hx
    have hx' : g x ∈ support b := hx
    rw [b.support_eq, mem_ball, dist_zero_right, hnorm, inv_mul_lt_iff₀ hr] at hx'
    change dist x q < r * (1/2) at hx'
    rw [mem_closedBall]
    linarith
  · intro x
    rw [comp_apply, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one
  · intro x hx v
    have hx' : g x ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall, dist_zero_right, hnorm, inv_mul_le_iff₀ hr, mul_one]
      exact (mem_ball.mp hx).le
    have hgd : HasFDerivAt g (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const q).const_smul r⁻¹
    rw [((hb.differentiable_one _).hasFDerivAt.comp x hgd).fderiv,
      ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    refine ((fderiv ℝ b (g x)).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_right ((hL _ hx').trans (le_abs_self _)) (norm_nonneg _)).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_mul_inv, mul_assoc]

private noncomputable def shrinkerTestResidual (Y : E → E) (z : SurfaceVarifoldPoint E) : ℝ :=
  surfaceVarifoldDivergence Y z - (1 / 2 : ℝ) * surfaceVarifoldDriftTest Y z

private theorem shrinkerTestResidual_smul {χ : E → ℝ} {Y : E → E}
    (hχ : ContDiff ℝ 1 χ) (hY : ContDiff ℝ 1 Y) (z : SurfaceVarifoldPoint E) :
    shrinkerTestResidual (fun x ↦ χ x • Y x) z =
      χ z.1 * shrinkerTestResidual Y z + fderiv ℝ χ z.1 (z.2.val (Y z.1)) := by
  have hRank : ((fderiv ℝ χ z.1).smulRight (Y z.1)).toLinearMap ∘ₗ z.2.val.toLinearMap =
      ((fderiv ℝ χ z.1).toLinearMap ∘ₗ z.2.val.toLinearMap).smulRight (Y z.1) := by
    ext v
    rfl
  simp only [shrinkerTestResidual, surfaceVarifoldDivergence, surfaceVarifoldDriftTest,
    fderiv_fun_smul (hχ.differentiable_one _) (hY.differentiable_one _),
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.add_comp, LinearMap.smul_comp, map_add, map_smul, hRank,
    LinearMap.trace_smulRight, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    real_inner_smul_right, smul_eq_mul]
  ring

variable [MeasurableSpace E] [BorelSpace E]
  (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]

private theorem shrinkerTestResidual_integral {Y : E → E}
    (hY : ContDiff ℝ 1 Y) (hK : HasCompactSupport Y) :
    Integrable (shrinkerTestResidual Y) W ∧
    (∫ z, shrinkerTestResidual Y z ∂W) =
      surfaceVarifoldFirstVariation W Y - (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest Y z ∂W := by
  have h₁ := (continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (μ := W) (hasCompactSupport_surfaceVarifoldDivergence hK)
  have h₂ := ((continuous_surfaceVarifoldDriftTest hY.continuous).integrable_of_hasCompactSupport
    (μ := W) (hasCompactSupport_surfaceVarifoldDriftTest hK)).const_mul (1 / 2 : ℝ)
  exact ⟨h₁.sub h₂, (integral_sub h₁ h₂).trans (by rw [integral_const_mul]; rfl)⟩

/-- For each test in the given window the weak equation extends through
`q` when the spatial mass of small balls is bounded by `D r²`. In particular
this is local to the ambient ball where the sheet is being considered.
The slope of the cutoff costs one inverse power of the radius. -/
public theorem surfaceVarifoldFirstVariation_eq_half_drift_of_punctured
    (q : E) {U : Set E} {D : ℝ}
    (hMass : ∀ᶠ r in 𝓝[>] (0 : ℝ), (surfaceVarifoldMass W).real (ball q r) ≤ D * r ^ 2)
    (hAway : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ U \ {q} →
      surfaceVarifoldFirstVariation W X = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest X z ∂W)
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hK : HasCompactSupport Y) (hU : tsupport Y ⊆ U) :
    surfaceVarifoldFirstVariation W Y = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest Y z ∂W := by
  obtain ⟨L, hL, hcut⟩ := exists_shrinker_cutoff q
  have hR : Continuous (shrinkerTestResidual Y) :=
    (continuous_surfaceVarifoldDivergence hY).sub
      (continuous_const.mul (continuous_surfaceVarifoldDriftTest hY.continuous))
  have hC : IsCompact ((Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' closedBall q 1) :=
    isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall q 1)
  obtain ⟨C, hC⟩ := hC.exists_bound_of_continuousOn hR.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall q 1).exists_bound_of_continuousOn hY.continuous.continuousOn
  obtain ⟨hint, heq⟩ := shrinkerTestResidual_integral W hY hK
  apply sub_eq_zero.mp
  rw [← heq]
  apply norm_le_zero_iff.mp
  have hlim : Tendsto (fun r : ℝ ↦ (|C| * r + L * |B|) * D * r) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ ↦ (|C| * r + L * |B|) * D * r) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply ge_of_tendsto hlim
  filter_upwards [hMass, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hrMass hr hr1
  change 0 < r at hr
  change r < 1 at hr1
  obtain ⟨χ, hχ, hχq, hχs, hχb, hχd⟩ := hcut r hr
  let X (x : E) := (1 - χ x) • Y x
  have hX : ContDiff ℝ 1 X := (contDiff_const.sub hχ).smul hY
  have hXK : HasCompactSupport X := HasCompactSupport.smul_left (f := fun x ↦ 1 - χ x) hK
  have hXs : tsupport X ⊆ U \ {q} := by
    have hXq : q ∉ tsupport X := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [hχq] with x hx
      simp [X, show χ x = 1 from hx]
    exact fun x hx ↦ ⟨hU (tsupport_smul_subset_right (fun t ↦ 1 - χ t) Y hx),
      fun he ↦ hXq ((show x = q from he) ▸ hx)⟩
  obtain ⟨hintX, heqX⟩ := shrinkerTestResidual_integral W hX hXK
  have hzero : (∫ z, shrinkerTestResidual X z ∂W) = 0 :=
    heqX.trans (sub_eq_zero.mpr (hAway X hX hXK hXs))
  have hdiff (z : SurfaceVarifoldPoint E) :
      shrinkerTestResidual Y z - shrinkerTestResidual X z =
        shrinkerTestResidual (fun x ↦ χ x • Y x) z := by
    unfold X
    rw [shrinkerTestResidual_smul (contDiff_const.sub hχ) hY, shrinkerTestResidual_smul hχ hY,
      fderiv_const_sub, neg_apply]
    ring
  have he : (∫ z, shrinkerTestResidual Y z ∂W) =
      ∫ z, shrinkerTestResidual (fun x ↦ χ x • Y x) z ∂W := by
    simp_rw [← hdiff]
    rw [integral_sub hint hintX, hzero, sub_zero]
  let S := (Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' ball q r
  have hFin : W S < ⊤ :=
    (measure_mono (preimage_mono ball_subset_closedBall)).trans_lt
      (isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall q r)).measure_lt_top
  have hOut (z : SurfaceVarifoldPoint E) (hz : z ∉ S) :
      shrinkerTestResidual (fun x ↦ χ x • Y x) z = 0 := by
    have ht : z.1 ∉ tsupport (fun x ↦ χ x • Y x) :=
      fun hx ↦ hz (hχs (tsupport_smul_subset_left χ Y hx))
    have hv : χ z.1 • Y z.1 = 0 := notMem_support.mp (fun hm ↦ ht (subset_tsupport _ hm))
    rw [shrinkerTestResidual, surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport ht]
    simp [surfaceVarifoldDriftTest, hv]
  have hBd (z : SurfaceVarifoldPoint E) (hz : z ∈ S) :
      ‖shrinkerTestResidual (fun x ↦ χ x • Y x) z‖ ≤ |C| + L / r * |B| := by
    have hz' : z.1 ∈ closedBall q 1 := ball_subset_closedBall (ball_subset_ball hr1.le hz)
    rw [shrinkerTestResidual_smul hχ hY]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχb _)).trans ((hC z hz').trans (le_abs_self _))
    · have hp : ‖z.2.val (Y z.1)‖ ≤ ‖Y z.1‖ := by
        obtain ⟨P, -, hP⟩ := z.2.property
        rw [← hP]
        exact P.norm_starProjection_apply_le _
      exact (hχd _ hz _).trans (mul_le_mul_of_nonneg_left
        (hp.trans ((hB _ hz').trans (le_abs_self _))) (by positivity))
  have hmassS : W.real S ≤ D * r ^ 2 := by
    rwa [measureReal_def, surfaceVarifoldMass, Measure.map_apply measurable_fst measurableSet_ball] at hrMass
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hOut]
  refine (norm_setIntegral_le_of_norm_le_const hFin hBd).trans
    ((mul_le_mul_of_nonneg_left hmassS (by positivity)).trans_eq ?_)
  field_simp

/-- Application to a single sheet whose weight on small balls is bounded
by that of the whole blowup. Here `V` is the full weak static limit. Its
finite density supplies the growth bound for `W` before the equation has
been extended on that individual sheet. The comparison is only spatial. -/
public theorem surfaceVarifoldFirstVariation_eq_half_drift_of_dominated_sheet
    (q : E) {U : Set E} {V : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V]
    (hV : IsWeakStaticSurfaceShrinker V)
    (hDom : ∀ᶠ r in 𝓝[>] (0 : ℝ), surfaceVarifoldMass W (ball q r) ≤ surfaceVarifoldMass V (ball q r))
    (hAway : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ U \ {q} →
      surfaceVarifoldFirstVariation W X = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest X z ∂W)
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hK : HasCompactSupport Y) (hU : tsupport Y ⊆ U) :
    surfaceVarifoldFirstVariation W Y = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest Y z ∂W := by
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass V
  obtain ⟨θ, -, hθ⟩ := exists_finite_weakStaticShrinker_areaDensity V hV q
  apply surfaceVarifoldFirstVariation_eq_half_drift_of_punctured W q
    (D := (θ + 1) * Real.pi) _ hAway hY hK hU
  filter_upwards [hDom, self_mem_nhdsWithin,
    hθ.eventually (gt_mem_nhds (show θ < θ + 1 by linarith))] with r hdom hr hbound
  change 0 < r at hr
  have hfin : surfaceVarifoldMass V (ball q r) < ⊤ := measure_ball_lt_top
  have hlt : (surfaceVarifoldMass V).real (ball q r) / (Real.pi * r ^ 2) < θ + 1 := hbound
  rw [mul_assoc]
  exact (ENNReal.toReal_mono hfin.ne hdom).trans ((div_lt_iff₀ (by positivity)).mp hlt).le

/-- The global version yields the repository's weak static equation for the
original position–plane measure. -/
public theorem isWeakStaticSurfaceShrinker_of_punctured (q : E) {D : ℝ}
    (hMass : ∀ᶠ r in 𝓝[>] (0 : ℝ), (surfaceVarifoldMass W).real (ball q r) ≤ D * r ^ 2)
    (hAway : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → q ∉ tsupport X →
      surfaceVarifoldFirstVariation W X = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest X z ∂W) :
    IsWeakStaticSurfaceShrinker W := by
  intro Y hY hK
  exact surfaceVarifoldFirstVariation_eq_half_drift_of_punctured W q hMass
    (fun X hX hXK hXs ↦ hAway X hX hXK (fun h ↦ (hXs h).2 rfl)) hY hK (subset_univ _)

end LeanGeometry.Ilmanen1995
