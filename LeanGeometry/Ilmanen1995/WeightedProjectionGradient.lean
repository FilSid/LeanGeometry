module

public import LeanGeometry.Ilmanen1995.RegularProjectionBranch
public import LeanGeometry.Ilmanen1995.CompactWeightedFiberSum
public import LeanGeometry.Ilmanen1995.WeightedProjectionFibers
public import LeanGeometry.Ilmanen1995.ProjectionCutoff
public import LeanGeometry.Ilmanen1995.ProjectionComparisonSets
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The total gradient of the weighted projected count -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

/-- Compact material region of regular projection, retaining distinct
material preimages even at a self-intersection. -/
@[expose] public def projectionPiece (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (ρ : ℝ) :
    Set M :=
  {m | ‖S.position m‖ ≤ 5 ∧ ‖(S.tangentPlane m).val - P.starProjection‖ ≤ ρ}

omit [T2Space M] [BorelSpace M] in
public theorem isCompact_projectionPiece (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (ρ : ℝ) :
    IsCompact (S.projectionPiece P ρ) := by
  have h : IsCompact {m | ‖S.position m‖ ≤ 5} := by
    simpa only [preimage_ofPred_eq,Metric.closedBall,dist_zero_right] using
      S.proper.isCompact_preimage (isCompact_closedBall (0:E) 5)
  exact h.inter_right (isClosed_le
    ((continuous_subtype_val.comp S.continuous_tangentPlane).sub continuous_const).norm continuous_const)

/-- Total cutoff weight along all projected branches. -/
@[expose] public noncomputable def weightedProjectionCount
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (ρ : ℝ) (e : P ≃ₗᵢ[ℝ] ℂ)
    (χ : E × (E →L[ℝ] E) → ℝ) (y : ℂ) : ℝ :=
  let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
  ∑' m : {m ∈ S.projectionPiece P ρ | p m = y}, χ (S.position m.val,(S.tangentPlane m.val).val)

variable {P : Submodule ℝ E} {ρ δ C : ℝ} {χ : E × (E →L[ℝ] E) → ℝ}

omit [T2Space M] [BorelSpace M] in
private theorem cutoff_on_projection_branch (S : ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (e : P ≃ₗᵢ[ℝ] ℂ) (hc : IsProjectionCutoff P.starProjection ρ δ C χ)
    {m : M} (hm : m ∈ S.projectionPiece P ρ) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    let w (x : M) := χ (S.position x,(S.tangentPlane x).val)
    let A := {x | 4 ≤ ‖S.position x‖ ∨ δ ≤ ‖(S.tangentPlane x).val - P.starProjection‖}
    let g (x : M) := ENNReal.ofReal (C * ((if 4 ≤ ‖S.position x‖ then 2 else 0) +
          16 * Real.sqrt (S.secondFundamentalSq x)))
    ∃ b : OpenPartialHomeomorph M ℂ, m ∈ b.source ∧ EqOn b p b.source ∧
      ContDiffAt ℝ 1 (w ∘ b.symm) (p m) ∧
        ENNReal.ofReal ‖fderiv ℝ (w ∘ b.symm) (p m)‖ ≤ A.indicator g m := by
  intro p w A g
  obtain ⟨_,_,hC,hχ,_,_,hone,hbnd,hρ,hin⟩ := hc
  obtain ⟨b,hb,he,hf,hL⟩ :=
    S.exists_projection_branch_with_curvature_control h3 P e (hm.2.trans (hρ.trans (by norm_num)))
  let L (z : ℂ) := (S.position (b.symm z),(S.tangentPlane (b.symm z)).val)
  have hid : b.symm (p m) = m := by rw [← show b m = p m from he hb,b.left_inv hb]
  have heq : L (p m) = (S.position m,(S.tangentPlane m).val) := by simp only [L,hid]
  refine ⟨b,hb,he,hχ.contDiffAt.comp (p m) hf,?_⟩
  change ENNReal.ofReal ‖fderiv ℝ (χ ∘ L) (p m)‖ ≤ _
  by_cases hm' : m ∈ A
  · rw [indicator_of_mem hm',fderiv_comp (p m) (hχ.differentiable_one _) (hf.differentiableAt one_ne_zero)]
    apply ENNReal.ofReal_le_ofReal
    have hb : ‖fderiv ℝ χ (L (p m))‖ ≤ C := by rw [heq]; exact hbnd _ hm.1 hm.2
    refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun w ↦ ?_
    · split <;> positivity
    rw [ContinuousLinearMap.comp_apply,mul_assoc,add_mul]
    by_cases h4 : 4 ≤ ‖S.position m‖
    · rw [ite_eq_left h4]
      refine (ContinuousLinearMap.le_of_opNorm_le _ hb _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC
      rw [Prod.norm_def]
      exact max_le ((hL w).1.trans (le_add_of_nonneg_right (by positivity)))
        ((hL w).2.trans (le_add_of_nonneg_left (by positivity)))
    · have hl : ‖(L (p m)).1‖ < 4 := by rw [heq]; exact lt_of_not_ge h4
      rw [ite_eq_right h4,zero_mul,zero_add,hin _ hl]
      refine (ContinuousLinearMap.le_of_opNorm_le _ hb _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
      exact (hL w).2
  · have h : ‖S.position m‖ < 4 ∧ ‖(S.tangentPlane m).val - P.starProjection‖ < δ := by
      simpa only [A,mem_ofPred_eq,not_or,not_le] using hm'
    have h1 := hone (S.position m,(S.tangentPlane m).val) h.1 h.2
    have ht : Tendsto L (𝓝 (p m)) (𝓝 (S.position m,(S.tangentPlane m).val)) := by
      rw [← heq]
      exact hf.continuousAt
    rw [(h1.comp_tendsto ht).fderiv_eq]
    simp [comp_def]

/-- The actual weighted count is C¹, with total gradient bounded by a
curvature integral over the transition region alone. -/
public theorem weightedProjectionCount_gradient
    (S : ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (e : P ≃ₗᵢ[ℝ] ℂ) (hc : IsProjectionCutoff P.starProjection ρ δ C χ) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    let A := (fun m ↦ (S.position m,S.tangentPlane m)) ⁻¹' projectionTransition P ρ δ
    let f := S.weightedProjectionCount P ρ e χ
    (∀ y, {m ∈ S.projectionPiece P ρ | p m = y}.Finite) ∧ ContDiff ℝ 1 f ∧
      (∫⁻ y in Metric.closedBall (0:ℂ) 3, ENNReal.ofReal ‖fderiv ℝ f y‖) ≤
        ∫⁻ x in A, ENNReal.ofReal (C * ((if 4 ≤ ‖S.position x‖ then 2 else 0) +
          16 * Real.sqrt (S.secondFundamentalSq x))) ∂S.area := by
  intro p A f
  let w (m : M) := χ (S.position m,(S.tangentPlane m).val)
  let D := {m | 4 ≤ ‖S.position m‖ ∨ δ ≤ ‖(S.tangentPlane m).val - P.starProjection‖}
  let K := S.projectionPiece P ρ
  let g (m : M) := ENNReal.ofReal (C * ((if 4 ≤ ‖S.position m‖ then 2 else 0) +
    16 * Real.sqrt (S.secondFundamentalSq m)))
  have hK := S.isCompact_projectionPiece P ρ
  have hp : Continuous p := e.continuous.comp (P.orthogonalProjectionOnto.continuous.comp
    S.proper.continuous)
  have hA : MeasurableSet A := ((isCompact_projectionTransition P ρ δ).isClosed.preimage
    (S.proper.continuous.prodMk S.continuous_tangentPlane)).measurableSet
  have hg : Measurable g := (measurable_const.mul ((Measurable.ite
    (measurableSet_le measurable_const S.proper.continuous.norm.measurable)
    measurable_const measurable_const).add
    (measurable_const.mul S.continuous_secondFundamentalSq.sqrt.measurable))).ennreal_ofReal
  have hw : support w ⊆ K := fun x hx ↦ hc.2.2.2.2.2.1 _ hx
  obtain ⟨hfin,hf,hg'⟩ := contDiff_weighted_fiber_sum_of_compact hp hK hw (D.indicator g)
    (fun _ hm ↦ S.cutoff_on_projection_branch h3 e hc hm)
  refine ⟨hfin,hf,?_⟩
  let F (y : ℂ) := ∑' m : {m ∈ K | p m = y}, A.indicator g m.val
  have hmono (y : ℂ) (hy : y ∈ Metric.closedBall (0:ℂ) 3) :
      ENNReal.ofReal ‖fderiv ℝ f y‖ ≤ F y := by
    refine (hg' y).trans (tsum_le_tsum fun m ↦ ?_)
    by_cases hm : m.val ∈ D
    · have hy' : ‖P.orthogonalProjectionOnto (S.position m.val)‖ ≤ 3 := by
        rw [← e.norm_map]
        change ‖p m.val‖ ≤ 3
        rw [m.property.2]
        simpa using hy
      have hMa : m.val ∈ A := ⟨m.property.1.1,m.property.1.2,hy',hm⟩
      rw [indicator_of_mem hm,indicator_of_mem hMa]
    · rw [indicator_of_notMem hm]
      exact bot_le
  refine (setLIntegral_mono' measurableSet_closedBall hmono).trans ?_
  refine (lintegral_mono_set (subset_univ _)).trans ?_
  rw [setLIntegral_univ]
  refine (S.lintegral_weighted_projected_fiber_le_area P e hK.measurableSet
    (hg.indicator hA)).trans ?_
  rw [lintegral_indicator hA,Measure.restrict_restrict hA]
  exact lintegral_mono_set inter_subset_left

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
