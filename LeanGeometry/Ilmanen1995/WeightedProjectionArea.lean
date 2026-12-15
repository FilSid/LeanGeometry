module

public import LeanGeometry.Ilmanen1995.WeightedProjectionGradient
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Comparison of the actual weighted count and marked area -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

variable {P : Submodule ℝ E} {ρ δ C : ℝ} {χ : E × (E →L[ℝ] E) → ℝ}

private theorem ofReal_sum_fiber {X : Type*} {A : Set X} (ha : A.Finite) {w : X → ℝ}
    (hw : ∀ m, 0 ≤ w m) :
    ENNReal.ofReal (∑' m : A, w m.val) = ∑' m, A.indicator (fun v ↦ ENNReal.ofReal (w v)) m := by
  let : Fintype A := ha.fintype
  rw [← tsum_subtype,tsum_fintype,tsum_fintype]
  exact ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hw _)

private theorem card_le_ofReal_sum_fiber {X : Type*} {A B : Set X} (ha : A.Finite) {w : X → ℝ}
    (hw : ∀ m, 0 ≤ w m) (hs : B ⊆ A) (he : ∀ m ∈ B, w m = 1) :
    (ENat.card B : ℝ≥0∞) ≤ ENNReal.ofReal (∑' m : A, w m.val) := by
  rw [ofReal_sum_fiber ha hw,← ENNReal.tsum_one,tsum_subtype B (fun _ ↦ 1)]
  refine tsum_le_tsum fun m ↦ ?_
  by_cases hm : m ∈ B
  · rw [indicator_of_mem hm,indicator_of_mem (hs hm),he m hm,ENNReal.ofReal_one]
  · rw [indicator_of_notMem hm]
    exact bot_le

private theorem ofReal_sum_fiber_le_card {X : Type*} {A B : Set X} (ha : A.Finite) {w : X → ℝ}
    (hw : ∀ m, w m ∈ Icc (0:ℝ) 1) (hs : A ⊆ B) :
    ENNReal.ofReal (∑' m : A, w m.val) ≤ (ENat.card B : ℝ≥0∞) := by
  rw [ofReal_sum_fiber ha (fun m ↦ (hw m).1),← ENNReal.tsum_one,tsum_subtype B (fun _ ↦ 1)]
  refine tsum_le_tsum fun m ↦ ?_
  by_cases hm : m ∈ A
  · rw [indicator_of_mem hm,indicator_of_mem (hs hm)]
    exact (ENNReal.ofReal_le_ofReal (hw m).2).trans_eq ENNReal.ofReal_one
  · rw [indicator_of_notMem hm]
    exact bot_le

variable [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] in
public theorem varifold_apply (S : ProperImmersedSurfaceSlice M E)
    {A : Set (SurfaceVarifoldPoint E)} (ha : MeasurableSet A) :
    S.varifold A = S.area ((fun m ↦ (S.position m,S.tangentPlane m)) ⁻¹' A) :=
  Measure.map_apply (S.proper.continuous.prodMk S.continuous_tangentPlane).measurable ha

/-- The count is a natural number on the unit disk except possibly
above the projection of the transition region. -/
public theorem volume_noninteger_weightedProjectionCount_le
    (S : ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (e : P ≃ₗᵢ[ℝ] ℂ) (hc : IsProjectionCutoff P.starProjection ρ δ C χ) :
    volume {y ∈ Metric.closedBall (0:ℂ) 1 |
      S.weightedProjectionCount P ρ e χ y ∉ range (Nat.cast : ℕ → ℝ)} ≤
        S.varifold (projectionTransition P ρ δ) := by
  obtain ⟨hfin,hf,_⟩ := S.weightedProjectionCount_gradient h3 e hc
  let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
  let A := (fun m ↦ (S.position m,S.tangentPlane m)) ⁻¹' projectionTransition P ρ δ
  have hA : MeasurableSet A := (S.proper.continuous.prodMk S.continuous_tangentPlane).measurable
    (isCompact_projectionTransition P ρ δ).measurableSet
  rw [S.varifold_apply (isCompact_projectionTransition P ρ δ).measurableSet]
  refine S.volume_le_area_of_subset_projection P e hA (measurableSet_closedBall.inter
    (hf.continuous.measurable Nat.isClosedEmbedding_coe_real.isClosed_range.measurableSet.compl)) ?_
  intro y hy
  by_contra hn
  apply hy.2
  let F := {m ∈ S.projectionPiece P ρ | p m = y}
  let : Fintype F := (hfin y).fintype
  have hone (m : F) : χ (S.position m.val,(S.tangentPlane m.val).val) = 1 := by
    have h3' : ‖P.orthogonalProjectionOnto (S.position m.val)‖ ≤ 3 := by
      rw [← e.norm_map]
      change ‖p m.val‖ ≤ 3
      rw [m.property.2]
      exact (by simpa using hy.1 : ‖y‖ ≤ 1).trans (by norm_num)
    have hnot : ¬ (4 ≤ ‖S.position m.val‖ ∨
        δ ≤ ‖(S.tangentPlane m.val).val - P.starProjection‖) :=
      fun h ↦ hn ⟨m.val,⟨m.property.1.1,m.property.1.2,h3',h⟩,m.property.2⟩
    obtain ⟨h1,h2⟩ := not_or.mp hnot
    exact (hc.2.2.2.2.2.2.1 (S.position m.val,(S.tangentPlane m.val).val)
      (lt_of_not_ge h1) (lt_of_not_ge h2)).self_of_nhds
  refine ⟨Fintype.card F,?_⟩
  change (Fintype.card F : ℝ) = ∑' m : F, χ (S.position m.val,(S.tangentPlane m.val).val)
  simp only [tsum_fintype,hone,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

/-- All nonzero values over the unit disk lie in the projection of
the corresponding closed angular cylinder. -/
public theorem volume_nonzero_weightedProjectionCount_le
    (S : ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (e : P ≃ₗᵢ[ℝ] ℂ) (hc : IsProjectionCutoff P.starProjection ρ δ C χ) :
    volume {y ∈ Metric.closedBall (0:ℂ) 1 | S.weightedProjectionCount P ρ e χ y ≠ 0} ≤
        S.varifold (projectionUnitCylinder P ρ) := by
  obtain ⟨_,hf,_⟩ := S.weightedProjectionCount_gradient h3 e hc
  let A := (fun m ↦ (S.position m,S.tangentPlane m)) ⁻¹' projectionUnitCylinder P ρ
  have hA : MeasurableSet A := (S.proper.continuous.prodMk S.continuous_tangentPlane).measurable
    (isCompact_projectionUnitCylinder P ρ).measurableSet
  rw [S.varifold_apply (isCompact_projectionUnitCylinder P ρ).measurableSet]
  refine S.volume_le_area_of_subset_projection P e hA (measurableSet_closedBall.inter
    (hf.continuous.measurable (measurableSet_singleton (0:ℝ)).compl)) ?_
  intro y hy
  let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
  let F := {m ∈ S.projectionPiece P ρ | p m = y}
  have hF : Nonempty F := by
    by_contra! h
    apply hy.2
    exact tsum_empty
  obtain ⟨m⟩ := hF
  refine ⟨m.val,⟨m.property.1.1,m.property.1.2,?_⟩,m.property.2⟩
  rw [← e.norm_map]
  change ‖p m.val‖ ≤ 1
  rw [m.property.2]
  simpa using hy.1

/-- Upper area estimate localized to any measurable part of the unit disk.
This retains the distribution of projected mass inside the disk. -/
public theorem weightedProjectionCount_setIntegral_le
    (S : ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (e : P ≃ₗᵢ[ℝ] ℂ) (hc : IsProjectionCutoff P.starProjection ρ δ C χ)
    {B : Set ℂ} (hB : MeasurableSet B) (hsub : B ⊆ Metric.closedBall (0:ℂ) 1) :
    let f := S.weightedProjectionCount P ρ e χ
    let p (q : SurfaceVarifoldPoint E) := e (P.orthogonalProjectionOnto q.1)
    ENNReal.ofReal (∫ y in B, f y) ≤ S.varifold (projectionUnitCylinder P ρ ∩ p ⁻¹' B) := by
  intro f π
  obtain ⟨hfin,hf,_⟩ := S.weightedProjectionCount_gradient h3 e hc
  let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
  let w (x : M) := χ (S.position x,(S.tangentPlane x).val)
  let q (x : M) := (S.position x,S.tangentPlane x)
  have hq : Measurable q := (S.proper.continuous.prodMk S.continuous_tangentPlane).measurable
  have hw (m : M) : w m ∈ Icc (0:ℝ) 1 := hc.2.2.2.2.1 _
  have hnn (y : ℂ) : 0 ≤ f y := tsum_nonneg fun m ↦ (hw m.val).1
  have hJ : ENNReal.ofReal (∫ y in B, f y) = ∫⁻ y in B, ENNReal.ofReal (f y) :=
    ofReal_integral_eq_lintegral_ofReal
      ((hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub)
        (ae_of_all _ hnn)
  let U := projectionUnitCylinder P ρ ∩ π ⁻¹' B
  have hm : Measurable π :=
    (e.continuous.comp (P.orthogonalProjectionOnto.continuous.comp continuous_fst)).measurable
  have hu : MeasurableSet U := (isCompact_projectionUnitCylinder P ρ).measurableSet.inter (hm hB)
  let N (y : ℂ) := (ENat.card ↥{m ∈ q ⁻¹' U | p m = y} : ℝ≥0∞)
  rw [hJ,S.varifold_apply hu]
  have hle (y : ℂ) (hy : y ∈ B) : ENNReal.ofReal (f y) ≤ N y := by
    refine ofReal_sum_fiber_le_card (hfin y) hw fun x hx ↦ ⟨⟨⟨hx.1.1,hx.1.2,?_⟩,?_⟩,hx.2⟩
    · change ‖P.orthogonalProjectionOnto (S.position x)‖ ≤ 1
      rw [← e.norm_map,show e (P.orthogonalProjectionOnto (S.position x)) = y from hx.2]
      simpa using hsub hy
    · change p x ∈ B
      rwa [show p x = y from hx.2]
  refine (setLIntegral_mono' hB hle).trans ?_
  exact (setLIntegral_le_lintegral _ _).trans (S.lintegral_projected_fiber_card_le_area
    P e (hq hu)).2

/-- Both comparison estimates for the disk integral of the
projected count. The factor (1−ε)² approaches one on thinner
neighborhoods of the reference plane. -/
public theorem weightedProjectionCount_area_bounds
    (S : ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (e : P ≃ₗᵢ[ℝ] ℂ) (hc : IsProjectionCutoff P.starProjection ρ δ C χ) :
    let f := S.weightedProjectionCount P ρ e χ
    let J := ENNReal.ofReal (∫ y in Metric.closedBall (0:ℂ) 1, f y)
    (∀ y, 0 ≤ f y) ∧ J ≤ S.varifold (projectionUnitCylinder P ρ) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        ENNReal.ofReal ((1-ε)^2) * S.varifold (projectionUnitCore P ε) ≤ J := by
  intro f J
  obtain ⟨hfin,hf,_⟩ := S.weightedProjectionCount_gradient h3 e hc
  let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
  let w (x : M) := χ (S.position x,(S.tangentPlane x).val)
  let B := Metric.closedBall (0:ℂ) 1
  let q (x : M) := (S.position x,S.tangentPlane x)
  have hq : Measurable q := (S.proper.continuous.prodMk S.continuous_tangentPlane).measurable
  have hw (m : M) : w m ∈ Icc (0:ℝ) 1 := hc.2.2.2.2.1 _
  have hnn (y : ℂ) : 0 ≤ f y := tsum_nonneg fun m ↦ (hw m.val).1
  have hJ : J = ∫⁻ y in B, ENNReal.ofReal (f y) :=
    ofReal_integral_eq_lintegral_ofReal
      (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (ae_of_all _ hnn)
  refine ⟨hnn,?_,?_⟩
  · exact (S.weightedProjectionCount_setIntegral_le h3 e hc measurableSet_closedBall
      Subset.rfl).trans (measure_mono inter_subset_left)
  · intro ε hε hδ
    let U := projectionUnitCore P ε
    have hu := (isOpen_projectionUnitCore P ε).measurableSet
    obtain ⟨_,hδρ,_,_,_,_,_,_,hρ,_⟩ := (show IsProjectionCutoff P.starProjection ρ δ C χ from hc)
    have ha : 0 < 1-ε := sub_pos.mpr ((hδ.trans hδρ).trans_lt (hρ.trans_lt (by norm_num)))
    have hclose (m : M) (hm : m ∈ q ⁻¹' U) :
        ‖(S.tangentPlane m).val - P.starProjection‖ ≤ 1 - (1-ε) := by
      rw [sub_sub_cancel]
      exact hm.2.le
    rw [S.varifold_apply hu,hJ,← lintegral_indicator measurableSet_closedBall]
    refine (S.area_le_projected_fiber_card_of_close P e (hq hu) ha hclose).trans ?_
    refine lintegral_mono fun y ↦ ?_
    have hin (m : M) (hm : m ∈ q ⁻¹' U) : ‖p m‖ < 1 := by
      unfold p
      rw [e.norm_map]
      exact (P.norm_orthogonalProjectionOnto_apply_le _).trans_lt hm.1
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      refine card_le_ofReal_sum_fiber (hfin y) (w := w) (fun m ↦ (hw m).1) ?_ ?_
      · intro m hm
        exact ⟨⟨hm.1.1.le.trans (by norm_num),hm.1.2.le.trans (hδ.trans hc.2.1)⟩,hm.2⟩
      · intro m hm
        exact (hc.2.2.2.2.2.2.1 (S.position m,(S.tangentPlane m).val)
          (hm.1.1.trans (by norm_num))
          (hm.1.2.trans_le hδ)).self_of_nhds
    · have hem : {m ∈ q ⁻¹' U | p m = y} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro m hm
        have hle : ‖y‖ < 1 := hm.2 ▸ hin m hm.1
        exact hy (by simpa [B] using hle.le)
      change (ENat.card ↥{m ∈ q ⁻¹' U | p m = y} : ℝ≥0∞) ≤ _
      rw [hem]
      simp

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
