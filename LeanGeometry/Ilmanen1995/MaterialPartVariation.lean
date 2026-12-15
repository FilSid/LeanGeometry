module

public import LeanGeometry.Ilmanen1995.LabeledMaterialCuts
public import LeanGeometry.Ilmanen1995.OpenMaterialVariation
import all LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import Mathlib.Tactic.NormNum

/-! # Compactly supported tests on the interior of a material part -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal NNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E} {p : E}
    {a r b s : ℝ} {m : ℕ} {D : Set M}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem abs_product_part (X : ProperImmersedSurfaceSlice M E) (R : ℝ)
    (U : Set M) {f g : M → E} (hf : Continuous f) (hg : Continuous g) :
    |∫ x in U ∩ X.preimageBall R, ⟪f x,g x⟫_ℝ ∂X.area| ≤
      Real.sqrt (∫ x in X.preimageBall R, ‖f x‖ ^ 2 ∂X.area) *
        Real.sqrt (∫ x in X.preimageBall R, ‖g x‖ ^ 2 ∂X.area) := by
  let ν := X.area.restrict (X.preimageBall R)
  have hF : MemLp f 2 ν := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    (X.integrableOn_ball R (hf.norm.pow 2))
  have hG : MemLp g 2 ν := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
    (X.integrableOn_ball R (hg.norm.pow 2))
  have hc : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq hc (by simpa using hF) (by simpa using hG)
  have hi : IntegrableOn (fun x ↦ ‖f x‖ * ‖g x‖) (X.preimageBall R) X.area :=
    X.integrableOn_ball R (hf.norm.mul hg.norm)
  have hu : U ∩ X.preimageBall R ⊆ X.preimageBall R := inter_subset_right
  have hb := norm_integral_le_of_norm_le (f := fun x ↦ ⟪f x,g x⟫_ℝ)
    (hi.mono_set hu) (.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))
  rw [Real.norm_eq_abs] at hb
  refine hb.trans ((setIntegral_mono_set hi
    (.of_forall fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Eventually.of_forall hu)).trans ?_)
  simpa only [Real.sqrt_eq_rpow,Real.rpow_two] using hcs

omit [FiniteDimensional ℝ E] in
private theorem localize_part {X : ProperImmersedSurfaceSlice M E} {Y : E → E}
    {B : Set E} (hB : MeasurableSet B) (h : tsupport Y ⊆ B) {f : M → ℝ}
    (hz : ∀ x, X.position x ∉ tsupport Y → f x = 0) (U : Set M) :
    (∫ x in U ∩ X.position ⁻¹' B, f x ∂X.area) = ∫ x in U, f x ∂X.area := by
  rw [inter_comm,← Measure.restrict_restrict (X.proper.continuous.measurable hB)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hz x (fun ht ↦ hx (h ht))

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

private theorem variation_part (hD : IsClosed D) (ho : IsOpen (D ∩ S.position ⁻¹' Metric.ball p a))
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y)
    (hs : tsupport Y ⊆ Metric.ball p a) :
    surfaceVarifoldFirstVariation (S.partVarifold D) Y =
      -(∫ x in D, ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ ∂S.area) := by
  have hK : IsCompact ((D ∩ S.position ⁻¹' Metric.ball p a) ∩ S.position ⁻¹' tsupport Y) := by
    rw [inter_assoc,inter_eq_self_of_subset_right (preimage_mono hs)]
    exact (S.proper.isCompact_preimage hc).inter_left hD
  have hv := firstVariation_on_open ho hY hK
  have h1 := localize_part (X := S) Metric.isOpen_ball.measurableSet hs
    (f := fun x ↦ surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x))
    (fun _ hx ↦ surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport hx) D
  have h2 := localize_part (X := S) Metric.isOpen_ball.measurableSet hs
    (f := fun x ↦ ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ)
    (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_right]) D
  rw [h1,h2] at hv
  exact (integral_map
    (S.proper.continuous.measurable.prodMk S.continuous_tangentPlane.measurable).aemeasurable
    (continuous_surfaceVarifoldDivergence hY).aestronglyMeasurable).trans hv

private theorem abs_part_variation
    (hD : IsClosed D) (ho : IsOpen (D ∩ S.position ⁻¹' Metric.ball p a))
    {Y : E → E} (hY : ContDiff ℝ 1 Y)
    (hs : tsupport Y ⊆ Metric.ball p a)
    {R : ℝ} (hYS : tsupport Y ⊆ Metric.ball 0 R) (τ : ℝ) :
    |surfaceVarifoldFirstVariation (S.partVarifold D) Y -
      (2 * τ)⁻¹ * (∫ q, surfaceVarifoldDriftTest Y q ∂S.partVarifold D)| ≤
      Real.sqrt (S.defectEnergy τ R) *
        Real.sqrt (∫ y, ‖Y y‖ ^ 2 ∂surfaceVarifoldMass S.varifold) := by
  let Z : M → E := Y ∘ S.position
  let c : ℝ := (2 * τ)⁻¹
  have hZ : Continuous Z := hY.continuous.comp S.proper.continuous
  have hYc : HasCompactSupport Y := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    (isClosed_tsupport Y) (hYS.trans Metric.ball_subset_closedBall)
  have hQ := abs_product_part S R D (S.continuous_residual τ) hZ
  have hgraph : Continuous (fun x ↦ (S.position x, S.tangentPlane x)) :=
    S.proper.continuous.prodMk S.continuous_tangentPlane
  have hd : (∫ q, surfaceVarifoldDriftTest Y q ∂S.partVarifold D) =
      ∫ x in D, ⟪S.normalPosition x, Z x⟫_ℝ ∂S.area :=
    integral_map hgraph.measurable.aemeasurable
      (continuous_surfaceVarifoldDriftTest hY.continuous).aestronglyMeasurable
  have hn : (∫ y, ‖Y y‖ ^ 2 ∂surfaceVarifoldMass S.varifold) =
      ∫ x in S.preimageBall R, ‖Z x‖ ^ 2 ∂S.area := by
    rw [S.surfaceVarifoldMass_eq]
    have hYn : Continuous (fun y ↦ ‖Y y‖ ^ 2) := hY.continuous.norm.pow 2
    rw [integral_map S.proper.continuous.measurable.aemeasurable hYn.aestronglyMeasurable]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : Y (S.position x) = 0 :=
      notMem_support.mp (fun h ↦ hx (hYS (subset_tsupport Y h)))
    simp [Z, hz]
  have hP : (∫ x in D ∩ S.preimageBall R, ⟪S.residual τ x, Z x⟫_ℝ ∂S.area) =
      (∫ x in D, ⟪S.meanCurvature x, Z x⟫_ℝ ∂S.area) +
        c * (∫ x in D, ⟪S.normalPosition x, Z x⟫_ℝ ∂S.area) := by
    have hH := (S.integrableOn_ball R (S.continuous_meanCurvature.inner hZ)).mono_set
      (inter_subset_right (s := D))
    have hN := (S.integrableOn_ball R (S.continuous_normalPosition.inner hZ)).mono_set
      (inter_subset_right (s := D))
    simp_rw [residual, inner_add_left, real_inner_smul_left]
    rw [integral_add hH (hN.const_mul c), integral_const_mul]
    simp only [Z, Function.comp_apply]
    have hh (f : M → E) := localize_part (X := S) Metric.isOpen_ball.measurableSet hYS
      (f := fun x ↦ ⟪f x,Y (S.position x)⟫_ℝ)
      (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_right]) D
    rw [preimageBall,hh,hh]
  rw [variation_part hD ho hY hYc hs, hd, hn]
  change |-(∫ x in D, ⟪S.meanCurvature x, Z x⟫_ℝ ∂S.area) -
      c * (∫ x in D, ⟪S.normalPosition x, Z x⟫_ℝ ∂S.area)| ≤ _
  rw [sub_eq_add_neg, ← neg_add, abs_neg, ← hP]
  exact hQ

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
