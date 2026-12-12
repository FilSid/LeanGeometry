module

public import LeanGeometry.GMT.QValued.DLSSliceIdentity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # One exceptional set for all tangential tests

A smooth test and its derivative restricted to a closed ball form an
element of a second countable space of continuous maps. A countable
dense family therefore suffices to choose the good radii.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace ENNReal

variable {m : ℕ} {x : Source m} {r R : ℝ}
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

variable [NeZero m]

/-- L² restrictions of scalar functions to almost every sphere. -/
theorem dls_memLp_sphere {u : Source m → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball x R))) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), MemLp (dlsSphereSlice x r u) 2 σ := by
  let : IsFiniteMeasure (volume.restrict (ball x R)) := isFiniteMeasure_restrict.mpr
    measure_ball_lt_top.ne
  filter_upwards [(dls_integrable_spheres (hu.integrable (by norm_num))).1,
    (dls_integrable_spheres hu.integrable_sq).1] with r hr hr'
  exact (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hr'

/-- L² restrictions of vector fields to almost every sphere. -/
theorem dls_memLp_sphere_vector {n : ℕ} {G : Source m → Source n}
    (hG : MemLp G 2 (volume.restrict (ball x R))) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), MemLp (dlsSphereSlice x r G) 2 σ := by
  filter_upwards [ae_all_iff.mpr fun k => dls_memLp_sphere (hG.eval_piLp k)] with r hr
  exact MemLp.of_eval_piLp hr

local notation "J" => ℝ × (X →L[ℝ] ℝ)

omit [NeZero m] in
private theorem jet_integral_continuous {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    {u : S → ℝ} {G : S → X} {w : S → X} {b : S → ℝ} {y : S → K}
    (hu : Integrable u σ) (hg : Integrable G σ) (hw : Continuous w) (hb : Continuous b)
    (hy : Continuous y) :
    Continuous (fun A : C(K,J) => ∫ θ : S, ⟪G θ,w θ⟫ * (A (y θ)).1 +
      u θ * ((A (y θ)).2 (w θ) - b θ * (A (y θ)).1) ∂σ) := by
  obtain ⟨W,hW⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  refine continuous_iff_continuousAt.mpr fun A => ?_
  let C := ‖A‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  apply continuousAt_of_dominated
    (bound := fun θ => ‖G θ‖ * W * C + ‖u θ‖ * (C * W + B * C))
  · apply Eventually.of_forall
    intro F
    have hf := F.continuous.comp hy
    exact ((hg.aestronglyMeasurable.inner hw.aestronglyMeasurable).mul
      hf.fst.aestronglyMeasurable).add (hu.aestronglyMeasurable.mul
        ((hf.snd.clm_apply hw).sub (hb.mul hf.fst)).aestronglyMeasurable)
  · filter_upwards [(continuous_norm.continuousAt (x := A)).eventually
      (gt_mem_nhds (show ‖A‖ < C from lt_add_one _))] with F hF
    filter_upwards with θ
    have h₁ := (norm_fst_le _).trans ((F.norm_coe_le_norm (y θ)).trans hF.le)
    have h₂ := (norm_snd_le _).trans ((F.norm_coe_le_norm (y θ)).trans hF.le)
    have h₃ := hW θ (mem_univ θ)
    have h₄ := hB θ (mem_univ θ)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))) h₁ (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans h₃))
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact ((F (y θ)).2.le_opNorm _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) hC)
      · rw [norm_mul]
        exact mul_le_mul h₄ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₄)
  · exact ((hg.norm.mul_const W).mul_const C).add (hu.norm.mul_const _)
  · filter_upwards with θ
    have he : Continuous (fun F : C(K,J) => F (y θ)) := continuous_eval_const _
    exact ((continuous_const.mul he.fst).add (continuous_const.mul
      ((he.snd.clm_apply continuous_const).sub (continuous_const.mul he.fst)))).continuousAt


private def testJet (x : X) (R : ℝ) (φ : {g : X → ℝ // ContDiff ℝ ∞ g}) :
    C(↥(closedBall x R), J) :=
  ⟨fun y => (φ.val y, fderiv ℝ φ.val y),
    (φ.2.continuous.comp continuous_subtype_val).prodMk
      ((φ.2.continuous_fderiv (by simp)).comp continuous_subtype_val)⟩

/-- The exceptional set is independent of the smooth ambient test. -/
theorem dls_ae_slice_form_all {u : Source m → ℝ} {G : Source m → Source m}
    (hu : MemLp u 2 (volume.restrict (ball x R)))
    (hG : MemLp G 2 (volume.restrict (ball x R)))
    (hd : ∀ k, IsWeakPartial (ball x R) u (fun y => G y k) k) (j : Fin m) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ φ : X → ℝ, ContDiff ℝ ∞ φ →
      (∫ θ : S, dlsSliceForm x j u G φ (x + r • (θ:X)) ∂σ) = 0 := by
  let : IsFiniteMeasure (volume.restrict (ball x R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let T := Set.range (testJet x R)
  let : Nonempty T := ⟨⟨_,⟨⟨fun _ => 0,contDiff_const⟩,rfl⟩⟩⟩
  let d := denseSeq T
  choose ψ hψ using fun i : ℕ => (d i).property
  have h (i : ℕ) := dls_ae_slice_form (hu.integrable (by norm_num))
    (hG.integrable (by norm_num)) hd j (ψ i).property
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_memLp_sphere hu,
    dls_memLp_sphere_vector hG,ae_all_iff.mpr h] with r hr hu' hG' he φ hφ
  let y (θ : S) : ↥(closedBall x R) :=
    ⟨x + r • (θ:X), mem_closedBall.mpr ((dls_dist_polar x hr.1.le θ).trans_le hr.2.le)⟩
  have hy : Continuous y := (show Continuous (fun θ : S => x + r • (θ:X)) by
    fun_prop).subtype_mk _
  let w := fun θ => dlsSliceField x j (y θ).val
  let b := fun θ => ((m:ℝ)-1) * ((y θ).val-x) j
  have hw : Continuous w :=
    (dlsSliceField_smooth x j).continuous.comp (continuous_subtype_val.comp hy)
  have hb : Continuous b := continuous_const.mul
    ((EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp
      ((continuous_subtype_val.comp hy).sub continuous_const))
  let F := fun A : C(↥(closedBall x R),J) =>
    ∫ θ : S, ⟪G (y θ),w θ⟫ * (A (y θ)).1 +
      u (y θ) * ((A (y θ)).2 (w θ) - b θ * (A (y θ)).1) ∂σ
  have hc : Continuous F := jet_integral_continuous (hu'.integrable (by norm_num))
    (hG'.integrable (by norm_num)) hw hb hy
  let a : T := ⟨testJet x R ⟨φ,hφ⟩,⟨⟨φ,hφ⟩,rfl⟩⟩
  change F a.val = 0
  refine (denseRange_denseSeq T).induction_on (p := fun z => F z.val = 0) a
    (isClosed_eq (hc.comp continuous_subtype_val) continuous_const) ?_
  intro i
  change F (d i).val = 0
  rw [← hψ i]
  exact he i

end LeanGeometry.QValued
