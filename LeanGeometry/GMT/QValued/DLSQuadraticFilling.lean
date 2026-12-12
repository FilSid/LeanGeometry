module

public import LeanGeometry.GMT.QValued.DLSInterpolation
import LeanGeometry.GMT.QValued.DLSJoin
import TauCeti.Analysis.Sobolev.Leibniz
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratically damped radial extension

The angular derivative divided by the radius is integrable even on a
two-dimensional disk. Multiplication by the squared radius then produces
an L² derivative in every dimension m ≥ 2.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m : ℕ}
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
open TopologicalSpace
attribute [local instance] matchingMetric
variable {n N Q : ℕ} {a R : ℝ}
local notation "Y" => Source N
local notation "Z" => Sym (Source n) Q
open TauCeti
open scoped NNReal RealInnerProductSpace
variable [NeZero m]
local notation "U" => (Opens.mk (ball (0:X) 1) isOpen_ball)
local notation "μ" => volume.restrict (ball (0:X) 1)

theorem IsSphereSobolevBound.radial_one (hm : 2 ≤ m)
    {u : S → Z} {b : Fin m → S → ℝ} (hb : IsSphereSobolevBound 2 u b) :
    IsSobolevBound (ball (0:X) 1) 1 (u ∘ dlsDirection 0)
      (fun j y => ‖y‖⁻¹ * b j (dlsDirection 0 y)) := by
  have h := IsDLSShell.ball (0:X) (R:=1) one_pos
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi {g : S → ℝ} (hg : MemLp g 2 σ) :
      MemLp (fun y : X => ‖y‖⁻¹ * g (dlsDirection 0 y)) 1 μ := by
    have hw : IntegrableOn (fun t : ℝ => t^(m-1) * t⁻¹) (Ioo (0:ℝ) 1) := by
      refine (((show Continuous fun t : ℝ => t^(m-2) by fun_prop).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self).congr_fun (fun t ht => ?_) measurableSet_Ioo
      have ht0 := ht.1
      rw [show t^(m-1) = t^(m-2)*t by rw [← pow_succ,show m-2+1 = m-1 by omega]]
      field_simp
    rw [memLp_one_iff_integrable]
    simpa only [dist_zero_right] using! h.integrable_product (w := fun t => t⁻¹) hw
      (hg.integrable one_le_two)
  constructor
  · intro j
    refine ⟨hi (hb.1 j).1, ?_⟩
    filter_upwards [ae_restrict_of_ae (dls_ae_direction 0 (hb.1 j).2)] with y hy
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hy
  intro T
  obtain ⟨hu,hd⟩ := hb.2 T
  refine ⟨memLp_one_iff_integrable.mpr ((h.memLp_lift hu).integrable one_le_two),fun j => ?_⟩
  obtain ⟨g,hg,hw,hg'⟩ := hd j
  refine ⟨_,hi hg,?_,?_⟩
  · simpa only [dist_zero_right] using! hw.radial hm h (hu.integrable one_le_two)
      (hg.integrable one_le_two)
  filter_upwards [ae_restrict_of_ae (dls_ae_direction 0 hg')] with y hy
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (norm_nonneg _))

omit [NeZero m] in
private theorem norm_sq_gradient (j : Fin m) (x : X) (hx : x ∈ ball (0:X) 1) :
    ‖fderiv ℝ (fun y : X => ‖y‖^2) x (EuclideanSpace.single j 1)‖ ≤ 2 := by
  rw [fderiv_norm_sq_apply,smul_apply,innerSL_apply_apply,two_smul]
  have he : ‖⟪x,EuclideanSpace.single j 1⟫‖ ≤ (1:ℝ) := by
    apply (norm_inner_le_norm _ _).trans
    simpa using (show ‖x‖ ≤ 1 by simpa [mem_ball] using (mem_ball.mp hx).le)
  exact (norm_add_le _ _).trans (by linarith)

omit [NeZero m] in
private theorem quadratic_bound (j : Fin m) (x : X) (hx : x ∈ ball (0:X) 1)
    {G v : Y} {b M : ℝ} (hb : 0 ≤ b) (hG : ‖G‖ ≤ ‖x‖⁻¹ * b) (hv : ‖v‖ ≤ M) :
    ‖‖x‖^2 • G + fderiv ℝ (fun y : X => ‖y‖^2) x (EuclideanSpace.single j 1) • v‖ ≤
    b + 2 * M := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    have h₁ : ‖x‖ ≤ 1 := by simpa using (mem_ball.mp hx).le
    refine (mul_le_mul_of_nonneg_left hG (sq_nonneg _)).trans ?_
    by_cases h : x = 0
    · simpa [h] using hb
    rw [← mul_assoc,sq,mul_assoc ‖x‖ ‖x‖ ‖x‖⁻¹,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),mul_one]
    exact mul_le_of_le_one_left hb h₁
  rw [norm_smul]
  exact mul_le_mul (norm_sq_gradient j x hx) hv (norm_nonneg _) (by norm_num)

/-- The damped Euclidean extension before retraction. -/
@[expose] def dlsQuadraticFill (ξ : Z → Y) (T : Z) (g : S → Z) (x : X) : Y :=
  ξ T + ‖x‖^2 • (ξ (g (dlsDirection 0 x)) - ξ T)

theorem dls_quadratic_gradient (hm : 2 ≤ m) {ξ : Z → Y} (hξ : LipschitzWith 1 ξ)
    (T : Z) {g : S → Z} {b : Fin m → S → ℝ} (hb : IsSphereSobolevBound 2 g b) :
    ∃ G, DLSVectorGradient U 2 (dlsQuadraticFill ξ T g) G ∧
      ∀ j, ∀ᵐ x ∂μ, ‖G j x‖ ≤ b j (dlsDirection 0 x) + 2 * matchingDist (g (dlsDirection 0 x)) T := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h := IsDLSShell.ball (0:X) (R:=1) one_pos
  have h₁ := hb.radial_one hm
  obtain ⟨H,hH⟩ := h₁.vectorGradient (Ω := U) isBounded_ball le_rfl hξ
  let u : X → Y := ξ ∘ (g ∘ dlsDirection 0)
  let v (x : X) := u x - ξ T
  let M (x : X) := matchingDist (g (dlsDirection 0 x)) T
  let A (x : X) := ‖x‖^2
  have hA : ContDiff ℝ ∞ A := contDiff_norm_sq ℝ
  have hM : MemLp M 2 μ := h.memLp_lift (hb.2 T).1
  have hv (x : X) : ‖v x‖ ≤ M x := by
    unfold v u M
    rw [← dist_eq_norm]
    simpa using! hξ.dist_le_mul (g (dlsDirection 0 x)) T
  have hv' : AEStronglyMeasurable v μ := hH.1.aestronglyMeasurable.sub aestronglyMeasurable_const
  let G (j : Fin m) (x : X) := A x • H j x +
    fderiv ℝ A x (EuclideanSpace.single j 1) • v x
  have he (j : Fin m) : ∀ᵐ x ∂μ, ‖G j x‖ ≤ b j (dlsDirection 0 x) + 2 * M x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (dls_ae_direction 0 (hb.1 j).2),
      h₁.vectorGradient_le (Ω := U) isBounded_ball le_rfl hξ hH j] with x hx hp hx'
    exact quadratic_bound j x hx hp hx' (hv x)
  refine ⟨G,⟨?_,fun j => ⟨?_,?_⟩⟩,he⟩
  · have hAv : MemLp (fun x => A x • v x) 2 μ := by
      refine hM.mono' (hA.continuous.aestronglyMeasurable.smul hv') ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
      have hx' : ‖x‖ ≤ 1 := by simpa using (mem_ball.mp hx).le
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg x) hx')).trans (hv x)
    exact (memLp_const (ξ T)).add hAv
  · refine ((h.memLp_lift (hb.1 j).1).add (hM.const_mul 2)).mono' ?_ (he j)
    exact (hA.continuous.aestronglyMeasurable.smul (hH.2 j).1.aestronglyMeasurable).add
      (((hA.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.smul hv')
  · have hw : HasWeakLineDerivOn volume U (fun _ => ξ T) (fun _ => 0)
        (EuclideanSpace.single j 1) := hasWeakLineDerivOn_const _
    refine (hw.add (((hH.2 j).2.sub hw).contDiff_smul hA)).congr_ae_deriv (.of_forall fun x => ?_)
    simp only [Pi.add_apply,Pi.sub_apply,sub_zero,zero_add]
    rfl

end LeanGeometry.QValued
