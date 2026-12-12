module

public import LeanGeometry.GMT.QValued.DLSVariationRadialData
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-! # Radial scalar tests for DLS Proposition 3.2 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {φ : ℝ → ℝ} {x : Source m} {R : ℝ}

private theorem near_center (x : Source m) (h0 : ∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) :
    (fun y => φ (dist y x)) =ᶠ[𝓝 x] fun _ => φ 0 := by
  have ht : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) := by
    simpa using ((continuous_id.dist continuous_const : Continuous
      (fun y => dist y x)).tendsto x)
  exact ht.eventually h0

theorem dls_contDiff_radial {k : WithTop ℕ∞} (x : Source m) (hφ : ContDiff ℝ k φ)
    (h0 : ∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) : ContDiff ℝ k (fun y => φ (dist y x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases h : y = x
  · subst y
    exact contDiffAt_const.congr_of_eventuallyEq (near_center x h0)
  simp only [dist_eq_norm]
  exact hφ.contDiffAt.comp y
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr h))

private theorem hasFDerivAt_dist (x y : Source m) (h : y ≠ x) :
    HasFDerivAt (fun z => dist z x) (innerSL ℝ (dlsRadialUnit x y)) y := by
  have hne := (norm_pos_iff.mpr (sub_ne_zero.mpr h)).ne'
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq.sqrt
    (pow_ne_zero 2 hne)
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _)] at hd
  simp only [dist_eq_norm]
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [dlsRadialUnit,innerSL_apply_apply,real_inner_smul_left,smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,two_smul]
  field_simp
  ring

theorem dls_fderiv_radial (x y v : Source m) (hφ : ContDiff ℝ 1 φ)
    (h0 : ∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) :
    fderiv ℝ (fun z => φ (dist z x)) y v =
      deriv φ (dist y x) * ⟪dlsRadialUnit x y,v⟫ := by
  by_cases h : y = x
  · subst y
    rw [((hasFDerivAt_const (𝕜 := ℝ) (φ 0) x).congr_of_eventuallyEq
      (near_center x h0)).fderiv]
    simp [dlsRadialUnit]
  exact DFunLike.congr_fun (((hφ.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt
    y (hasFDerivAt_dist x y h)).fderiv) v

theorem dls_hasCompactSupport_radial (x : Source m) (h1 : ∀ t, R ≤ t → φ t = 0) :
    HasCompactSupport (fun y => φ (dist y x)) :=
  HasCompactSupport.intro (isCompact_closedBall x R) fun _ hy =>
    h1 _ (not_le.mp (mt mem_closedBall.mpr hy)).le

/-- Polar contraction of a radial test with the sheet derivative. -/
theorem dls_radial_inner_sum (v : Source m) (A : Source m →L[ℝ] Source n)
    (u : Source n) :
    ∑ j, ⟪v,EuclideanSpace.single j 1⟫ * ⟪A (EuclideanSpace.single j 1), u⟫ =
      ⟪A v,u⟫ := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have he : ∑ j, ⟪v,EuclideanSpace.single j 1⟫ • EuclideanSpace.single j 1 = v := by
    simpa only [real_inner_comm _ v,e,EuclideanSpace.basisFun_apply] using e.sum_repr' v
  have hh := congrArg (fun z => ⟪A z,u⟫) he
  simpa only [map_sum,sum_inner,map_smul,real_inner_smul_left] using hh

end LeanGeometry.QValued
