module

public import LeanGeometry.GMT.QValued.DLSCylinderAverage
import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.DLSChartMean
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Sobolev regularity of the base of a cylindrical map

Testing against the product of a base test function and the smooth axial
weight shows that the weak partials of the average are the averages of
the weak partials. Apply this identity to every distance probe.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {U : Opens (Source m)}
local notation "X" => Source m
local notation "Y" => Source (m+1)
local notation "Z" => Sym (Source n) Q
local notation "μ" => volume.restrict (U : Set X)
local notation "ν" => volume.restrict (Ioo (0:ℝ) 1)
local notation "P" => ℝ × X
local notation "C" => (dlsCylCons (m:=m))
local notation "V" => dlsCylinder 0 1 U
local notation "λV" => volume.restrict (dlsCylinder 0 1 U : Set Y)
variable {v w : Source (m+1) → ℝ} {j : Fin m} {φ : Source m → ℝ}

private def axialTest (φ : X → ℝ) (y : Y) : ℝ :=
  dlsCylWeight ((C).symm y).1 * φ ((C).symm y).2

private theorem axialTest_valid (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (U : Set X)) :
    ContDiff ℝ ∞ (axialTest φ) ∧ HasCompactSupport (axialTest φ) ∧
      tsupport (axialTest φ) ⊆ (V : Set Y) := by
  have hi : IsCompact (C '' (tsupport dlsCylWeight ×ˢ tsupport φ)) :=
    (dlsCylWeight_compact.isCompact.prod hk.isCompact).image (C).continuous
  have hsub : tsupport (axialTest φ) ⊆ C '' (tsupport dlsCylWeight ×ˢ tsupport φ) := by
    apply closure_minimal _ hi.isClosed
    intro y hy
    have he := mul_ne_zero_iff.mp (show axialTest φ y ≠ 0 from hy)
    exact ⟨(C).symm y,⟨subset_tsupport _ he.1,subset_tsupport _ he.2⟩,(C).apply_symm_apply _⟩
  refine ⟨?_,hi.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (image_mono (prod_mono dlsCylWeight_support hs))⟩
  exact (dlsCylWeight_smooth.comp (contDiff_fst.comp (C).symm.contDiff)).mul
    (hφ.comp (contDiff_snd.comp (C).symm.contDiff))

private theorem axialTest_deriv (hφ : ContDiff ℝ ∞ φ) (hs : ContDiff ℝ ∞ (axialTest φ))
    (j : Fin m) (t : ℝ) (x : X) :
    fderiv ℝ (axialTest φ) (C (t,x)) (EuclideanSpace.single j.succ 1) =
      dlsCylWeight t * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
  let p (y : X) := C (t,y)
  have he : axialTest φ ∘ p = fun y => dlsCylWeight t * φ y := by
    funext y
    simp [p,axialTest]
  have hd := (hs.differentiable (by simp) (p x)).hasFDerivAt.comp x
    ((C).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have hd' := ((hφ.differentiable (by simp) x).hasFDerivAt).const_mul (dlsCylWeight t)
  have he' := hd.unique (he.symm ▸ hd' : HasFDerivAt (axialTest φ ∘ p) _ x)
  rw [← dlsCylCons_transverse]
  exact DFunLike.congr_fun he' _

private theorem average_integral (hv : MemLp v 2 λV) {ψ : Y → ℝ}
    (he : ∀ (t : ℝ) (x : X), ψ (C (t,x)) = dlsCylWeight t * φ x)
    (hφ : MemLp φ 2 μ) :
    (∫ y in (V : Set Y), v y * ψ y) = ∫ x in (U : Set X), dlsCylAverage v x * φ x := by
  rw [← dlsCylCons_mp.integral_comp dlsCylCons_emb]
  have hi := (dlsCylAverage_product hv).integrable_mul (hφ.comp_snd ν)
  have h : (fun p : P => v (C p) * ψ (C p)) =
      (fun p => v (C p) * dlsCylWeight p.1 * φ p.2) := by
    funext ⟨t,x⟩
    simp [he,mul_assoc]
  simp only [Pi.mul_def] at hi
  rw [h, integral_prod_symm _ hi]
  simp only [dlsCylAverage,integral_mul_const]

theorem IsWeakPartial.cylAverage (hv : MemLp v 2 λV) (hw : MemLp w 2 λV)
    (h : IsWeakPartial V v w j.succ) :
    IsWeakPartial U (dlsCylAverage v) (dlsCylAverage w) j := by
  intro φ hφ hk hs
  obtain ⟨h₁,h₂,h₃⟩ := axialTest_valid hφ hk hs
  have h₄ := h _ h₁ h₂ h₃
  have h₅ (t : ℝ) (x : X) : axialTest φ (C (t,x)) = dlsCylWeight t * φ x :=
    by simp [axialTest]
  rw [average_integral hw h₅ (hφ.continuous.memLp_of_hasCompactSupport hk),
    average_integral hv (ψ:=fun y => fderiv ℝ (axialTest φ) y (EuclideanSpace.single j.succ 1))
      (axialTest_deriv hφ h₁ j)
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hk.fderiv_apply ℝ _))] at h₄
  exact h₄

/-- The base of a Sobolev cylindrical map is itself Sobolev. -/
theorem MemMetricSobolev.of_cylLift {f : X → Z} (hU : IsBounded (U : Set X))
    (h : MemMetricSobolev V 2 (dlsCylLift f)) : MemMetricSobolev U 2 f := by
  obtain ⟨_,_,B,hB⟩ := h
  have h₁ (j : Fin m) := (hB.1 j.succ).1
  suffices IsSobolevBound U 2 f (fun j => dlsCylAverage (B j.succ)) from this.memMetric one_le_two
  constructor
  · intro j
    refine ⟨dlsCylAverage_memLp hU (h₁ j),?_⟩
    have hv := dlsCylAverage_le hU (v:=fun _ => 0) MemLp.zero (h₁ j)
      ((hB.1 j.succ).2.mono fun _ hy => abs_zero.trans_le hy)
    exact hv.mono (fun _ hy => (abs_nonneg _).trans hy)
  intro T
  let u (x : X) := matchingDist (f x) T
  have hu : MemLp (dlsCylLift u) 2 λV := (hB.2 T).1
  have h₂ := dlsCylAverage_memLp hU hu
  rw [dlsCylAverage_lift] at h₂
  refine ⟨h₂,fun j => ?_⟩
  obtain ⟨w,hw,hw',hw''⟩ := (hB.2 T).2 j.succ
  have hd := hw'.cylAverage hu hw
  rw [dlsCylAverage_lift] at hd
  exact ⟨_,dlsCylAverage_memLp hU hw,hd,dlsCylAverage_le hU hw (h₁ j) hw''⟩

end LeanGeometry.QValued
