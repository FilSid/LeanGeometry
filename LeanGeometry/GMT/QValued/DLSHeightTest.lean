module

public import LeanGeometry.GMT.QValued.DLSHeightWeak
public import LeanGeometry.GMT.QValued.DLSFlux
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Testing the squared norm with a radial vector field

This gives the weak radial identity behind DLS (3.46), without
differentiating a representative on individual rays.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
  {x : Source m} {r R : ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
open scoped ENNReal
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

private theorem height_partial_test (hb : IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    {ψ : Source m → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (Ω : Set X)) (j : Fin m) :
    let g := fun y => (2 * ∑ i, ⟪L y i (e j), a y i⟫) * ψ y +
      matchingDist (f y) (Sym.replicate Q 0) ^ 2 * fderiv ℝ ψ y (e j)
    Integrable g μΩ ∧ (∫ y, g y ∂μΩ) = 0 := by
  intro g
  have hi : Integrable (fun y => ∑ i, ⟪L y i (e j), a y i⟫) μΩ := by
    refine integrableOn_dls_sheet_sum hb hf hd (fun _ u A => ⟪A (e j),u⟫) ?_
    intro u A hu hA
    exact dls_integrable_inner (hA.continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ (Source n) (e j))) hu
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hψ.continuous
  have ha := (hi.const_mul (2:ℝ)).mul_bdd hψ.continuous.aestronglyMeasurable
    (Eventually.of_forall hC)
  have hψ' := hψ.continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hψ'
  have hk := (hf.probe_memLp (Sym.replicate Q 0)).integrable_sq.mul_bdd
    (hψ'.clm_apply (continuous_const (y := e j))).aestronglyMeasurable
    (Eventually.of_forall fun y => ((fderiv ℝ ψ y).le_opNorm (e j)).trans
      (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)))
  refine ⟨ha.add hk,?_⟩
  unfold g
  rw [integral_add ha hk,dls_weak_partial_norm_sq hb hf hd j ψ hψ hc hs,neg_add_cancel]

private def heightTest (x : Source m) (φ : ℝ → ℝ) (j : Fin m) :=
  (fun y => ⟪y-x,e j⟫) * (fun y => φ (dist y x))

private theorem dls_scaled_unit (x y : X) :
    dist y x • dlsRadialUnit x y = y - x := by
  rw [dist_eq_norm,dlsRadialUnit]
  by_cases h : y - x = 0
  · simp [h]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

private theorem height_trace (x y : X) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (h0 : ∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) :
    ∑ j, fderiv ℝ (heightTest x φ j) y (e j) =
      m * φ (dist y x) + deriv φ (dist y x) * dist y x := by
  have he (j : Fin m) :
      fderiv ℝ (heightTest x φ j) y (e j) =
        φ (dist y x) + deriv φ (dist y x) * (⟪y-x,e j⟫ * ⟪dlsRadialUnit x y,e j⟫) := by
    have h : HasFDerivAt (fun z => ⟪z-x,e j⟫) (innerSL ℝ (e j)) y := by
      simpa only [Function.comp_def, innerSL_apply_apply,real_inner_comm (e j),id_eq,
        ContinuousLinearMap.comp_id] using (innerSL ℝ (e j)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub_const x)
    rw [heightTest,fderiv_mul h.differentiableAt
      ((dls_contDiff_radial x hφ h0).differentiable one_ne_zero y),h.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,dls_fderiv_radial _ _ _ hφ h0,
      innerSL_apply_apply,real_inner_self_eq_norm_sq]
    simp
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  have hh := dls_radial_inner_sum (y-x) (ContinuousLinearMap.id ℝ X) (dlsRadialUnit x y)
  simp only [ContinuousLinearMap.id_apply,real_inner_comm (dlsRadialUnit x y) _] at hh
  rw [hh]
  have hnorm : ⟪dlsRadialUnit x y,y-x⟫ = dist y x := by
    rw [dlsRadialUnit,real_inner_smul_left,real_inner_self_eq_norm_sq,dist_eq_norm,sq]
    by_cases h : ‖y - x‖ = 0
    · simp [h]
    exact inv_mul_cancel_left₀ h _
  rw [hnorm]

private theorem height_pairing (x y : X) (φ : ℝ → ℝ) (u : Fin Q → Source n)
    (M : Fin Q → Source m →L[ℝ] Source n) :
    (∑ j, (2 * ∑ i, ⟪M i (e j), u i⟫) * heightTest x φ j y) =
      2 * (dist y x * dlsNormalPairing x y u M) * φ (dist y x) := by
  simp only [heightTest,Pi.mul_apply,← mul_assoc,← Finset.sum_mul]
  congr 1
  simp only [mul_assoc,← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,dlsNormalPairing,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← real_inner_smul_left,← map_smul,dls_scaled_unit,← dls_radial_inner_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem height_weak_identity (hb : IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hx : closedBall x R ⊆ (Ω : Set X)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) (h1 : ∀ t, R ≤ t → φ t = 0) :
    (∫ y, (m * matchingDist (f y) (Sym.replicate Q 0) ^ 2 +
        2 * (dist y x * dlsNormalPairing x y (a y) (L y))) * φ (dist y x) +
        deriv φ (dist y x) * (dist y x * matchingDist (f y) (Sym.replicate Q 0) ^ 2)
        ∂μΩ) = 0 := by
  let g (j : Fin m) (y : X) :=
    (2 * ∑ i, ⟪L y i (e j),a y i⟫) * heightTest x φ j y +
      matchingDist (f y) (Sym.replicate Q 0) ^ 2 * fderiv ℝ (heightTest x φ j) y (e j)
  have h (j : Fin m) : Integrable (g j) μΩ ∧ (∫ y, g j y ∂μΩ) = 0 := by
    have hs : tsupport (heightTest x φ j) ⊆ closedBall x R := by
      apply closure_minimal _ isClosed_closedBall
      intro y hy
      by_contra h
      exact hy (by simp [heightTest,h1 _ (not_le.mp (mt mem_closedBall.mpr h)).le])
    apply height_partial_test hb hf hd (ψ := heightTest x φ j) _
      ((isCompact_closedBall x R).of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hx)
    exact (show ContDiff ℝ ∞ (fun y => ⟪y-x,e j⟫) from
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const).mul
      (dls_contDiff_radial x hφ h0)
  have he : (∫ y, ∑ j, g j y ∂μΩ) = 0 := by
    rw [integral_finsetSum _ (fun j _ => (h j).1)]
    exact Finset.sum_eq_zero fun j _ => (h j).2
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) he
  dsimp only [g]
  rw [Finset.sum_add_distrib,height_pairing,← Finset.mul_sum,
    height_trace x y (hφ.of_le (by simp)) h0]
  ring

/-- Weak radial height identity before using (3.7). -/
theorem dls_ae_height_identity [NeZero m] (hb : IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hx : ball x R ⊆ (Ω : Set X)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      r * dlsHeight f x r = m * (∫ y in ball x r, matchingDist (f y) (Sym.replicate Q 0) ^ 2) +
        2 * ∫ y in ball x r, dist y x * dlsNormalPairing x y (a y) (L y) := by
  apply dls_ae_radii
  intro t ht ht'
  have hsub := (ball_subset_ball ht'.le).trans hx
  have he : IntegrableOn (fun y => matchingDist (f y) (Sym.replicate Q 0) ^ 2) (ball x t) :=
    ((hf.mono hsub).probe_memLp _).integrable_sq
  have hk := dls_integrable_dist_mul
    ((integrableOn_dlsNormalPairing hb hf hd x).mono_set hsub)
  have h := dls_radial_testing Ω.isOpen.measurableSet ht hsub
    ((he.const_mul (m:ℝ)).add (hk.const_mul 2)) (dls_integrable_dist_mul he)
    (fun _ hφ h0 h1 => height_weak_identity hb hf hd
      ((closedBall_subset_ball ht').trans hx) hφ h0 h1)
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with r hr hr'
  have hs := ball_subset_ball (x := x) hr'.2.le
  simp only [Pi.add_apply] at hr
  rw [integral_add ((he.mono_set hs).const_mul _) ((hk.mono_set hs).const_mul _),
    integral_const_mul,integral_const_mul,dls_surface_dist_mul x hr'.1.le] at hr
  exact hr.symm

end LeanGeometry.QValued
