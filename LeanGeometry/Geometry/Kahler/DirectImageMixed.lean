module

public import LeanGeometry.Geometry.Kahler.FiberVarianceDerivative
public import LeanGeometry.Geometry.Kahler.MetricGradient
public import LeanGeometry.Geometry.Kahler.VolumeRicci
import LeanGeometry.Geometry.Kahler.FiberVarianceCurvature
import Mathlib.Tactic.Linarith

/-! # Mixed curvature of the anticanonical density

Use product coordinates for the family. The antiholomorphic fiber
differential of its holomorphic base derivative is a mixed entry of the
full complex Hessian. Its Cauchy inequality holds without inverting the
vertical curvature, including at a change of rank.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter Function
open scoped ContDiff Topology ComplexOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n d r : ℕ}

private theorem holomorphicPart_comp {g : V(n) → ℝ} {F : V(d) → V(n)} {y : V(d)}
    (hg : DifferentiableAt ℝ g (F y)) (hF : DifferentiableAt ℂ F y) (v : V(d)) :
    holomorphicPart (fderiv ℝ (g ∘ F) y) v =
      wirtinger (fun a ↦ (g a : ℂ)) (F y) (fderiv ℂ F y v) := by
  rw [wirtinger_eq_ofReal hg, fderiv_comp y hg (hF.restrictScalars ℝ),
    hF.fderiv_restrictScalars ℝ]
  apply Complex.ext <;>
    simp only [holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul, inv_mul_eq_div,
      div_ofNat_re, div_ofNat_im, sub_re, sub_im, ofReal_re, ofReal_im, I_mul_re, I_mul_im] <;>
    ring

private theorem wirtingerBar_comp {g : V(n) → ℂ} {F : V(r) → V(n)} {z : V(r)}
    (hg : DifferentiableAt ℝ g (F z)) (hF : DifferentiableAt ℂ F z) (b : V(r)) :
    wirtingerBar (g ∘ F) z b = wirtingerBar g (F z) (fderiv ℂ F z b) := by
  rw [wirtingerBar, wirtingerBar, fderiv_comp z hg (hF.restrictScalars ℝ),
    hF.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul]

private theorem mixed_score (P : V(n) ≃L[ℂ] (V(d) × V(r)))
    {g : V(n) → ℝ} {y : V(d)} {z : V(r)} (hg : ContDiffAt ℝ 2 g (P.symm (y,z)))
    (v : V(d)) (b : V(r)) :
    let B := fun t ↦ P.symm (t,z)
    let F := fun w ↦ P.symm (y,w)
    let S := fun w ↦ holomorphicPart (fderiv ℝ (fun t ↦ g (P.symm (t,w))) y) v
    star b ⬝ᵥ barCoeffs S z =
      leviValue (fderiv ℝ (fderiv ℝ g) (P.symm (y,z))) (fderiv ℂ F z b) (fderiv ℂ B y v) := by
  intro B F S
  let W := fderiv ℂ B y v
  let L := fun a ↦ wirtinger (fun t ↦ (g t : ℂ)) a W
  have hf : ContDiffAt ℂ 2 F z :=
    P.symm.contDiff.contDiffAt.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hF := hf.differentiableAt two_ne_zero
  have hL : DifferentiableAt ℝ L (F z) :=
    differentiableAt_wirtinger (ofRealCLM.contDiff.contDiffAt.comp _ hg) W
  have he : S =ᶠ[𝓝 z] L ∘ F := by
    filter_upwards [hF.continuousAt.tendsto.eventually (hg.eventually (by simp))] with w hw
    let B' := fun t ↦ P.symm (t,w)
    have hB : HasFDerivAt B' _ y :=
      P.symm.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y w)
    have hB₀ : HasFDerivAt B _ y :=
      P.symm.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y z)
    have hW : fderiv ℂ B' y = fderiv ℂ B y := hB.fderiv.trans hB₀.fderiv.symm
    change holomorphicPart (fderiv ℝ (g ∘ B') y) v = _
    rw [holomorphicPart_comp (F := B') (y := y) (hw.differentiableAt two_ne_zero)
      hB.differentiableAt, hW]
    rfl
  rw [barCoeffs_dotProduct, leviValue_eq_wirtingerBar_wirtinger hg]
  change wirtingerBar S z b = wirtingerBar L (F z) (fderiv ℂ F z b)
  rw [← wirtingerBar_comp hL hF, wirtingerBar, wirtingerBar, he.fderiv_eq]

private theorem negative_levi {g : V(n) → ℝ} {a : V(n)} (hg : ContDiffAt ℝ 2 g a)
    (hn : ∀ u, 0 ≤ -(localDDC g a ![u,I • u])) :
    (-leviMatrix (fderiv ℝ (fderiv ℝ g) a)).PosSemidef := by
  have hH := (isHermitian_leviMatrix hg).neg
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun u ↦ Complex.nonneg_iff.mpr
    ⟨?_, (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hH u u)).symm⟩
  have h := hn u
  rw [localDDC, extDeriv_dC_apply_I hg] at h
  rw [neg_mulVec, dotProduct_neg, neg_re]
  linarith only [h]

private theorem negative_slice {g : V(n) → ℝ} {F : V(r) → V(n)} {z : V(r)}
    (hg : ContDiffAt ℝ 2 g (F z)) (hF : ContDiffAt ℂ 2 F z) (b : V(r)) :
    -(localDDC (g ∘ F) z ![b,I • b]) / 2 =
      (star (fderiv ℂ F z b) ⬝ᵥ
        (-leviMatrix (fderiv ℝ (fderiv ℝ g) (F z)) *ᵥ fderiv ℂ F z b)).re := by
  rw [localDDC, extDeriv_dC_comp_complex hg hF, map_smul, extDeriv_dC_apply_I hg,
    neg_mulVec, dotProduct_neg, neg_re]
  ring

/-- Semipositivity of the full curvature of a density gives the fiber slope
estimate for every horizontal direction. The local potential is its log density. -/
theorem mixed_score_bound (P : V(n) ≃L[ℂ] (V(d) × V(r))) {g : V(d) × V(r) → ℝ}
    {y : V(d)} {z : V(r)} (hg : ContDiffAt ℝ 2 (g ∘ P) (P.symm (y,z)))
    (hn : ∀ u, 0 ≤ -(localDDC (g ∘ P) (P.symm (y,z)) ![u,I • u])) (v : V(d)) :
    let S := fun w ↦ holomorphicPart (fderiv ℝ (fun t ↦ g (t,w)) y) v
    let R := -(localDDC (fun t ↦ g (t,z)) y ![v,I • v]) / 2
    0 ≤ R ∧ ∀ b,
      let K := -(localDDC (fun w ↦ g (y,w)) z ![b,I • b]) / 2
      0 ≤ K ∧ ‖star (barCoeffs S z) ⬝ᵥ b‖ ^ 2 ≤ R * K := by
  intro S R
  let B := fun t ↦ P.symm (t,z)
  let F := fun w ↦ P.symm (y,w)
  let A := -leviMatrix (fderiv ℝ (fderiv ℝ (g ∘ P)) (P.symm (y,z)))
  have hA : A.PosSemidef := negative_levi hg hn
  have hB : ContDiffAt ℂ 2 B y :=
    P.symm.contDiff.contDiffAt.comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hF : ContDiffAt ℂ 2 F z :=
    P.symm.contDiff.contDiffAt.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hR : R = (star (fderiv ℂ B y v) ⬝ᵥ (A *ᵥ fderiv ℂ B y v)).re := by
    simpa only [B, A, R, comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      negative_slice (g := g ∘ P) (F := B) (z := y) hg hB v
  rw [hR]
  refine ⟨(Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg _)).1, ?_⟩
  intro b K
  have hK : K = (star (fderiv ℂ F z b) ⬝ᵥ (A *ᵥ fderiv ℂ F z b)).re := by
    simpa only [F, A, K, comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      negative_slice (g := g ∘ P) (F := F) (z := z) hg hF b
  rw [hK]
  refine ⟨(Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg _)).1, ?_⟩
  have he : star b ⬝ᵥ barCoeffs S z =
      -(star (fderiv ℂ F z b) ⬝ᵥ (A *ᵥ fderiv ℂ B y v)) := by
    unfold A
    rw [neg_mulVec, dotProduct_neg, neg_neg, dotProduct_leviMatrix]
    simpa only [comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      mixed_score P hg v b
  rw [Matrix.star_dotProduct (barCoeffs S z), he, norm_star, norm_neg, mul_comm]
  exact norm_curvature_pair_sq_le hA _ _

end LeanGeometry.Kahler
