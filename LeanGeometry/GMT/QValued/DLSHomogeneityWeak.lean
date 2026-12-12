module

public import LeanGeometry.GMT.QValued.DLSHomogeneityCoordinate
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The distributional Euler identity for scalar homogeneous functions -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "B" => ball x R
local notation "μB" => volume.restrict B

variable {u ψ : Source m → ℝ}
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

private theorem radial_test_int (hu : Integrable u μΩ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun y => u y * ψ y) μΩ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hψ
  exact hu.mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hC)

/-- Integration by parts against the vector field (y-x) ψ(y). -/
theorem dls_euler_weak_test (hb : IsBounded (Ω : Set X))
    (hu : MemLp u 2 μΩ) {G : Fin m → X → ℝ} (hG : ∀ j, MemLp (G j) 2 μΩ)
    (hd : ∀ j, IsWeakPartial Ω u (G j) j)
    (he : ∀ᵐ y ∂μΩ, (∑ j, (y-x) j * G j y) = α * u y)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (Ω : Set X)) :
    (∫ y, u y * fderiv ℝ ψ y (y-x) ∂μΩ) = -((m:ℝ) + α) * ∫ y, u y * ψ y ∂μΩ := by
  let : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi := hu.integrable (by norm_num)
  let φ (j : Fin m) : X → ℝ := (fun y => (y-x) j) * ψ
  have hφ (j : Fin m) : ContDiff ℝ ∞ (φ j) := by
    apply ContDiff.mul _ hψ
    exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) j).contDiff.comp
      (contDiff_id.sub contDiff_const)
  have hs' (j : Fin m) : tsupport (φ j) ⊆ (Ω : Set X) := by
    apply Subset.trans _ hs
    apply closure_mono
    exact fun y hy => fun hh => hy (by simp [φ,show ψ y = 0 from hh])
  have hf (j : Fin m) : HasCompactSupport (φ j) := hc.mul_left
  have h₁ (j : Fin m) : Integrable (fun y => G j y * φ j y) μΩ :=
    radial_test_int ((hG j).integrable (by norm_num)) (hφ j).continuous (hf j)
  have h₂ (j : Fin m) : Integrable (fun y => u y * fderiv ℝ (φ j) y (e j)) μΩ := by
    obtain ⟨C,hC⟩ := ((hf j).fderiv ℝ).exists_bound_of_continuous
      ((hφ j).continuous_fderiv (by simp))
    exact hi.mul_bdd (((hφ j).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable (Eventually.of_forall fun y =>
        ((fderiv ℝ (φ j) y).le_opNorm (e j)).trans
          (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)))
  have hsum : (∫ y, ∑ j, (G j y * φ j y + u y * fderiv ℝ (φ j) y (e j)) ∂μΩ) = 0 := by
    rw [integral_finsetSum _]
    swap
    · exact fun j _ => (h₁ j).add (h₂ j)
    apply Finset.sum_eq_zero
    intro j _
    rw [integral_add (h₁ j) (h₂ j),hd j _ (hφ j) (hf j) (hs' j),neg_add_cancel]
  have hD (j : Fin m) (y : X) :
      fderiv ℝ (φ j) y (e j) = ψ y + (y-x) j * fderiv ℝ ψ y (e j) := by
    let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) j
    have h : HasFDerivAt (fun y => (y-x) j) P y := by
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using!
        P.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
    unfold φ
    rw [fderiv_mul h.differentiableAt (hψ.differentiable (by simp) y),h.fderiv]
    simp [P,add_comm]
  let z (y : X) := ((m:ℝ) + α) * (u y * ψ y)
  let w (y : X) := u y * fderiv ℝ ψ y (y-x)
  have hh : (fun y => ∑ j, (G j y * φ j y + u y * fderiv ℝ (φ j) y (e j))) =ᵐ[μΩ]
      fun y => z y + w y := by
    filter_upwards [he] with y hy
    have hb' : (∑ j, (y-x) j • e j) = y-x := by
      simpa using (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (y-x)
    have hψ' : (∑ j, (y-x) j * fderiv ℝ ψ y (e j)) = fderiv ℝ ψ y (y-x) := by
      simp_rw [← smul_eq_mul,← map_smul,← map_sum,hb']
    have hφ' (j : Fin m) : G j y * φ j y = ((y-x) j * G j y) * ψ y := by
      simp only [φ,Pi.mul_apply]
      ring
    simp_rw [hD,hφ',Finset.sum_add_distrib,← Finset.sum_mul,hy,← Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hψ']
    unfold z w
    ring
  have hz : Integrable z μΩ := (radial_test_int hi hψ.continuous hc).const_mul _
  have hw : Integrable w μΩ := ((integrable_finsetSum _ fun j _ =>
    (h₁ j).add (h₂ j)).congr hh).sub hz |>.congr (Eventually.of_forall fun y => add_sub_cancel_left _ _)
  rw [integral_congr_ae hh,integral_add hz hw] at hsum
  rw [neg_mul,← integral_const_mul]
  exact eq_neg_of_add_eq_zero_right hsum

end LeanGeometry.QValued
