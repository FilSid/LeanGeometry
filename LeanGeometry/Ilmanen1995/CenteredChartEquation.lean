module

public import LeanGeometry.Ilmanen1995.VectorChartRegularity
import all LeanGeometry.Ilmanen1995.ChartHolderAlgebra
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
import all LeanGeometry.Ilmanen1995.VectorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartEquation
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Freezing a centered scalar divergence equation -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Set Plane} {a : ℝ} {u : Plane → ℝ} {G : Plane → E} {n : ℕ}
local notation "Coeffs" => Fin 2 → Fin 2 → ℝ
local notation "Dual" => Plane →L[ℝ] ℝ

variable {F : Plane → Plane →L[ℝ] E} {q : Plane → ℝ} {b : Plane → Plane → ℝ}
    {x p : Plane} {L : Plane →L[ℝ] E}

private noncomputable def coefficients (m : ℝ) (L : Plane →L[ℝ] E) : Coeffs :=
  fun i j ↦ m * inverseMetric L i j

private noncomputable def contract (A : Coeffs) (d : Dual) (i : Fin 2) : ℝ :=
  ∑ j, A i j * d (frame j)

private noncomputable def pair (φ : Plane → ℝ) (H : Fin 2 → Plane → ℝ) (z : Plane) :=
  ∑ i, fderiv ℝ φ z (frame i)*H i z

private noncomputable def frozenError (A : Plane → Coeffs) (q : Plane → ℝ)
    (u : Plane → ℝ) (x : Plane) (i : Fin 2) (y : Plane) :=
  contract (A x - A y) (fderiv ℝ u y-fderiv ℝ u x) i / q x

private def CenteredEquation (V : Set Plane) (u q : Plane → ℝ)
    (F : Plane → Plane →L[ℝ] E) (b : Plane → Plane → ℝ) : Prop :=
  ∀ x ∈ V, ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    (∫ z, pair φ (fun i y ↦ contract (coefficients (q y) (F y))
      (fderiv ℝ u y - fderiv ℝ u x) i) z) = ∫ z, φ z * b x z

omit [FiniteDimensional ℝ E] in
private theorem contract_coefficients (m : ℝ) (L : Plane →L[ℝ] E) (d : Dual) (i : Fin 2) :
    contract (coefficients m L) d i = m * raised L d i := by
  simp only [contract,coefficients,raised,mul_assoc,Finset.mul_sum]

private theorem contract_bound (A : Coeffs) (d : Dual) (i : Fin 2) :
    ‖contract A d i‖ ≤ 2*‖A‖*‖d‖ := by
  have h (j : Fin 2) : ‖A i j * d (frame j)‖ ≤ ‖A‖ * ‖d‖ := by
    have he : ‖frame j‖ = 1 := by fin_cases j <;> simp [Prod.norm_def]
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
      (by simpa [he] using d.le_opNorm (frame j)) (norm_nonneg _) (norm_nonneg _)
  rw [contract,Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans_eq (by ring))

private theorem contract_continuous {A : Plane → Coeffs} {d : Plane → Dual}
    (hA : ContinuousOn A V) (hd : ContinuousOn d V) (i : Fin 2) :
    ContinuousOn (fun z ↦ contract (A z) (d z) i) V := by
  apply continuousOn_finsetSum
  intro j _
  exact (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hA).mul
    (hd.clm_apply continuousOn_const)

private theorem pair_integrable (ho : IsOpen V) {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V)
    {H : Fin 2 → Plane → ℝ} (hH : ∀ i, ContinuousOn (H i) V) :
    Integrable (pair φ H) := by
  exact integrable_finsetSum _ fun i _ ↦ test_times ho
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ (frame i))
    ((tsupport_fderiv_apply_subset ℝ (frame i)).trans hs) (hH i)

private theorem pair_constant {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (c : Fin 2 → ℝ) :
    (∫ z, pair φ (fun i _ ↦ c i) z) = 0 := by
  have hh := integrate_flux (A := fun i ↦ c i • φ) (u := fun _ ↦ (1:ℝ))
    isOpen_univ contDiffOn_const
    (fun i ↦ (contDiff_const (c := c i)).smul (hφ.of_le (by simp)))
    (fun i ↦ hc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_right (fun _ ↦ c i) φ)) (fun _ ↦ subset_univ _)
  simpa [pair,fderiv_const_smul_field,smul_eq_mul,mul_comm] using hh

omit [FiniteDimensional ℝ E] in
private theorem split_pair {φ : Plane → ℝ} (F : Plane → Plane →L[ℝ] E)
    (u : Plane → ℝ) (hq : 0 < q x) (z : Plane) :
    pair φ (fun i y ↦ raised (F x) (fderiv ℝ u y) i) z =
      pair φ (frozenError (fun y ↦ coefficients (q y) (F y)) q u x) z +
      pair φ (fun i y ↦ contract (coefficients (q y) (F y))
        (fderiv ℝ u y - fderiv ℝ u x) i) z / q x +
      pair φ (fun i _ ↦ raised (F x) (fderiv ℝ u x) i) z := by
  unfold pair
  rw [Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [frozenError,contract,coefficients,raised,Fin.sum_univ_two,Pi.sub_apply,sub_apply]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem CenteredEquation.freeze (he : CenteredEquation V u q F b)
    (ho : IsOpen V) (hu : ContDiffOn ℝ 1 u V)
    (hc : ContinuousOn (fun y ↦ coefficients (q y) (F y)) V)
    (hb : ContinuousOn (b x) V) (hx : x ∈ V) (hq : 0 < q x) :
    FrozenEquation V u (F x) (frozenError (fun y ↦ coefficients (q y) (F y)) q u x)
      (fun y ↦ (b x y - b x x)/q x) (b x x/q x) := by
  have hd : ContinuousOn (fun z ↦ fderiv ℝ u z - fderiv ℝ u x) V :=
    (hu.continuousOn_fderiv_of_isOpen ho le_rfl).sub
      (continuousOn_const (c := fderiv ℝ u x))
  have hh (i) : ContinuousOn
      (frozenError (fun y ↦ coefficients (q y) (F y)) q u x i) V :=
    (contract_continuous (continuousOn_const.sub hc) hd i).div_const _
  refine ⟨hh,(hb.sub continuousOn_const).div_const _,?_⟩
  intro φ hφ hφc hφs
  have h1 := pair_integrable ho hφ hφc hφs hh
  have h2 := pair_integrable ho hφ hφc hφs (contract_continuous hc hd)
  have h3 (d : Fin 2 → ℝ) := pair_integrable ho hφ hφc hφs (H := fun i _ ↦ d i)
    (fun _ ↦ continuousOn_const)
  change (∫ z, pair φ (fun i y ↦ raised (F x) (fderiv ℝ u y) i) z) = _
  simp_rw [split_pair F u hq]
  have hadd := integral_add (h1.add (h2.div_const (q x))) (h3 (raised (F x) (fderiv ℝ u x)))
  simp only [Pi.add_apply] at hadd
  rw [hadd,integral_add h1 (h2.div_const _),
    pair_constant hφ hφc,add_zero,integral_div,he x hx φ hφ hφc hφs]
  have h4 := test_times ho hφ.continuous hφc hφs hb
  have h5 : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  simp_rw [← mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub h4 (h5.mul_const _),integral_mul_const]
  unfold pair
  ring

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
