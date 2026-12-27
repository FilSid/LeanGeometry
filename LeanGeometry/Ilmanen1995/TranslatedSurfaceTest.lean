module

public import LeanGeometry.Ilmanen1995.MixedSurfaceVariation
import all LeanGeometry.Ilmanen1995.ChartHolderAlgebra
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
import all LeanGeometry.Ilmanen1995.VectorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartEquation
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.CenteredChartEquation
import all LeanGeometry.Ilmanen1995.CenteredChartEstimates
import all LeanGeometry.Ilmanen1995.CenteredShrinkerVariation
import all LeanGeometry.Ilmanen1995.ShrinkerGraphSecondDerivatives
import all LeanGeometry.Ilmanen1995.StrongChartEquation
import all LeanGeometry.Ilmanen1995.PointwiseShrinkerEquation
import all LeanGeometry.Ilmanen1995.MixedSurfaceVariation
import all LeanGeometry.Geometry.Submanifold.Variation.Chart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A test identity for the first derivative of a nondivergence equation -/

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
variable {S U : Set E} {π₀ : E →L[ℝ] Plane}
open Huisken1990
variable {A : Plane → Coeffs} {f g φ : Plane → ℝ} {v w y : Plane}

private noncomputable def entry (A : Plane → Coeffs) (i j : Fin 2) (y : Plane) :=
  A y i j

private noncomputable def partial2 (u : Plane → ℝ) (a b : Plane) :=
  partialAlong a (partialAlong b u)

private noncomputable def commutator (A : Plane → Coeffs) (u : Plane → ℝ) (v y : Plane) :=
  ∑ i, ∑ j, partialAlong v (entry A i j) y * partial2 u (frame i) (frame j) y

private noncomputable def linearForce (A : Plane → Coeffs) (u f : Plane → ℝ)
    (v y : Plane) := partialAlong v f y - commutator A u v y

private noncomputable def linearSource (A : Plane → Coeffs) (u f : Plane → ℝ)
    (v x y : Plane) :=
  -linearForce A u f v y - ∑ i, ∑ j, partialAlong (frame i) (entry A i j) y *
    (partial2 u (frame j) v y - partial2 u (frame j) v x)

private theorem has_partial (ho : IsOpen V) (hg : ContDiffOn ℝ 2 g V) (v : Plane) :
    ContDiffOn ℝ 1 (partialAlong v g) V :=
  (hg.fderiv_of_isOpen ho (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiffOn_const

private theorem partial_eq (hg : ContDiffAt ℝ 2 g y) (v w : Plane) :
    partial2 g v w y = fderiv ℝ (fderiv ℝ g) y v w :=
  differential_apply (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one v w

private theorem partial_comm (hg : ContDiffAt ℝ 2 g y) (v w : Plane) :
    partial2 g v w y = partial2 g w v y := by
  rw [partial_eq hg,partial_eq hg]
  exact (hg.isSymmSndFDerivAt (by simp)).eq v w

private theorem partial_mul (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : Plane) :
    partialAlong v (fun z ↦ f z * g z) y =
      partialAlong v f y * g y + f y * partialAlong v g y := by
  simp only [partialAlong,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]
  ring

private theorem compact_partial (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : Plane) :
    Integrable (partialAlong v f) ∧ ∫ y, partialAlong v f y = 0 := by
  let := planeHaar
  refine ⟨((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v),?_⟩
  have he := integral_cutoff_divergence_on_open volume (fun _ : Unit ↦ v)
    isOpen_univ hf hc (subset_univ _) (B := fun _ _ ↦ 1) (fun _ ↦ contDiffOn_const)
  simpa [partialAlong,eq_comm] using he

private noncomputable def skewError (φ g : Plane → ℝ) (v w : Plane) (c : ℝ) (y : Plane) :=
  partialAlong v φ y * (partialAlong w g y - c) - partialAlong w φ y * partialAlong v g y

private theorem skew_error_integral (ho : IsOpen V) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V)
    (hg : ContDiffOn ℝ 1 g V) (v w : Plane) (c : ℝ) :
    Integrable (skewError φ g v w c) ∧ ∫ y, skewError φ g v w c y = 0 := by
  have hi (v w : Plane) : Integrable (fun y ↦ partialAlong v φ y * partialAlong w g y) :=
    test_times ho ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
      ((hg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const)
  have hd := compact_partial hφ hc v
  unfold skewError
  simp only [mul_sub]
  have hh : Integrable (fun y ↦ partialAlong v φ y * partialAlong w g y - partialAlong v φ y * c) :=
    (hi v w).sub (hd.1.mul_const c)
  refine ⟨hh.sub (hi w v),?_⟩
  rw [integral_sub hh (hi w v),
    integral_sub (hi v w) (hd.1.mul_const c),integral_mul_const,hd.2,zero_mul,sub_zero,
    skew_test ho hφ hc hs hg v w,sub_self]

private noncomputable def translatedTerm (φ : Plane → ℝ) (A : Plane → Coeffs)
    (u : Plane → ℝ) (v x : Plane) (i j : Fin 2) :=
  skewError (fun z ↦ φ z * entry A i j z) (partialAlong (frame j) u)
    (frame i) v (partial2 u (frame j) v x)

private theorem sum_zero_integrals {T : Fin 2 → Plane → ℝ}
    (h : ∀ i, Integrable (T i) ∧ ∫ y, T i y = 0) :
    Integrable (fun y ↦ ∑ i, T i y) ∧ ∫ y, ∑ i, T i y = 0 := by
  refine ⟨integrable_finsetSum _ fun i _ ↦ (h i).1,?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ (h i).1)]
  exact Finset.sum_eq_zero fun i _ ↦ (h i).2

private theorem translated_integral (ho : IsOpen V) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V)
    (hA : ∀ i j, ContDiffOn ℝ 1 (entry A i j) V) (hu : ContDiffOn ℝ 2 u V)
    (hf : ContDiffOn ℝ 1 f V) (v x : Plane) :
    (∫ y, (∑ i, ∑ j, translatedTerm φ A u v x i j y) +
      partialAlong v (fun z ↦ φ z * f z) y) = 0 := by
  have h (i j : Fin 2) : Integrable (translatedTerm φ A u v x i j) ∧
      ∫ y, translatedTerm φ A u v x i j y = 0 :=
    skew_error_integral ho (test_smooth ho hφ hs (hA i j)) hc.mul_right
      ((tsupport_mul_subset_left (f := φ) (g := entry A i j)).trans hs) (has_partial ho hu (frame j)) _ _ _
  have hh := sum_zero_integrals (T := fun i y ↦ ∑ j, translatedTerm φ A u v x i j y)
    (fun i ↦ sum_zero_integrals (h i))
  have hd := compact_partial (test_smooth ho hφ hs hf) hc.mul_right v
  rw [integral_add hh.1 hd.1,hh.2,hd.2,zero_add]

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
