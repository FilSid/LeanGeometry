module

public import LeanGeometry.Ilmanen1995.LinearChartThirdDerivatives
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
import all LeanGeometry.Ilmanen1995.TranslatedSurfaceTest
import all LeanGeometry.Ilmanen1995.WeakChartDerivative
import all LeanGeometry.Ilmanen1995.LinearChartThirdDerivatives
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Linear interior regularity at all derivative orders -/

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

private theorem partial_sum {T : Fin 2 → Plane → ℝ}
    (h : ∀ i, DifferentiableAt ℝ (T i) y) (v : Plane) :
    partialAlong v (fun z ↦ ∑ i, T i z) y = ∑ i, partialAlong v (T i) y := by
  simp only [partialAlong,fderiv_fun_sum (A := T) (fun i _ ↦ h i),sum_apply]

private theorem partial3_comm (ho : IsOpen V) (hy : y ∈ V) (hu : ContDiffOn ℝ 3 u V)
    (v w t : Plane) :
    partialAlong v (partial2 u w t) y = partial2 (partialAlong v u) w t y := by
  have hp := ho.mem_nhds hy
  have hd : ContDiffOn ℝ 2 (partialAlong t u) V :=
    (hu.fderiv_of_isOpen ho (by norm_num : (2:ℕ∞ω)+1 ≤ 3)).clm_apply contDiffOn_const
  have hh : partialAlong v (partialAlong t u) =ᶠ[𝓝 y] partialAlong t (partialAlong v u) := by
    filter_upwards [hp] with z hz
    exact partial_comm ((hu.contDiffAt (ho.mem_nhds hz)).of_le (by norm_num)) _ _
  refine (partial_comm (hd.contDiffAt hp) v w).trans ?_
  exact congrArg (fun l : Dual ↦ l w) hh.fderiv_eq

private noncomputable def secondTerms (A : Plane → Coeffs) (u : Plane → ℝ) (i j : Fin 2)
    (y : Plane) := entry A i j y * partial2 u (frame i) (frame j) y

private theorem second_expansion (hu : ContDiffAt ℝ 2 u y) :
    secondForm A u y = ∑ i, ∑ j, secondTerms A u i j y := by
  simp only [secondForm,secondTerms,entry,partial_eq hu]

private theorem derivative_equation (ho : IsOpen V)
    (hA : ∀ i j, ContDiffOn ℝ 1 (entry A i j) V) (hu : ContDiffOn ℝ 3 u V)
    (he : EqOn (secondForm A u) f V) (v : Plane) :
    EqOn (secondForm A (partialAlong v u)) (linearForce A u f v) V := by
  intro y hy
  have hn := ho.mem_nhds hy
  have hd (w : Plane) : ContDiffOn ℝ 2 (partialAlong w u) V :=
    (hu.fderiv_of_isOpen ho (by norm_num : (2:ℕ∞ω)+1 ≤ 3)).clm_apply contDiffOn_const
  have hc (i j : Fin 2) : DifferentiableAt ℝ (partial2 u (frame i) (frame j)) y :=
    ((has_partial ho (hd (frame j)) (frame i)).contDiffAt hn).differentiableAt_one
  have ha (i j : Fin 2) := ((hA i j).contDiffAt hn).differentiableAt_one
  have hm (i j : Fin 2) : DifferentiableAt ℝ (secondTerms A u i j) y :=
    (ha i j).mul (hc i j)
  have hs (i : Fin 2) : DifferentiableAt ℝ (fun z ↦ ∑ j, secondTerms A u i j z) y :=
    DifferentiableAt.fun_sum fun j _ ↦ hm i j
  have hh : f =ᶠ[𝓝 y] fun z ↦ ∑ i, ∑ j, secondTerms A u i j z := by
    filter_upwards [hn] with z hz
    exact (he hz).symm.trans (second_expansion ((hu.contDiffAt (ho.mem_nhds hz)).of_le
      (by norm_num)))
  have hT (i j : Fin 2) :
      partialAlong v (secondTerms A u i j) y =
        partialAlong v (entry A i j) y * partial2 u (frame i) (frame j) y +
          secondTerms A (partialAlong v u) i j y := by
    refine (partial_mul (ha i j) (hc i j) v).trans ?_
    rw [partial3_comm ho hy hu]
    rfl
  rw [linearForce,eq_sub_iff_add_eq,add_comm,second_expansion ((hd v).contDiffAt hn)]
  have h' := partial_sum hs v
  simp only [partial_sum (hm _) v,hT,Finset.sum_add_distrib] at h'
  exact h'.symm.trans (congrArg (fun l : Dual ↦ l v) hh.fderiv_eq.symm)

private theorem linear_gain
    (ho : IsOpen V) (ha : 0 < a) (ha' : a < 1) (hF : ContinuousOn F V)
    {B : ℝ} (hB : 0 < B) (hl : ∀ x ∈ V, Injective (F x) ∧ ∀ z, ‖z‖ ≤ B*‖F x z‖)
    (hA : HolderOrder V a (metricField F) (n+1)) (hu : HolderOrder V a u (n+2))
    (hf : HolderOrder V a f (n+1)) (he : EqOn (secondForm (metricField F) u) f V) :
    HolderOrder V a u (n+3) := by
  induction n generalizing u f with
  | zero => exact linear_base_gain ho ha ha' hF hB hl hA hu hf he
  | succ n ih =>
    rw [HolderOrder]
    refine ⟨hu.c1,fun v ↦ ?_⟩
    have hc : ContDiffOn ℝ 3 u V :=
      (hu.classical ho ha ha'.le).of_le (by
        exact_mod_cast (show 3 ≤ n+1+2 by omega))
    exact ih (hA.lower ho ha ha'.le) (hu.direction v) (holder_force ho ha ha'.le hA hu hf v)
      (derivative_equation ho (fun i j ↦ (holder_entry ho ha ha'.le hA i j).c1) hc he v)

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
