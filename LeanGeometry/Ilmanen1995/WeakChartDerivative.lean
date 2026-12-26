module

public import LeanGeometry.Ilmanen1995.TranslatedSurfaceTest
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Differentiating a classical chart equation once in the weak sense -/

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

private theorem translated_expansion
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ V)
    (ho : IsOpen V) (hA : ∀ i j, ContDiffOn ℝ 1 (entry A i j) V) (hu : ContDiffOn ℝ 2 u V)
    (hf : ContDiffOn ℝ 1 f V) (he : EqOn (secondForm A u) f V) (v x y : Plane) :
    pair φ (fun i z ↦ contract (A z)
      (fderiv ℝ (partialAlong v u) z - fderiv ℝ (partialAlong v u) x) i) y -
        φ y * linearSource A u f v x y =
      (∑ i, ∑ j, translatedTerm φ A u v x i j y) +
        partialAlong v (fun z ↦ φ z * f z) y := by
  by_cases hy : y ∈ V
  · have hn := ho.mem_nhds hy
    have ha (i j : Fin 2) := ((hA i j).contDiffAt hn).differentiableAt_one
    have hd := (hf.contDiffAt hn).differentiableAt_one
    have hc := hu.contDiffAt hn
    have hj (i j : Fin 2) (w : Plane) := partial_mul (hφ.differentiable_one y) (ha i j) w
    simp only [translatedTerm,skewError,hj,partial_mul (hφ.differentiable_one y) hd,
      ← he hy,pair,contract,sub_apply,linearSource,linearForce,commutator,secondForm]
    have hsw (j : Fin 2) :
        partialAlong v (partialAlong (frame j) u) y = partial2 u (frame j) v y :=
      partial_comm hc _ _
    simp only [hsw,← partial_eq hc]
    simp only [partial2,partialAlong,entry,Fin.sum_univ_two]
    ring
  · have hn : y ∉ tsupport φ := fun h ↦ hy (hs h)
    have hz : φ y = 0 := notMem_support.mp fun hm ↦ hn (subset_tsupport _ hm)
    have h0 (w : Plane) : fderiv ℝ φ y w = 0 :=
      notMem_support.mp fun hm ↦ hn (tsupport_fderiv_apply_subset ℝ w (subset_tsupport _ hm))
    have h1 (w : Plane) (t : Plane → ℝ) : partialAlong w (fun z ↦ φ z * t z) y = 0 :=
      notMem_support.mp fun hm ↦ hn ((tsupport_mul_subset_left (f := φ) (g := t))
        (tsupport_fderiv_apply_subset ℝ w (subset_tsupport _ hm)))
    simp [hz,pair,h0,translatedTerm,skewError,h1]

private noncomputable def metricField (F : Plane → Plane →L[ℝ] E) (z : Plane) : Coeffs :=
  inverseMetric (F z)

omit [FiniteDimensional ℝ E] in
private theorem translated_equation
    (ho : IsOpen V) (hu : ContDiffOn ℝ 2 u V) (hf : ContDiffOn ℝ 1 f V)
    (hA : ContDiffOn ℝ 1 (metricField F) V)
    (he : EqOn (secondForm (metricField F) u) f V)
    (v : Plane) (hb : ∀ x ∈ V, ContinuousOn (linearSource (metricField F) u f v x) V) :
    CenteredEquation V (partialAlong v u) (fun _ ↦ 1) F
      (linearSource (metricField F) u f v) := by
  intro x hx φ hφ hc hs
  let A := metricField F
  have ha (i j : Fin 2) : ContDiffOn ℝ 1 (entry A i j) V :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j
  have hh : (fun z ↦ coefficients 1 (F z)) = A := by
    funext z i j
    simp [coefficients,A,metricField]
  let H (i : Fin 2) (z : Plane) :=
    contract (A z) (fderiv ℝ (partialAlong v u) z - fderiv ℝ (partialAlong v u) x) i
  have hH (i : Fin 2) : ContinuousOn (H i) V :=
    contract_continuous hA.continuousOn
      (((has_partial ho hu v).continuousOn_fderiv_of_isOpen ho le_rfl).sub continuousOn_const) i
  simp only [show ∀ z, coefficients 1 (F z) = A z from congrFun hh]
  apply sub_eq_zero.mp
  rw [← integral_sub (pair_integrable ho hφ hc hs hH)
    (test_times ho hφ.continuous hc hs (hb _ hx))]
  have hd : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  exact (integral_congr_ae (Eventually.of_forall
    (translated_expansion hd hs ho ha hu hf he v x))).trans
    (translated_integral ho hd hc hs ha hu hf v x)

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
