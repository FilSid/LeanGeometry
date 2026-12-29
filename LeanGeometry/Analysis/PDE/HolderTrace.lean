module

public import LeanGeometry.Analysis.PDE.HolderDescent
import all LeanGeometry.Analysis.PDE.HolderDescent
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Operator norm continuity on overlapping parabolic cylinders

In the heat operator the matrix fields need not descend separately.
The real trace descends, and the unchanged pair indices give a contraction
on differences of the associated operators.
-/

public section
namespace LeanGeometry.holderGraph
open Filter Matrix
open scoped Topology ENNReal

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1024

variable {P Q X : Type*} {a b : Q → P} {d : Q → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [TopologicalSpace ι] {π : P → X}
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph (π ∘ a) (π ∘ b) d)

/-- Compatible bounded linear maps descend continuously in operator norm. -/
theorem exists_continuous_descent (hπ : Function.Surjective π)
    (D : ι → E →L[ℝ] ↥G) (hd : Continuous D)
    (hc : ∀ i u p q, π p = π q → (D i u).val.1 p = (D i u).val.1 q) :
    ∃ L : ι → E →L[ℝ] ↥H, Continuous L ∧
      ∀ i u p, (L i u).val.1 (π p) = (D i u).val.1 p := by
  have hv (i : ι) : ∃ L : E →L[ℝ] ↥H, ∀ u p, (L u).val.1 (π p) = (D i u).val.1 p := by
    obtain ⟨_,L,_,hL,_⟩ := exists_strict_descent hπ ((D i).hasStrictFDerivAt (x := 0))
      (Eventually.of_forall (hc i))
    exact ⟨L,hL⟩
  choose L hL using hv
  refine ⟨L,?_,hL⟩
  apply continuous_iff_continuousAt.mpr
  intro i
  change Tendsto L (𝓝 i) (𝓝 (L i))
  refine (Metric.tendsto_nhds (u := L) (a := L i) (f := 𝓝 i)).mpr ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hd.tendsto i) ε hε] with j hj
  refine lt_of_le_of_lt ?_ hj
  rw [dist_eq_norm,dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  refine (norm_down hπ ((D j - D i) u) _ (fun p ↦ ?_)).trans ((D j - D i).le_opNorm u)
  change (L j u).val.1 (π p) - (L i u).val.1 (π p) =
    (D j u).val.1 p - (D i u).val.1 p
  rw [hL,hL]

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem sum_value {κ : Type*} (s : Finset κ) (T : κ → E →L[ℝ] ↥G)
    (u : E) (p : P) :
    ((∑ i ∈ s, T i) u).val.1 p = ∑ i ∈ s, (T i u).val.1 p := by
  rw [sum_apply, Submodule.coe_sum, Prod.fst_sum, lp.coeFn_sum,
    Finset.sum_apply]

/-- Vary the coefficients of a trace contraction in the graph norm.
The matrix of linear variations stays fixed. -/
theorem exists_continuous_trace (A : ι → P → M) (B : E → P → M)
    (hr : ∀ i j, ∃ R : ι → ↥G, Continuous R ∧
      ∀ t p, (R t).val.1 p = (A t p i j).re)
    (hi : ∀ i j, ∃ I : ι → ↥G, Continuous I ∧
      ∀ t p, (I t).val.1 p = (A t p i j).im)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥G, ∀ u p,
      (L u).val.1 p = (B u p i j).re ∧ (R u).val.1 p = (B u p i j).im) :
    ∃ T : ι → E →L[ℝ] ↥G, Continuous T ∧
      ∀ t u p, (T t u).val.1 p = (A t p * B u p).trace.re := by
  choose R hR hr' using hr
  choose I hI hi' using hi
  choose L N hLN using hb
  let μ : ↥G →L[ℝ] ↥G →L[ℝ] ↥G := mulCLM
  let W := fun i j t ↦ (μ (R i j t)).comp (L j i) - (μ (I i j t)).comp (N j i)
  have hc (i j) : Continuous (W i j) :=
    ((μ.continuous.comp (hR i j)).clm_comp continuous_const).sub
      ((μ.continuous.comp (hI i j)).clm_comp continuous_const)
  refine ⟨fun t ↦ ∑ i, ∑ j, W i j t,continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum (f := W i) _ fun j _ ↦ hc i j,?_⟩
  intro t u p
  simp only [sum_value,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (mulCLM (R i j t) (L j i u)).val.1 p -
    (mulCLM (I i j t) (N j i u)).val.1 p = _
  rw [mulCLM_apply, mulCLM_apply, hr', hi', (hLN j i u p).1, (hLN j i u p).2, Complex.mul_re]

end LeanGeometry.holderGraph
