module

public import LeanGeometry.Geometry.Kahler.LeviSymbol
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Local smooth coefficients of the directional elliptic operator

The distributional ellipticity theorem uses globally smooth multipliers.
Cut off the coefficients on a smaller ball while preserving their value
and the principal symbol throughout that ball.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Metric Set TopologicalSpace
open scoped RealInnerProductSpace ComplexOrder ContDiff Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "Model" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n
local notation "Idx" => (Fin n × Fin n × Fin 4)

/-- Around every point one finite family gives the trace and the
strictly elliptic symbol for all nearby points. -/
theorem exists_levi_coefficients {U : Opens Model} (A : Model → M)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) U)
    (hp : ∀ x ∈ U, (A x).PosDef) {z : Model} (hz : z ∈ U) :
    ∃ (W : Opens Model) (v : Idx → V) (c : Idx → Model → ℝ),
      z ∈ W ∧ W ≤ U ∧ (∀ i, ContDiff ℝ ∞ (c i)) ∧
      ∀ x ∈ W, (∀ B : M, B.IsHermitian →
        (∑ i, c i x * (star (v i) ⬝ᵥ (B *ᵥ v i)).re) = (A x * B).trace.re) ∧
      ∀ ξ : Model, ξ ≠ 0 →
        0 < ∑ i, c i x * (⟪q (v i), ξ⟫ ^ 2 + ⟪I • q (v i), ξ⟫ ^ 2) := by
  obtain ⟨v,hv⟩ := exists_trace_directions (n := n) (E := Model)
  obtain ⟨w,hw,ht⟩ := hv A U ha
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hz)
  let b : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let W : Opens Model := ⟨ball z (r/2),isOpen_ball⟩
  let c (i : Idx) (x : Model) := b x * w i x
  have hu : W ≤ U :=
    fun _ hx ↦ hs (ball_subset_closedBall (ball_subset_ball (half_lt_self hr).le hx))
  refine ⟨W,v,c,mem_ball_self (half_pos hr),hu,?_,?_⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact b.contDiff.contDiffAt.mul ((hw i).contDiffAt (U.isOpen.mem_nhds hx))
    have hd : r < dist x z := lt_of_not_ge (fun h ↦ hx (hs (mem_closedBall.mpr h)))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isOpen_lt continuous_const (continuous_id.dist continuous_const) |>.eventually_mem hd] with y hy
    exact (congrArg (· * w i y) (b.zero_of_le_dist hy.le)).trans (zero_mul _)
  intro x hx
  have he (i : Idx) : c i x = w i x := by
    rw [show c i x = b x * w i x from rfl,b.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]
  simp_rw [he]
  exact ⟨ht x,fun _ hξ ↦ levi_symbol_pos (hp x (hu hx)) v (fun i ↦ w i x) (ht x) hξ⟩

end LeanGeometry.Kahler
