module

public import LeanGeometry.Geometry.Kahler.ConeDrift
import LeanGeometry.Geometry.Kahler.LogSumSquares
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A smooth logarithmic potential and its drift estimate

A finite holomorphic tuple without a common zero gives a single real
potential on the regular locus. Its trace is nonnegative in every chart.
No extension across the singular set is required.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The logarithm of the sum of squares is smooth and its drift Laplacian
is bounded below by minus its derivative along the gradient of f. -/
theorem exists_log_potential (hw : IsPositiveForm w) (f : FunR)
    {ι : Type*} [Fintype ι] (h : X → ι → ℂ)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hn : ∀ x, 0 < ∑ i, ‖h x i‖ ^ 2) :
    ∃ ℓ : FunR, (∀ x, ℓ x = Real.log (∑ i, ‖h x i‖ ^ 2)) ∧
      ∀ x, -hw.gradientPair f ℓ x ≤ hw.driftLaplacian f ℓ x := by
  let Q (x : X) := ∑ i, ‖h x i‖ ^ 2
  have hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ Q) := by
    intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    let e := achart V x
    have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
    have hQ : ContDiffAt ℝ ∞ (Q ∘ e.val.symm) (e.val x) := ContDiffAt.sum fun i _ ↦
      (((contDiffAt_pi.mp (hh e _ hz) i).restrict_scalars ℝ).of_le (by simp)).norm_sq ℂ
    exact hQ.log (hn _).ne'
  let ℓ : FunR := ⟨Real.log ∘ Q, hs⟩
  refine ⟨ℓ, fun _ ↦ rfl, ?_⟩
  intro x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hne : (h ∘ e.val.symm) (e.val x) ≠ 0 := by
    intro he
    have hp := hn (e.val.symm (e.val x))
    simp only [Function.comp_apply] at he
    simp [he] at hp
  have hpos := hw.trace_nonneg_of_nonneg (ddC n X ℓ) e hz (fun v ↦ by
    rw [ddC_apply ℓ e hz]
    exact localDDC_log_sum_sq_nonneg (hh e _ hz) hne v)
  exact neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left (mul_nonneg zero_le_two hpos))

end LeanGeometry.Kahler.IsPositiveForm
