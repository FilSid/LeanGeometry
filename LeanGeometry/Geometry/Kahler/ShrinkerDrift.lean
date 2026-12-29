module

public import LeanGeometry.Geometry.Kahler.ConeDrift
public import LeanGeometry.Geometry.Kahler.Hamilton
import Mathlib.Tactic.Linarith

/-! # The drift and energy of the same shrinker potential

For arbitrary soliton scale the additive constant in Hamilton's identity
also fixes the intercept of the drift equation. This uses the complex
scalar curvature and the real weighted Laplacian.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Complex Matrix
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- The trace equation uses neither completeness nor a Ricci sign. -/
theorem driftLaplacian_self_of_soliton (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ} (he : hw.ricci + ddC n X f = a • w) (x : X) :
    hw.driftLaplacian f f x = 2 * (a * n - hw.scalar x) - hw.gradientSq f x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  let M := metricMatrix w e (e.val x)
  have hi : IsUnit M.det := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  have ht := congrArg (fun b : ↥(closedForms n X) ↦ (M⁻¹ * metricMatrix b e (e.val x)).trace.re) he
  rw [metricMatrix_add, Matrix.mul_add, trace_add, add_re, metricMatrix_smul,
    Matrix.mul_smul, M.nonsing_inv_mul hi, trace_smul, trace_one, Fintype.card_fin,
    Complex.smul_re, Complex.natCast_re, smul_eq_mul] at ht
  have hr := hw.scalar_apply e hz
  rw [e.val.left_inv hx] at hr
  rw [driftLaplacian, hw.gradientPair_self, hr, ← eq_sub_of_add_eq' ht]

/-- One Hamilton constant controls the drift and gradient of the original
potential simultaneously, with no choice of additive normalization. -/
theorem exists_hamilton_drift [PreconnectedSpace X] (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ} (he : hw.ricci + ddC n X f = a • w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    ∃ C : ℝ, ∀ x, hw.gradientSq f x + 2 * hw.scalar x - 2 * a * f x = C ∧
      hw.driftLaplacian f f x = (2 * a * n - C) - 2 * a * f x := by
  obtain ⟨C, hC⟩ := hw.hamilton_identity he ha
  refine ⟨C, fun x ↦ ⟨hC x, ?_⟩⟩
  rw [hw.driftLaplacian_self_of_soliton he]
  linarith only [hC x]

end LeanGeometry.Kahler.IsPositiveForm
