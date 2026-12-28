module

public import LeanGeometry.Geometry.Kahler.ProductScalar
import Mathlib.Tactic.Ring

/-! # Trace of a Ricci potential in the noncompact case

The traced form equation is local. It does not require completeness,
a sign condition, or holomorphicity of a vector field.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix
open scoped ContDiff Manifold ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- The trace of any closed form complementing Ricci to a constant
multiple of the metric is determined by the complex scalar. -/
theorem IsPositiveForm.preferredTrace_of_ricci_add (hw : IsPositiveForm w)
    {b : ↥(closedForms n X)} {a : ℝ} (he : hw.ricci + b = a • w) (x : X) :
    preferredTrace w b.val x = n * a - hw.scalar x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hi := isUnit_iff_ne_zero.mpr (hw.posDef e (e.val.map_source hx)).det_pos.ne'
  let A := metricMatrix w e (e.val x)
  have h := congrArg (fun u ↦ metricMatrix u e (e.val x)) he
  rw [metricMatrix_add,metricMatrix_smul] at h
  change (A⁻¹ * metricMatrix b e (e.val x)).trace.re =
    n * a - (A⁻¹ * metricMatrix hw.ricci e (e.val x)).trace.re
  rw [eq_sub_iff_add_eq,add_comm,← Complex.add_re,← trace_add,← Matrix.mul_add,h]
  change (A⁻¹ * (a • A)).trace.re = _
  rw [Matrix.mul_smul,A.nonsing_inv_mul hi,trace_smul,trace_one,Fintype.card_fin,
    Complex.real_smul,Complex.re_ofReal_mul,Complex.natCast_re,mul_comm]

end LeanGeometry.Kahler
