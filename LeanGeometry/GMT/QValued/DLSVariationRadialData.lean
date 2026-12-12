module

public import LeanGeometry.GMT.QValued.DLSVariationCompact

/-! # The normal derivative densities in DLS (3.6) and (3.7) -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- Outward unit direction, set to zero at the center. -/
@[expose] def dlsRadialUnit (x y : Source m) : Source m := ‖y-x‖⁻¹ • (y-x)

/-- Sum of squared normal derivatives of the sheets in (3.6). -/
@[expose] def dlsNormalEnergy (x y : Source m) (M : Fin Q → Source m →L[ℝ] Source n) : ℝ :=
  ∑ i, ‖M i (dlsRadialUnit x y)‖ ^ 2

/-- Flux pairing in (3.7). -/
@[expose] def dlsNormalPairing (x y : Source m) (b : Fin Q → Source n)
    (M : Fin Q → Source m →L[ℝ] Source n) : ℝ :=
  ∑ i, ⟪M i (dlsRadialUnit x y), b i⟫

theorem dlsRadialUnit_measurable (x : Source m) : Measurable (dlsRadialUnit x) :=
  (measurable_id.sub measurable_const).norm.inv.smul (measurable_id.sub measurable_const)

theorem dlsRadialUnit_norm_le (x y : Source m) : ‖dlsRadialUnit x y‖ ≤ 1 := by
  rw [dlsRadialUnit,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
  exact inv_mul_le_one

end LeanGeometry.QValued
