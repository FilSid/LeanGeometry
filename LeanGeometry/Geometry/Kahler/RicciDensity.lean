module

public import LeanGeometry.Geometry.Kahler.FirstChern
public import LeanGeometry.Geometry.Kahler.MetricTrace

/-!
# Kähler metrics and Ricci forms without compactness

The compact KAWA API takes a compactness instance even for positivity.
Use its closed forms and positive volumes on general complex manifolds.
The density here is that of ωⁿ/n!, in the same holomorphic volume frames.
-/

public section

namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}

/-- Strict positivity of a closed real (1,1)-form, including on noncompact spaces. -/
@[expose] def IsPositiveForm (w : ↥(closedForms n X)) : Prop :=
  ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ, v ≠ 0 →
    0 < w.val e z ![v, Complex.I • v]

namespace IsPositiveForm

theorem posDef (hw : IsPositiveForm w) (e : Chart n X) {z : Fin n → ℂ}
    (hz : z ∈ e.val.target) : (metricMatrix w e z).PosDef :=
  (positive_iff_posDef (metricMatrix_isHermitian w e hz)
    (metricMatrix_eval w e hz)).mp (hw e z hz)

theorem det_pos (hw : IsPositiveForm w) (e : Chart n X) {z : Fin n → ℂ}
    (hz : z ∈ e.val.target) : 0 < (metricMatrix w e z).det.re :=
  (Complex.pos_iff.mp (hw.posDef e hz).det_pos).1

theorem smul (hw : IsPositiveForm w) {a : ℝ} (ha : 0 < a) : IsPositiveForm (a • w) :=
  fun e z hz v hv ↦ mul_pos ha (hw e z hz v hv)

/-- Volume density of the metric divided by the factorial in the top wedge. -/
@[expose] noncomputable def volume (hw : IsPositiveForm w) : PositiveVolume n X := by
  classical
  refine ⟨fun e z ↦ if z ∈ e.val.target then (metricMatrix w e z).det.re else 0,
    fun _ _ hz ↦ ite_eq_right hz, ?_, ?_, ?_⟩
  · intro e z hz
    rw [ite_eq_left hz]
    exact hw.det_pos e hz
  · intro e z hz
    have h : ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y).det.re) z :=
      Complex.reCLM.contDiff.contDiffAt.comp z (metricMatrix_det_contDiffAt w e hz)
    exact h.congr_of_eventuallyEq ((e.val.open_target.eventually_mem hz).mono
      fun _ hy ↦ ite_eq_left hy)
  · intro e f z hz hx
    rw [ite_eq_left hz, ite_eq_left (f.val.map_source hx), metricMatrix_det_change_complex w e f hz hx,
      Complex.re_ofReal_mul]
    rfl

theorem volume_apply (hw : IsPositiveForm w) (e : Chart n X) {z : Fin n → ℂ}
    (hz : z ∈ e.val.target) : hw.volume.density e z = (metricMatrix w e z).det.re := by
  simp only [volume, ite_eq_left hz]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The Ricci form of the Kähler metric, defined by its volume density. -/
@[expose] noncomputable def ricci (hw : IsPositiveForm w) : ↥(closedForms n X) :=
  ricciVolume hw.volume

theorem ricci_apply (hw : IsPositiveForm w) (e : Chart n X) {z : Fin n → ℂ}
    (hz : z ∈ e.val.target) :
    hw.ricci.val e z = -localDDC (fun y ↦ Real.log (metricMatrix w e y).det.re) z := by
  rw [ricci, ricciVolume_apply _ e hz]
  exact congrArg Neg.neg (localDDC_congr ((e.val.open_target.eventually_mem hz).mono
    fun _ hy ↦ congrArg Real.log (hw.volume_apply e hy)))

/-- Normalizing the soliton constant by scaling the metric leaves Ricci unchanged. -/
theorem ricci_smul (hw : IsPositiveForm w) {a : ℝ} (ha : 0 < a) :
    (hw.smul ha).ricci = hw.ricci := by
  apply closedForm_ext
  intro e z hz
  have he : (fun y ↦ Real.log (metricMatrix (a • w) e y).det.re) =ᶠ[𝓝 z]
      fun y ↦ Real.log (a ^ n) + Real.log (metricMatrix w e y).det.re := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [metricMatrix_smul, Matrix.det_smul_of_tower, Fintype.card_fin, Complex.smul_re,
      smul_eq_mul, Real.log_mul (pow_pos ha _).ne' (hw.det_pos e hy).ne']
  rw [(hw.smul ha).ricci_apply e hz, hw.ricci_apply e hz, localDDC_congr he,
    localDDC_const_add _ (fun y ↦ Real.log (metricMatrix w e y).det.re)]

variable [CompactSpace X] [T2Space X]

theorem iff_isKahler : IsPositiveForm w ↔ IsKahler w := Iff.rfl

/-- In the compact case the normalized and unnormalized volume constructions
give exactly the same global closed form. -/
theorem ricci_eq (hw : IsPositiveForm w) : hw.ricci = ricciForm w hw := by
  apply closedForm_ext
  intro e z hz
  rw [hw.ricci_apply e hz, ricciForm_apply hw e hz]

end IsPositiveForm
end LeanGeometry.Kahler
