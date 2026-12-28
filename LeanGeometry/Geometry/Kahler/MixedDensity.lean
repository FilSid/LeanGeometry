module

public import LeanGeometry.Geometry.Kahler.MixedDetPositive
public import LeanGeometry.Geometry.Kahler.MixedDetTransform
public import LeanGeometry.Geometry.Kahler.RicciDensity

/-! # A mixed top wedge relative to a Kähler volume

Divide the normalized mixed coefficient by the determinant of a fixed
metric. Both coefficients transform by the same Jacobian. The density
is multilinear in the closed real forms, including nonpositive factors.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Equiv
open scoped ContDiff Manifold Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The density of the product of the factors divided by `n!` relative
to the Riemannian volume of the reference metric. -/
@[expose] noncomputable def mixedDensity (w : ↥(closedForms n X)) :
    (Fin n → ↥(closedForms n X)) →ₘₗ[ℝ] X → ℝ :=
  MultilinearMap.pi fun x ↦
    let e := achart V x
    let z := e.val x
    let ev : ↥(closedForms n X) →ₗ[ℝ] Mat :=
      { toFun := fun b ↦ metricMatrix b e z
        map_add' := fun a b ↦ metricMatrix_add a b e z
        map_smul' := fun c b ↦ metricMatrix_smul c b e z }
    let re : ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun b ↦ b.re / (metricMatrix w e z).det.re
        map_add' := fun _ _ ↦ add_div _ _ _
        map_smul' := fun c b ↦ by
          simp only [Complex.smul_re, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
    re.compMultilinearMap ((mixedDet.restrictScalars ℝ).compLinearMap fun _ ↦ ev)

theorem mixedDensity_apply (w : ↥(closedForms n X)) (A : Fin n → ↥(closedForms n X)) (x : X) :
    let e := achart V x
    let z := e.val x
    mixedDensity w A x = (mixedDet (fun i ↦ metricMatrix (A i) e z)).re /
      (metricMatrix w e z).det.re := rfl

theorem mixedDensity_perm (w : ↥(closedForms n X)) (A : Fin n → ↥(closedForms n X))
    (σ : Perm (Fin n)) :
    mixedDensity w (A ∘ σ) = mixedDensity w A := by
  funext x
  let e := achart V x
  let H := fun i ↦ metricMatrix (A i) e (e.val x)
  exact congrArg (fun z : ℂ ↦ z.re / (metricMatrix w e (e.val x)).det.re) (mixedDet_perm H σ)

namespace IsPositiveForm

variable {w : ↥(closedForms n X)}

/-- Ratio formula in any chart containing a given point. -/
theorem mixedDensity_chart (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    mixedDensity w A (e.val.symm z) =
      (mixedDet (fun i ↦ metricMatrix (A i) e z)).re / (metricMatrix w e z).det.re := by
  let x := e.val.symm z
  let f := achart V x
  have hx : e.val.symm z ∈ f.val.source := mem_chart_source _ _
  let J := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
  have hdet := metricMatrix_det_change_complex w e f hz hx
  have hJ : Complex.normSq J.det ≠ 0 := by
    intro h
    apply (hw.posDef e hz).det_pos.ne'
    rw [hdet, show Complex.normSq _ = 0 from h, Complex.ofReal_zero, zero_mul]
  have he (i : Fin n) : metricMatrix (A i) e z =
      Jᴴ * metricMatrix (A i) f (f.val x) * J := metricMatrix_change (A i) e f hz hx
  rw [funext he, mixedDet_conjTranspose_mul_mul, hdet, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_div_mul_left _ _ hJ]
  rfl

/-- No compactness or sign condition on the mixed factors is required. -/
theorem mixedDensity_continuous (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X)) :
    Continuous (mixedDensity w A) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hM : ContDiffAt ℝ ∞ (fun y ↦ mixedDet (fun i ↦ metricMatrix (A i) e y)) (e.val x) := by
    simp only [mixedDet_apply, topWedgeCoeff]
    apply ContDiffAt.div_const
    exact ContDiffAt.sum fun τ _ ↦ ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
      (contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
        metricMatrix_entry_smooth (A i) e hz (σ i) (τ i)))
  have hD := (metricMatrix_det_contDiffAt w e hz).continuousAt
  apply (((Complex.continuous_re.continuousAt.comp hM.continuousAt).div
    (Complex.continuous_re.continuousAt.comp hD) (hw.det_pos e hz).ne').comp
      (e.val.continuousAt hx)).congr
  filter_upwards [e.val.open_source.eventually_mem hx] with y hy
  have h := hw.mixedDensity_chart A e (e.val.map_source hy)
  rw [e.val.left_inv hy] at h
  exact h.symm

theorem mixedDensity_self (hw : IsPositiveForm w) (x : X) :
    mixedDensity w (fun _ : Fin n ↦ w) x = 1 := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  rw [mixedDensity_apply, mixedDet_const, div_self (hw.det_pos e (e.val.map_source hx)).ne']

/-- Positive semidefinite factors give a nonnegative mixed density. -/
theorem mixedDensity_nonneg (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (hA : ∀ i (e : Chart n X) z, z ∈ e.val.target → (metricMatrix (A i) e z).PosSemidef)
    (x : X) : 0 ≤ mixedDensity w A x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  exact div_nonneg (Complex.le_def.mp (mixedDet_nonneg fun i ↦ hA i e _ hz)).1
    (hw.det_pos e hz).le

end IsPositiveForm
end LeanGeometry.Kahler
