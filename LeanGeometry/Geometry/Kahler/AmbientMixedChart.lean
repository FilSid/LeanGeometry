module

public import LeanGeometry.Geometry.Kahler.AmbientMixed
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Tensoriality of complex ambient tests

For any tuple of constant ambient matrices the pullback on each
overlap transforms by the same congruence as the intrinsic free slot.
The common Jacobian cancels against the metric volume.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Filter
open scoped Manifold ContDiff Topology ComplexOrder

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin d → ℂ)
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "MatV" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

/-- Expression of the complex density in an arbitrary chart.
The input matrices need not be Hermitian. -/
theorem ambientMixedDensity_chart (hw : IsPositiveForm w) (A : ↥(closedForms (n + 1) X))
    (p : X → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (B : Fin n → Mat) (e : Chart (n + 1) X) {z : V} (hz : z ∈ e.val.target) :
    let J := LinearMap.toMatrix' (fderiv ℂ (p ∘ e.val.symm) z).toLinearMap
    ambientMixedDensity w A p B (e.val.symm z) =
      mixedDet (Fin.cons (metricMatrix A e z) (fun i ↦ Jᴴ * B i * J)) /
        (metricMatrix w e z).det.re := by
  intro J
  let x := e.val.symm z
  let f := achart V x
  have hx : x ∈ f.val.source := mem_chart_source _ _
  let K := LinearMap.toMatrix' (fderiv ℂ (p ∘ f.val.symm) (f.val x)).toLinearMap
  let H := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
  have hdet := metricMatrix_det_change_complex w e f hz hx
  have hH : (Complex.normSq H.det : ℂ) ≠ 0 := by
    intro h
    apply (hw.posDef e hz).det_pos.ne'
    rw [hdet, show (Complex.normSq _ : ℂ) = 0 from h, zero_mul]
  have hJ : J = K * H := by
    have he : p ∘ e.val.symm =ᶠ[𝓝 z] (p ∘ f.val.symm) ∘ (f.val ∘ e.val.symm) := by
      filter_upwards [(e.val.continuousAt_symm hz).eventually
        (f.val.open_source.eventually_mem hx)] with y hy
      simp only [Function.comp_apply, f.val.left_inv hy]
    have hk := ((hp f _ (f.val.map_source hx)).differentiableAt (by simp)).hasFDerivAt
    have hh := ((chart_change_contDiffAt e f hz hx).differentiableAt (by simp)).hasFDerivAt
    have hd := (hk.comp z hh).congr_of_eventuallyEq he
    unfold J
    rw [hd.fderiv]
    exact LinearMap.toMatrix'_comp _ _
  let C : Fin (n + 1) → MatV := Fin.cons (metricMatrix A f (f.val x)) (fun i ↦ Kᴴ * B i * K)
  have hC : Fin.cons (metricMatrix A e z) (fun i ↦ Jᴴ * B i * J) =
      fun i ↦ Hᴴ * C i * H := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [C, Fin.cons_zero]
      exact metricMatrix_change A e f hz hx
    · simp only [C, Fin.cons_succ, hJ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change mixedDet C / (metricMatrix w f (f.val x)).det.re = _
  rw [hC, mixedDet_conjTranspose_mul_mul, hdet, Complex.re_ofReal_mul,
    Complex.ofReal_mul, mul_div_mul_left _ _ hH]

end LeanGeometry.Kahler.IsPositiveForm
