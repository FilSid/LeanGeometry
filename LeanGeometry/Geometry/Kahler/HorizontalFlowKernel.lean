module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import LeanGeometry.Geometry.Kahler.RicciDensity
import LeanGeometry.Geometry.Kahler.HorizontalHessianFlow
import Mathlib.Topology.Algebra.Order.Field

/-! # Kernels of pullbacks at backward flow limits

Along a gradient flow with potential of weight two, the pullback of the
ambient form converges backwards to the ambient form minus the complex
Hessian. At an endpoint with convergent spatial derivatives, the kernel
of its differential is the fixed space of the raised Hessian.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- If the pullback of a positive form is the difference of a positive form
and a closed real (1,1) form, the differential vanishes exactly on the
fixed space of the raised second form. -/
theorem IsPositiveForm.map_eq_zero_iff_mulVec_eq_of_pullback_sub
    {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
    {g : ↥(closedForms m Y)} (hw : IsPositiveForm w) (hg : IsPositiveForm g)
    (b : ↥(closedForms n X)) (e : Chart n X) (q : Chart m Y) {z : V} {y : Fin m → ℂ}
    (hz : z ∈ e.val.target) (hy : y ∈ q.val.target)
    (D : V →L[ℂ] (Fin m → ℂ))
    (h : ∀ u v, g.val q y ![D u, D v] = w.val e z ![u,v] - b.val e z ![u,v])
    (v : V) : D v = 0 ↔ ((metricMatrix w e z)⁻¹ * metricMatrix b e z) *ᵥ v = v := by
  let A := metricMatrix w e z
  let B := metricMatrix b e z
  let P := A⁻¹ * B
  have hAP : A * P = B :=
    A.mul_nonsing_inv_cancel_left B ((Matrix.isUnit_iff_isUnit_det _).mp (hw.posDef e hz).isUnit)
  have hPA : Pᴴ * A = B := by
    simpa only [conjTranspose_mul, (metricMatrix_isHermitian w e hz).eq,
      (metricMatrix_isHermitian b e hz).eq, A, B] using congrArg Matrix.conjTranspose hAP
  have he (u : V) : g.val q y ![D v,D u] = w.val e z ![v - P *ᵥ v,u] := by
    rw [h, metricMatrix_eval w e hz, metricMatrix_eval b e hz, metricMatrix_eval w e hz,
      star_sub, sub_dotProduct, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hPA,
      Complex.sub_im]
    ring
  change D v = 0 ↔ P *ᵥ v = v
  constructor
  · intro hD
    by_contra hv
    have hh := he (Complex.I • (v - P *ᵥ v))
    rw [hD, (g.val q y).map_coord_zero (0 : Fin 2) rfl] at hh
    exact (hw e z hz _ (sub_ne_zero.mpr (Ne.symm hv))).ne' hh.symm
  · intro hv
    by_contra hD
    have hh := he (Complex.I • v)
    rw [hv, sub_self, (w.val e z).map_coord_zero (0 : Fin 2) rfl, map_smul] at hh
    exact (hg q y hy _ hD).ne' hh

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- In a chart at a backward limit of the orbit, any limiting complex
linear differential pulls the ambient form back to the ambient form
minus the Hessian of the weight-two potential. -/
theorem IsPositiveForm.pairing_eq_sub_of_tendsto_atBot (hw : IsPositiveForm w)
    (p : FunR) (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    (hp : ∀ t x, p (Ψ t x) = Real.exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target) {y : X} (hq : y ∈ q.val.source)
    (ht : Tendsto (fun t ↦ Ψ t (e.val.symm z)) atBot (𝓝 y)) (D : V →L[ℂ] V)
    (hJ : ∀ v, Tendsto (fun t ↦ fderiv ℂ (q.val ∘ Ψ t ∘ e.val.symm) z v) atBot (𝓝 (D v)))
    (u v : V) :
    w.val q (q.val y) ![D u,D v] = w.val e z ![u,v] - (ddC n X p).val e z ![u,v] := by
  let F (t : ℝ) := q.val ∘ Ψ t ∘ e.val.symm
  have hF : Tendsto (fun t ↦ F t z) atBot (𝓝 (q.val y)) :=
    (q.val.continuousAt hq).tendsto.comp ht
  have hB := ((w.property.2.1 q _ (q.val.map_source hq)).1.continuousAt).tendsto.comp hF
  have hU : Tendsto (fun t ↦ ![fderiv ℂ (F t) z u, fderiv ℂ (F t) z v]) atBot (𝓝 ![D u,D v]) :=
    (hJ u).matrixVecCons ((hJ v).matrixVecCons tendsto_const_nhds)
  have hleft := hB.eval hU
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (show (0 : ℝ) < 2 by norm_num)).2 tendsto_id)
  have hright :
      Tendsto (fun t : ℝ ↦ w.val e z ![u,v] +
        (Real.exp (2 * t) - 1) * (ddC n X p).val e z ![u,v]) atBot
        (𝓝 (w.val e z ![u,v] - (ddC n X p).val e z ![u,v])) := by
    have he : Continuous (fun r : ℝ ↦ w.val e z ![u,v] +
        (r - 1) * (ddC n X p).val e z ![u,v]) :=
      continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
    simpa only [Function.comp_def, zero_sub, zero_add, neg_one_mul, sub_eq_add_neg] using
      he.continuousAt.tendsto.comp hexp
  apply tendsto_nhds_unique hleft (hright.congr' ?_)
  filter_upwards [ht.eventually (q.val.open_source.eventually_mem hq)] with t hqt
  have hc : Continuous (Ψ t) := Ψ.continuous continuous_const continuous_id
  have hdiff := (hd t e q z hz hqt).1.differentiableAt two_ne_zero
  exact (hw.pullbackPairing_of_homogeneous p Ψ hγ hp hd e hz u v t).symm.trans
    (pullbackPairing_apply w hc e q hz hqt hdiff u v)

/-- The differential of the backward endpoint vanishes precisely on
the fixed directions of the raised Hessian of the potential. -/
theorem IsPositiveForm.fderiv_eq_zero_iff_mulVec_eq_of_tendsto_atBot (hw : IsPositiveForm w)
    (p : FunR) (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    (hp : ∀ t x, p (Ψ t x) = Real.exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (R : X → X) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : R (e.val.symm z) ∈ q.val.source)
    (ht : Tendsto (fun t ↦ Ψ t (e.val.symm z)) atBot (𝓝 (R (e.val.symm z))))
    (hJ : ∀ v, Tendsto (fun t ↦ fderiv ℂ (q.val ∘ Ψ t ∘ e.val.symm) z v) atBot
      (𝓝 (fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v))) (v : V) :
    fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v = 0 ↔
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v = v :=
  hw.map_eq_zero_iff_mulVec_eq_of_pullback_sub hw (ddC n X p) e q hz (q.val.map_source hq) _
    (hw.pairing_eq_sub_of_tendsto_atBot p Ψ hγ hp hd e q hz hq ht _ hJ) v

end LeanGeometry.Kahler
