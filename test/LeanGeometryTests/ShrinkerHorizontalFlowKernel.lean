module

import LeanGeometry.Geometry.Kahler.HorizontalFlowKernel
import Mathlib.Util.AssertNoSorry

/-! Check the differential kernel for a pullback across different dimensions
and for the actual limiting map of a homogeneous gradient flow. -/

open LeanGeometry.Kahler KAWA Matrix Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
    {g : ↥(closedForms m Y)} (hw : IsPositiveForm w) (hg : IsPositiveForm g)
    (b : ↥(closedForms n X)) (e : Chart n X) (q : Chart m Y) {z : V} {y : Fin m → ℂ}
    (hz : z ∈ e.val.target) (hy : y ∈ q.val.target)
    (D : V →L[ℂ] (Fin m → ℂ))
    (h : ∀ u v, g.val q y ![D u,D v] = w.val e z ![u,v] - b.val e z ![u,v])
    (v : V) : D v = 0 ↔ ((metricMatrix w e z)⁻¹ * metricMatrix b e z) *ᵥ v = v :=
  hw.map_eq_zero_iff_mulVec_eq_of_pullback_sub hg b e q hz hy D h v

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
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
      (𝓝 (fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v))) :
    let D := fderiv ℂ (q.val ∘ R ∘ e.val.symm) z
    (∀ u v, w.val q (q.val (R (e.val.symm z))) ![D u,D v] =
      w.val e z ![u,v] - (ddC n X p).val e z ![u,v]) ∧
    ∀ v, D v = 0 ↔ ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v = v :=
  ⟨hw.pairing_eq_sub_of_tendsto_atBot p Ψ hγ hp hd e q hz hq ht _ hJ,
    hw.fderiv_eq_zero_iff_mulVec_eq_of_tendsto_atBot p Ψ hγ hp hd R e q hz hq ht hJ⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.map_eq_zero_iff_mulVec_eq_of_pullback_sub
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.pairing_eq_sub_of_tendsto_atBot
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_eq_zero_iff_mulVec_eq_of_tendsto_atBot
