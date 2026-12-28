module

public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Matrix variation of the transported metric

The derivative uses a single pullback for both the metric and the
Hessian. No curvature assumption or choice of soliton scale enters.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set Complex
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The rescaled matrix along a gradient flow has derivative twice the
rescaled complex Hessian minus twice the scale times the matrix. -/
theorem IsPositiveForm.hasDerivAt_rescaledMetricMatrix (hw : IsPositiveForm w)
    (f : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (a : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (t : ℝ) :
    HasDerivAt (rescaledMetricMatrix w Φ a e z)
      ((2 : ℝ) • rescaledMetricMatrix (ddC n X f) Φ a e z t -
        (2 * a) • rescaledMetricMatrix w Φ a e z t) t := by
  let D := ddC n X f
  let W := fun (b : ↥(closedForms n X)) (u v : V) s ↦
    Real.exp (-2 * a * s) * pullbackPairing b (Φ s) e z u v
  have hd (u v : V) : HasDerivAt (W w u v)
      (2 * W D u v t - 2 * a * W w u v t) t := by
    convert ((hasDerivAt_id' t).const_mul (-2 * a)).exp.mul
      (hw.hasDerivAt_pullbackPairing f Φ hγ hreg e hz u v t) using 1
    dsimp only [W,D]
    ring
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  let u : V := Pi.single i 1
  let v : V := Pi.single j 1
  have he (b : ↥(closedForms n X)) (s : ℝ) :
      rescaledMetricMatrix b Φ a e z s i j =
        (W b u (I • v) s / 2 : ℝ) + (W b u v s / 2 : ℝ) * I := by
    have h₁ := (rescaledMetricMatrix_eval b Φ a e z s).2 u (I • v)
    have h₂ := (rescaledMetricMatrix_eval b Φ a e z s).2 u v
    simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im, u, v,
      Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one] at h₁ h₂
    change W b u (I • v) s = _ at h₁
    change W b u v s = _ at h₂
    rw [h₁,h₂]
    apply Complex.ext <;> simp
  simp only [Matrix.sub_apply,Matrix.smul_apply,he]
  convert ((hd u (I • v)).div_const 2).ofReal_comp.add
    (((hd u v).div_const 2).ofReal_comp.mul_const I) using 1
  simp only [ofReal_sub,ofReal_div,ofReal_mul,ofReal_ofNat,Complex.real_smul]
  ring

end LeanGeometry.Kahler
