module

public import LeanGeometry.Geometry.Kahler.HorizontalHessian
public import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Geometry.Kahler.HorizontalBackwardEndpoint
import LeanGeometry.Geometry.Kahler.HorizontalBackwardHolomorphic

/-! # Backward flow of the normalized limit potential

The limiting projection is the covariant derivative of the normalized
gradient. Its complex linearity and the quadratic growth identity give
a global holomorphic gradient flow with a limit on every backward orbit.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The same smooth potential and projection as in the limiting metric
give a complete holomorphic flow contracting the potential backwards. -/
theorem IsKahlerRicciShrinker.exists_gradient_flow_of_limit
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hs.positive.chartGradient p e) z) ∧
    ∃ Ψ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Ψ) ∧
      (∀ x, hs.positive.IsGradientCurveOn p (fun t ↦ Ψ t x) univ) ∧
      (∀ t x, p (Ψ t x) = Real.exp (2 * t) * p x) ∧
      (∀ x, ∃ y, Tendsto (fun t ↦ Ψ t x) atBot (𝓝 y) ∧ p y = 0) ∧
      ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Ψ t (e.val.symm z) ∈ q.val.source →
        let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z) := by
  have hsq := hs.positive.gradientSq_of_scaled_limit G p hs.scale_pos hp hG
  have ha (e : Chart n X) z (hz : z ∈ e.val.target) :
      ContDiffAt ℂ ω (hs.positive.chartGradient p e) z := by
    apply hs.positive.contDiffAt_chartGradient_of_hessian_rotate p e _ hz
    intro y hy v
    have hH := hs.chartRealCovDeriv_eq_projection_of_limit G p hp hG hP e hy
    dsimp only
    rw [hH, hH, show S (Complex.I • v) = Complex.I • S v from rfl, Matrix.mulVec_smul]
    rfl
  obtain ⟨Ψ,hΨ,hγ,hd⟩ := hs.positive.exists_gradient_flow_of_complete p ha
    (hs.positive.exists_global_gradient_curve_of_gradientSq hs.complete p hsq)
  refine ⟨ha, Ψ, hΨ, hγ, ?_, fun x ↦
    hs.positive.exists_tendsto_atBot_of_gradientSq hs.complete p hsq (hγ x), hd⟩
  intro t x
  simpa only [Ψ.map_zero_apply] using hs.positive.potential_eq_exp_mul_of_gradientSq p hsq
    isOpen_univ ordConnected_univ (mem_univ _) (hγ x) (mem_univ t)

end LeanGeometry.Kahler
