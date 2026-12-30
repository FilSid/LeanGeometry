module

public import LeanGeometry.Bridges.Kahler.ShrinkerPullbackReductionPotential
public import LeanGeometry.Geometry.Kahler.FlowJacobian

/-! # The two derivatives of the straightened soliton potential

Sun–Zhang (3.13)–(3.15). In a parametrization straightening the
Hamiltonian circle, the matrix traces in the derivatives of the
density potential are precisely the two derivatives of the logarithmic
Jacobian correction. This fixes the constant in (3.12) even when the
straightening is outside the original atlas.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Complex Filter
open scoped ContDiff Topology Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- When the constant vector v generates the circle in the new coordinates,
the imaginary-time derivative of the corrected potential is −2au. -/
theorem fderiv_pullbackReductionPotential (hw : IsPositiveForm w) (f u : FunR)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun x : X ↦ g • x))
    (hf : ∀ (g : Circle) (x : X), f (g • x) = f x)
    (hgen : ∀ (x : X) (q : Chart n X), x ∈ q.val.source →
      HasDerivAt (fun t ↦ q.val (Circle.exp t • x)) (I • hw.chartGradient u q (q.val x)) 0)
    (e : Chart n X) (G : V → V) {z v : V} {a : ℝ} (hz : G z ∈ e.val.target)
    (hG : ContDiffAt ℂ ω G z) (hi : (fderiv ℂ G z).IsInvertible)
    (he : ∀ᶠ p in 𝓝 z, fderiv ℂ G p v = I • hw.chartGradient u e (G p))
    (hm : hw.momentOperator f a u (e.val.symm (G z)) = 0) :
    fderiv ℝ (pullbackReductionPotential w f e G) z v = 0 ∧
    fderiv ℝ (pullbackReductionPotential w f e G) z (I • v) = -2 * a * u (e.val.symm (G z)) := by
  obtain ⟨hη, h₁, h₂⟩ := hw.fderiv_reductionPotential_circle f u hhol hf hgen e hz hm
  obtain ⟨hJ₁, hJ₂⟩ := fderiv_logJacobianNormSq_of_flowBox hG hi (hη.differentiableAt (by simp))
    (v := v) he
  have hP := (hw.reductionPotential_smooth f e hz).differentiableAt (by simp)
  have hd := hG.differentiableAt (by simp)
  have hJ := (contDiffAt_logJacobianNormSq hG hi).differentiableAt (by simp)
  have hc := hd.restrictScalars ℝ
  have h0 : fderiv ℂ G z v = (I • hw.chartGradient u e) (G z) := he.self_of_nhds
  rw [pullbackReductionPotential, fderiv_sub (hP.comp z hc) hJ, fderiv_comp z hP hc,
    hd.fderiv_restrictScalars ℝ]
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul, h0, h₁, h₂, hJ₁, hJ₂, sub_self, true_and]
  ring

end LeanGeometry.Kahler.IsPositiveForm
