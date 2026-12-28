module

public import LeanGeometry.Bridges.Kahler.ShrinkerLimit
public import LeanGeometry.Geometry.Kahler.PrimitiveHessian
import LeanGeometry.Geometry.Kahler.RescaledPrimitive
import Mathlib.Tactic.Ring

/-! # A common limit for the normalized potential and the metric primitives

The global holomorphic gradient flow of Xu–Zhang §3 gives an explicit
C² primitive for the change of the Kähler form. Its local uniform limit
is the homogeneous potential divided by the shrinker scale.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker
open KAWA Set Real Filter Metric Topology
open scoped Manifold ContDiff NNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- One choice of the shift and the flow gives the primitive identity
on each chart together with local uniform convergence. -/
theorem exists_primitive_limit (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ),
      let F (t : ℝ) (x : X) := exp (-2 * a * t) * (f (Φ t x) + b)
      let U (s : ℝ) (x : X) := 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b)
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z)) ∧
      Continuous G ∧ TendstoLocallyUniformly F G atTop ∧
      TendstoLocallyUniformly U (fun x ↦ G x / a) atTop ∧
      (∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
        ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
          exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
            exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v]) ∧
      (∀ x, Antitone (fun t ↦ F t x)) ∧
      (∀ x, 0 ≤ G x ∧ ∀ t, G x ≤ F t x) ∧
      (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ ball z r ⊆ e.val.target ∧
          LipschitzOnWith K (G ∘ e.val.symm) (ball z r) ∧
          ∀ t : ℝ, 0 ≤ t → LipschitzOnWith K (F t ∘ e.val.symm) (ball z r)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
        let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
        Antitone H ∧ ∀ t, 0 ≤ H t ∧ HasDerivAt H (-2 * exp (-2 * a * t) *
          pullbackPairing hs.positive.ricci (Φ t) e z v (Complex.I • v)) t := by
  obtain ⟨b,Φ,G,hγ,hreg,hG,hlim,hanti,hlo,hscale,hlip,hpair⟩ := hs.exists_rescaled_limit hR
  refine ⟨b,Φ,G,hγ,hreg,hG,hlim,?_,hs.positive.rescaled_pullback_eq f Φ hγ hreg a b,
    hanti,hlo,hscale,hlip,hpair⟩
  let F (t : ℝ) (x : X) := exp (-2 * a * t) * (f (Φ t x) + b)
  have hx (t : ℝ) : Continuous (F t) :=
    continuous_const.mul ((f.contMDiff.continuous.comp
      (Φ.continuous continuous_const continuous_id)).add continuous_const)
  have ht (x : X) : Continuous (fun t ↦ F t x) :=
    (continuous_const.mul continuous_id).rexp.mul ((f.contMDiff.continuous.comp
      (Φ.continuous continuous_id continuous_const)).add continuous_const)
  have h := tendstoLocallyUniformly_rescaled_primitive hs.scale_pos hx ht hanti hG
    fun x ↦ (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have he (t : ℝ) (x : X) : exp (2 * a * t) * F t x = f (Φ t x) + b := by
    unfold F
    rw [← mul_assoc, ← exp_add, show 2 * a * t + -2 * a * t = 0 by ring, exp_zero, one_mul]
  simp only [he] at h
  exact h

end LeanGeometry.Kahler.IsKahlerRicciShrinker
