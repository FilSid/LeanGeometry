module
import LeanGeometry.Geometry.Kahler.SubmersionDescent
import LeanGeometry.Bridges.Kahler.GradientFlow
import LeanGeometry.Bridges.Kahler.PrimitiveFibers
import LeanGeometry.Bridges.Kahler.ShrinkerFibration

open KAWA LeanGeometry.Kahler
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

theorem same_gradient_projection_review (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Φ : Flow ℝ X) (π : X → Fin d → ℂ),
      (∀ x, hs.positive.IsGradientCurveOn f (fun t => Φ t x) Set.univ) ∧
      IsProperMap π ∧ Function.Surjective π ∧
      HasAnalyticDescent n π id ∧
      ∃ Ψ : Flow ℝ (Fin d → ℂ), (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
        (∀ t, ContDiff ℂ ω (Ψ t)) ∧
        Ψ = diagonalFlow (fun _ => (a : ℂ)) ∧
        (∀ P : Flow ℝ (Fin d → ℂ), (∀ t x, π (Φ t x) = P t (π x)) → P = Ψ) := by
  obtain ⟨d, Φ, π, _, hγ, hp, ho, hm, _, hsub, hf, _, _, heq, _⟩ :=
    hs.exists_direct_image_submersion hR
  obtain ⟨Φ', _, hγ', hreg⟩ := hs.exists_gradient_flow hR
  have hflow := hs.positive.gradient_flow_eq f Φ Φ' hγ hγ'
  subst Φ'
  obtain ⟨Ψ, ⟨he, hhol, _⟩, _⟩ :=
    existsUnique_descended_analytic_flow_of_submersion hm hsub hf Φ
      (fun t e q z hz hq => (hreg t e q z hz hq).1.differentiableAt (by simp))
  have unique : ∀ P : Flow ℝ (Fin d → ℂ), (∀ t x, π (Φ t x) = P t (π x)) → P = Ψ := by
    intro P hP
    apply Flow.ext
    intro t y
    obtain ⟨x, rfl⟩ := ho y
    exact (hP t x).symm.trans (he t x)
  refine ⟨d, Φ, π, hγ, hp, ho, hasAnalyticDescent_of_holomorphic_submersion hm hsub ho,
    Ψ, he, ?_, (unique _ heq).symm, unique⟩
  exact fun t => contDiff_iff_contDiffAt.mpr fun y => by
    obtain ⟨K, hK, hk⟩ := hhol t y
    exact hK.congr_of_eventuallyEq hk.symm

#print axioms same_gradient_projection_review
