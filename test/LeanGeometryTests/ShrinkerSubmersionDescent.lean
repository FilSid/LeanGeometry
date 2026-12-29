module

import LeanGeometry.Geometry.Kahler.SubmersionDescent
import LeanGeometry.Bridges.Kahler.GradientFlow
import LeanGeometry.Bridges.Kahler.PrimitiveFibers
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import Mathlib.Util.AssertNoSorry

/-! Analytic direct image and flow descent for the same shrinker projection. -/

open LeanGeometry.Kahler KAWA Function Set
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X]

example {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y] [IsManifold I(d) ω Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {π : X → Y} (hπ : ContMDiff I(n) I(d) ω π)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) π x))
    {U : Set Y} (hU : IsOpen U)
    (hf : ∀ y ∈ U, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y}))
    {h : X → E} (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) ∈ U →
      DifferentiableAt ℂ (h ∘ e.val.symm) z) :
    ∃ H : Y → E, ContMDiffOn I(d) 𝓘(ℂ, E) ω H U ∧ EqOn h (H ∘ π) (π ⁻¹' U) ∧
      ∀ G : Y → E, EqOn h (G ∘ π) (π ⁻¹' U) → EqOn G H U :=
  exists_contMDiffOn_factor_of_holomorphic_submersion hπ hs hU hf hh

example {π : X → V(d)} (hπ : ContMDiff I(n) I(d) ω π)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) π x)) (ho : Surjective π) :
    HasAnalyticDescent n π id :=
  hasAnalyticDescent_of_holomorphic_submersion hπ hs ho

example {π : X → V(d)} (hπ : ContMDiff I(n) I(d) ω π)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) π x))
    (hf : ∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y}))
    (Φ : Flow ℝ X)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z) :
    ∃! Ψ : Flow ℝ V(d), (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y, HasHolomorphicGerm id (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π id) :=
  existsUnique_descended_analytic_flow_of_submersion hπ hs hf Φ hΦ

-- Discard the given diagonal equivariance. Recover the descended flow from
-- holomorphicity of the actual gradient flow and compactness of the fibers.
example [T3Space X] [ConnectedSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Φ : Flow ℝ X) (π : X → V(d)),
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      IsProperMap π ∧ Surjective π ∧ regularValues n d π id = univ ∧
      HasAnalyticDescent n π id ∧
      (∀ U : Set V(d), IsOpen U → ∀ h : X → ℂ,
        (∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) ∈ U →
          DifferentiableAt ℂ (h ∘ e.val.symm) z) →
        ∃ H : V(d) → ℂ, ContDiffOn ℂ ω H U ∧ EqOn h (H ∘ π) (π ⁻¹' U) ∧
          ∀ G : V(d) → ℂ, EqOn h (G ∘ π) (π ⁻¹' U) → EqOn G H U) ∧
      ∃! Ψ : Flow ℝ V(d), (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
        (∀ t, ContDiff ℂ ω (Ψ t)) ∧ IsInvariant Ψ (regularValues n d π id) := by
  obtain ⟨d, Φ, π, -, hγ, hp, ho, hm, -, hsub, hc, hu, -⟩ :=
    hs.exists_direct_image_submersion hR
  refine ⟨d, Φ, π, hγ, hp, ho, hu,
    hasAnalyticDescent_of_holomorphic_submersion hm hsub ho, ?_, ?_⟩
  · intro U hU h hh
    obtain ⟨H, hH, he, huniq⟩ :=
      exists_contMDiffOn_factor_of_holomorphic_submersion hm hsub hU (fun y _ ↦ hc y) hh
    exact ⟨H, hH.contDiffOn, he, huniq⟩
  obtain ⟨Φ', -, hγ', hreg⟩ := hs.exists_gradient_flow hR
  have hflow := hs.positive.gradient_flow_eq f Φ Φ' hγ hγ'
  subst Φ'
  obtain ⟨Ψ, ⟨he, hhol, hinv⟩, -⟩ :=
    existsUnique_descended_analytic_flow_of_submersion hm hsub hc Φ
      (fun t e q z hz hq ↦ (hreg t e q z hz hq).1.differentiableAt (by simp))
  refine ⟨Ψ, ⟨he, fun t ↦ contDiff_iff_contDiffAt.mpr fun y ↦ ?_, hinv d⟩, ?_⟩
  · obtain ⟨H, hH, hEq⟩ := hhol t y
    exact hH.congr_of_eventuallyEq hEq.symm
  intro P hP
  apply Flow.ext
  intro t y
  obtain ⟨x, rfl⟩ := ho y
  exact (hP.1 t x).symm.trans (he t x)

assert_no_sorry LeanGeometry.Kahler.exists_contMDiffOn_factor_of_holomorphic_submersion
assert_no_sorry LeanGeometry.Kahler.hasAnalyticDescent_of_holomorphic_submersion
assert_no_sorry LeanGeometry.Kahler.existsUnique_descended_analytic_flow_of_submersion
