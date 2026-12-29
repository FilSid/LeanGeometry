module

public import LeanGeometry.Bridges.Kahler.DriftComparisonCoordinateFlow
import LeanGeometry.Bridges.Kahler.PrimitiveFibers
import LeanGeometry.Bridges.Kahler.ShrinkerCountable
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Bridges.Kahler.GradientFlow
import LeanGeometry.Geometry.Kahler.GradientMonotonicity

/-! # Uniform control of homogeneous maps along the original shrinker flow

The real index estimate supplies compact sublevels of the unshifted
potential. Completeness gives the countable cover and the regularity of
the flow. No finiteness hypothesis on a weighted integral is needed.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set
open scoped ContDiff Manifold

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- A finite homogeneous holomorphic map on a complete shrinker with
nonnegative Ricci curvature has locally uniform differential bounds in
the rescaled metrics, with the original positive scale. -/
theorem IsKahlerRicciShrinker.homogeneous_differential_bound
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {h : X → Fin m → ℂ}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (h ∘ e.val.symm) z (hs.positive.chartGradient f e z) i =
        (rate i : ℂ) * h (e.val.symm z) i)
    {K : Set X} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
      ∀ v t, 0 ≤ t → ‖fderiv ℂ (h ∘ e.val.symm) z v‖ ^ 2 ≤
        C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re := by
  let := hs.complete.sigmaCompactSpace
  obtain ⟨Ψ, -, hΨ, hreg⟩ := hs.exists_gradient_flow hR
  have he := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
  subst Ψ
  have hS := hs.positive.scalar_nonneg_of_ricci_nonneg hR
  exact hs.homogeneous_differential_le_rescaled_on_compact Φ hγ
    (fun t e q z hz hx ↦ (hreg t e q z hz hx).1.differentiableAt (by simp))
    (hs.isCompact_sublevel hS) hS hh rate hRate hK

end LeanGeometry.Kahler
