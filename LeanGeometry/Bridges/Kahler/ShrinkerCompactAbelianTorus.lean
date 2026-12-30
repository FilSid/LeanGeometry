module

public import LeanGeometry.Bridges.Kahler.ShrinkerKillingFlow
public import LeanGeometry.Topology.CompactAbelianTorus
import LeanGeometry.Geometry.Kahler.HolomorphicSmallSubgroup

/-! # The compact torus of the rotated gradient flow

The closure in the isometry group of the shrinker is a finite product of circles. The
continuous homomorphism into that product has dense image, and acting by its values
recovers the original flow, with the original parameter.
-/

public section
namespace LeanGeometry

open KAWA Set
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

/-- The compact closure of a holomorphic isometric flow with connected abelian time
group is a torus. -/
theorem isometricFlowClosure.exists_continuousMulEquiv_pi_circle {n : ℕ} {T X : Type*}
    [TopologicalSpace T] [AddCommGroup T] [ConnectedSpace T] [EMetricSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [ConnectedSpace X]
    (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t)) (hh : ∀ t, ContMDiff I(n) I(n) ω (Φ t))
    (hc : CompactSpace (isometricFlowClosure Φ hi)) :
    ∃ m : ℕ, Nonempty (isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) :=
  exists_continuousMulEquiv_pi_circle_of_no_small_subgroups
    (isometricFlowClosure.no_small_subgroups (n := n) Φ hi hh)

namespace Kahler.IsKahlerRicciShrinker

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- The rotated gradient of the potential of a complete connected Kähler–Ricci shrinker
generates a dense one-parameter subgroup of a compact torus of holomorphic isometries
preserving the potential. The torus is the actual isometric closure of that flow. -/
theorem exists_rotated_gradient_torus (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)),
      ContMDiff (𝓘(ℝ).prod (realEuclideanModel n)) (realEuclideanModel n) ∞
        (Function.uncurry Φ) ∧
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      CompactSpace (isometricFlowClosure Φ hi) ∧
      (∀ g : isometricFlowClosure Φ hi, ContMDiff I(n) I(n) ω (fun x : X ↦ g • x) ∧
        ∀ x : X, f (g • x) = f x) ∧
      ∃ (m : ℕ) (e : isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle))
        (ρ : Multiplicative ℝ →ₜ* (Fin m → Circle)),
        DenseRange ρ ∧ (∀ t, e.symm (ρ t) = isometricFlowClosure.time Φ hi t) ∧
        ∀ t x, e.symm (ρ t) • x = Φ t.toAdd x := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, hsm, hγ, hh, hc, he⟩ := hs.exists_isometric_rotated_gradient_flow
  obtain ⟨m, ⟨e⟩⟩ :=
    isometricFlowClosure.exists_continuousMulEquiv_pi_circle (n := n) Φ hi hh hc
  let ρ : Multiplicative ℝ →ₜ* (Fin m → Circle) :=
    ⟨e.toMulEquiv.toMonoidHom.comp (isometricFlowClosure.time Φ hi),
      e.continuous.comp (isometricFlowClosure.continuous_time Φ hi)⟩
  have hd : DenseRange ρ :=
    e.surjective.denseRange.comp (isometricFlowClosure.denseRange_time Φ hi) e.continuous
  have ht (t) : e.symm (ρ t) = isometricFlowClosure.time Φ hi t := e.symm_apply_apply _
  refine ⟨Φ, hi, hsm, hγ, hc, fun g ↦
    ⟨isometricFlowClosure.contMDiff_smul (n := n) Φ hi hh g, he g⟩, m, e, ρ, hd, ht, ?_⟩
  intro t x
  rw [ht, isometricFlowClosure.time_smul]

end Kahler.IsKahlerRicciShrinker
end LeanGeometry
