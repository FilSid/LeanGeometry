module

public import LeanGeometry.Geometry.Kahler.FiberVarianceLocalization
public import LeanGeometry.Geometry.Complex.RealModel
public import Mathlib.Analysis.Distribution.TestFunction

/-! # Euclidean test functions on a Kähler fiber

Distributional tests use the Euclidean norm on the coordinate vector
space. The real model equivalence transports their support as well as
their values before extension to the manifold.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

/-- Extend a real Euclidean distributional test to a smooth complex
manifold test using the canonical identification of chart coordinates. -/
theorem exists_euclidean_chart_test (e : Chart n X) {U : Opens E}
    (hU : (U : Set E) ⊆ (euclideanModelEquiv n) '' e.val.target) (η : 𝓓(U, ℝ)) :
    ∃ u : FunC,
      (∀ z ∈ e.val.target,
        (u : X → ℂ) ∘ e.val.symm =ᶠ[𝓝 z]
          Complex.ofRealCLM ∘ (η : E → ℝ) ∘ euclideanModelEquiv n) ∧
      (∀ x ∉ e.val.symm '' ((euclideanModelEquiv n) ⁻¹' tsupport η),
        (u : X → ℂ) =ᶠ[𝓝 x] 0) := by
  let q := euclideanModelEquiv n
  let φ : V → ℂ := Complex.ofRealCLM ∘ (η : E → ℝ) ∘ q
  have hsupp : Function.support φ = q ⁻¹' Function.support (η : E → ℝ) := by
    ext z
    change (Complex.ofReal (η (q z)) ≠ 0) ↔ η (q z) ≠ 0
    exact not_congr Complex.ofReal_eq_zero
  have ht : tsupport φ = q ⁻¹' tsupport η := by
    change closure (Function.support φ) = q ⁻¹' closure (Function.support (η : E → ℝ))
    rw [hsupp]
    exact (q.toHomeomorph.preimage_closure _).symm
  have hc : HasCompactSupport φ := by
    change IsCompact (tsupport φ)
    rw [ht]
    exact q.toHomeomorph.isCompact_preimage.mpr η.hasCompactSupport
  have hs : tsupport φ ⊆ e.val.target := by
    rw [ht]
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hU (η.tsupport_subset hz)
    exact q.injective hyz ▸ hy
  have hφ : ContDiff ℝ ∞ φ :=
    Complex.ofRealCLM.contDiff.comp (η.contDiff.comp q.contDiff)
  obtain ⟨u, hu, hu₀⟩ := exists_chart_test e hφ hc hs
  exact ⟨u, hu, by simpa only [ht] using hu₀⟩

end LeanGeometry.Kahler
