module

import LeanGeometry.Geometry.Kahler.FiberDensityCurvature
import Mathlib.Util.AssertNoSorry

/-! # Xu–Zhang Lemma 3.3 for translations in one chart -/

open KAWA LeanGeometry.Kahler Filter
open scoped Topology ContDiff Manifold

local notation "V(" n ")" => (Fin n → ℂ)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X]

-- Straightened coordinates, with constant Jacobian and an arbitrary
-- reference density b at the starting point.
example (μ : PositiveVolume n X) (e : Chart n X) {p u : V(n)}
    (hμ : ∀ e z, z ∈ e.val.target →
      ∀ v, 0 ≤ (ricciVolume μ).val e z ![v, Complex.I • v])
    (hz : ∀ s : ℝ, 0 ≤ s → p + s • u ∈ e.val.target)
    (hi : ∀ s : ℝ, 0 ≤ s → ∀ᶠ r : ℝ in 𝓝 0,
      μ.density e (p + s • u + r • (Complex.I • u)) = μ.density e (p + s • u))
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    let h := fun t ↦ Real.log (Real.exp (-a * t) * μ.density e (p + t • u) / b)
    ConcaveOn ℝ (Set.Ici 0) h ∧ ((∃ d, ∀ t ≥ 0, d ≤ h t) → 0 ≤ deriv h 0) := by
  intro h
  let F : ℝ → V(n) → V(n) := fun s z ↦ p + s • u + z
  let J : ℝ → V(n) → ℂ := fun _ _ ↦ 1
  have hc := concaveOn_log_orbitDensity (h := h) (a := a) (e := fun _ ↦ e)
    (F := F) (J := J) (u := u) μ hμ
    (fun s _ ↦ contDiffAt_const.add contDiffAt_id)
    (fun s hs ↦ by simpa only [F, add_zero] using hz s hs)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ one_ne_zero) hb
    (fun s _ ↦ Eventually.of_forall fun r ↦ by
      simp [orbitDensity, F, J, h, add_smul, add_assoc])
    (fun s hs ↦ by simpa [orbitDensity, F, J] using hi s hs)
  exact ⟨hc.1, fun hlow ↦ hc.2 hlow 0 le_rfl⟩

assert_no_sorry LeanGeometry.Kahler.orbitDensity
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_deriv_of_imaginary_invariant
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_deriv_log_orbitDensity
assert_no_sorry LeanGeometry.Kahler.concaveOn_log_orbitDensity
