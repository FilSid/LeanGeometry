module

import LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

open KAWA Matrix Complex Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.exists_background_contraction_bound

example (hb : IsKahler b) (e : Chart n X) {K : Set V}
    (hK : IsCompact K) (hs : K ⊆ e.val.target) {N : ℝ} (hN : 0 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ g : ↥(closedForms n X), IsKahler g → ∀ z ∈ K,
      (∀ v : V, N⁻¹ * b.val e z ![v,I • v] ≤ g.val e z ![v,I • v] ∧
          g.val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
      connectionSquare (metricMatrix g e z) (backgroundContraction b g e z) ≤
        A * (1 + calabiEnergy b g e z) :=
  exists_background_contraction_bound hb e hK hs hN

-- One constant on the whole compact subchart, independent of the initial data,
-- the interval, the time, and the choice of inverse factor.
example (hb : IsKahler b) (e : Chart n X) {K : Set V}
    (hK : IsCompact K) (hs : K ⊆ e.val.target) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w₀ : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X)) (T : ℝ),
      IsKahlerRicciFlow w₀ w T → ∀ t ∈ Ioo (0 : ℝ) T, ∀ hg : IsKahler (w t), ∀ z ∈ K,
        (∀ v : V, N⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
          (w t).val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
        ∀ P : Mat, (metricMatrix (w t) e z)⁻¹ = P * Pᴴ →
        let S := calabiFunction hb hg
        deriv (fun s ↦ calabiEnergy b (w s) e z) t - complexLaplacian hg S (e.val.symm z) ≤
          C * (1 + S (e.val.symm z)) - calabiDissipation b (w t) e z P := by
  obtain ⟨A,hA,H⟩ := exists_background_contraction_bound hb e hK hs hN
  refine ⟨A+1,by positivity,?_⟩
  intro w₀ w T hw t ht hg z hz hc P hP S
  refine (hw.calabi_heat_le_background ht hb hg e (hs hz) hP).trans ?_
  have hbnd := H (w t) hg z hz hc
  rw [← calabiFunction_apply hb hg e (hs hz)] at hbnd
  unfold S
  linarith only [hbnd]
