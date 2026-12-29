module

import LeanGeometry.KahlerRicciFlow.TimeGraph
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set Filter
open scoped Topology BoundedContinuousFunction

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ}
local notation "G" => (chartForcing s e K α)
local notation "W" => ((X × ↥J) →ᵇ ℝ)
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)

example
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) {u : ℕ → W} {v : ℕ → G} {f : W} {g : G}
    (hu : Tendsto u atTop (𝓝 f)) (hv : Tendsto v atTop (𝓝 g))
    (h : ∀ k x, u k (x,clip 0) = 0 ∧ ∀ t : ↥J,
      HasDerivWithinAt (fun r ↦ u k (x,clip r)) ((v k).val.1 (x,t)) J t.val) :
    ∀ x, f (x,clip 0) = 0 ∧ ∀ t : ↥J,
      HasDerivWithinAt (fun r ↦ f (x,clip r)) (g.val.1 (x,t)) J t.val :=
  tendsto_chartForcing_deriv hc hα hu hv h

end KAWA

assert_no_sorry KAWA.tendsto_chartForcing_deriv
