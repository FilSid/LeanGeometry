module

import LeanGeometry.KahlerRicciFlow.MetricPerturbation
import Mathlib.Util.AssertNoSorry

open KAWA Set Filter Matrix
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {K : X → Set (Fin n → ℂ)} {α : ℝ} {e : X → Chart n X}
  {S : ℝ} {w : ℝ → ↥(closedForms n X)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "P" => ChartPoints s K

variable (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (B : ChartPoints s K → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥(chartPieces s K α), ∀ u p,
      (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im)
    (hherm : ∀ (p : ChartPoints s K) (u : E), (B p u).IsHermitian)

include hw hS hp hK hb hherm

example : ∀ᶠ u in 𝓝 (0 : E), ∀ p : P,
    (metricMatrix (w p.2.val.1) (e p.1) p.2.val.2 + B p u).PosDef :=
  hw.eventually_posDef_add hS hp hK B hb hherm

-- One radius works simultaneously for the inverse matrices in the linearization.
example : ∃ r : ℝ, 0 < r ∧ ∀ u : E, ‖u‖ < r → ∀ p : P,
    ((metricMatrix (w p.2.val.1) (e p.1) p.2.val.2 + B p u)⁻¹).PosDef := by
  obtain ⟨r,hr,hsub⟩ := Metric.eventually_nhds_iff.mp
    (hw.eventually_posDef_add hS hp hK B hb hherm)
  exact ⟨r,hr,fun u hu p ↦ (hsub (y := u) (by rwa [dist_zero_right]) p).inv⟩

assert_no_sorry KAWA.SmoothMetricFamily.eventually_posDef_add
