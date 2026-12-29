module

import LeanGeometry.KahlerRicciFlow.HeatDomain
import Mathlib.Util.AssertNoSorry

namespace KAWA

open Set Filter LeanGeometry Matrix
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 2600000

universe u
local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

-- A common dilation, trial, chart family and larger open subcharts.
-- Check the existence hypothesis for arbitrary forcing and zero initial data,
-- followed by the actual time derivative and positivity of one solution.
example {w₀ : ↥(closedForms n X)} (h₀ : IsKahler w₀) :
    ∃ (c : ℝ) (hc : 0 < c) (s : Finset X) (e : X → Chart n X) (K U : X → Set (Fin n → ℂ)),
      (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
        IsCompact (closure (U i))) ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) ∧
      (∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i)) ∧
      ∃ S : ℝ, 1 < S ∧ ∃ ψ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S ∧ ψ 0 = 0 ∧
        let g := fun t : ℝ ↦ c • w₀ + t • (-ricciForm w₀ h₀) + ddC n X (ψ t)
        let Ω := kahlerVolume (c • w₀) (h₀.smul hc)
        let H : X × ℝ → ℝ := fun p ↦ derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 -
          kahlerLog (g p.2) Ω p.1
        (∀ t ∈ Ico 0 S, IsKahler (g t)) ∧ SmoothScalarFamily (n := n) H S ∧
        (∀ x, H (x,0) = 0) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          let A := fun p : ChartPoints s K ↦ metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
          (∀ r : ↥(chartForcing s e K α), ∃ u : ↥(potentialDomain s e K U α),
            ∀ p : ChartPoints s K, u.val.2.1.val.1 (chartPoint e p) -
              ((A p)⁻¹ * chartLevi (fun x ↦ potentialValue u (x,p.2.val.1))
                (e p.1) p.2.val.2).trace.re = r.val.1 (chartPoint e p)) →
          ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ u : ↥(potentialDomain s e K U α),
            (∀ x, ψ 0 x + potentialValue u (x,0) = 0) ∧
            ∀ p : ChartPoints s K,
              let x := (chartPoint e p).1
              let t := p.2.val.1
              let Y := chartLevi (fun y ↦ potentialValue u (y,t)) (e p.1) p.2.val.2
              (A p + Y).PosDef ∧ (t ≤ ε →
                HasDerivWithinAt (fun r ↦ ψ r x + potentialValue u (x,r))
                  (kahlerLog (g t) Ω x + Real.log ((A p + Y).det.re / (A p).det.re))
                  (Icc 0 ε) t) :=
  exists_scalar_of_linear_heat h₀

end KAWA

assert_no_sorry KAWA.exists_scalar_of_linear_heat
