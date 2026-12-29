module

import LeanGeometry.KahlerRicciFlow.TrialHeat
import Mathlib.Util.AssertNoSorry

namespace KAWA



open Set Filter Matrix LeanGeometry
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

universe u v

local notation "slice(" f "," t ")" => (fun y ↦ f (y,t))
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯


section Time

variable {s : Finset X} {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ}

example
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (u : ↥(chartForcing s e K α)) (x : X) :
    Continuous (fun t : ↥J ↦ u.val.1 (x,t)) :=
  chartForcing_continuous_time hc hα u x

example
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (u : ↥(chartForcing s e K α)) (x : X)
    {f : ℝ → ℝ} (hf : ContinuousOn f J)
    (hd : ∀ t : ↥J, 0 < t.val → HasDerivWithinAt f (u.val.1 (x,t)) (Iio t.val) t.val)
    (t : ↥J) : HasDerivWithinAt f (u.val.1 (x,t)) J t.val :=
  chartForcing_hasDerivWithinAt hc hα u x hf hd t


-- Identify the actual initial right derivative, with no extension of
-- the trial or variation to negative time.
example (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (u : ↥(chartForcing s e K α)) (x : X)
    {f : ℝ → ℝ} (hf : ContinuousOn f J)
    (hd : ∀ t : ↥J, 0 < t.val → HasDerivWithinAt f (u.val.1 (x,t)) (Iio t.val) t.val) :
    derivWithin f J 0 = u.val.1 (x,⟨0,left_mem_Icc.mpr zero_le_one⟩) :=
  (chartForcing_hasDerivWithinAt hc hα u x hf hd ⟨0,left_mem_Icc.mpr zero_le_one⟩).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))

end Time

-- One trial must work for the full range of exponents. The conclusion
-- uses the actual time derivative of the sum on the closed short interval
-- and the spatial Hessian of the same variation in every chart.
example {w₀ : ↥(closedForms n X)} (h₀ : IsKahler w₀) :
    ∃ (c : ℝ) (hc : 0 < c) (s : Finset X) (e : X → Chart n X) (K : X → Set (Fin n → ℂ)),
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
          ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
            (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
            (f : E → X × ℝ → ℝ),
            (∀ u, ContinuousOn (f u) (univ ×ˢ J)) →
            (∀ u, (∀ x, ∀ t ∈ J, f u (x,t) = 0) → u = 0) →
            (∀ u, ∀ t ∈ J, ∀ i : Chart n X, ∀ z ∈ i.val.target,
              ContDiffAt ℝ 2 (slice((f u),t) ∘ i.val.symm) z) →
            ∀ T : E →L[ℝ] ↥(chartForcing s e K α),
            (∀ u x, ∀ t : ↥J, 0 < t.val → HasDerivWithinAt (fun r ↦ f u (x,r))
              ((T u).val.1 (x,t)) (Iio t.val) t.val) →
            ∀ I : E →L[ℝ] Z, (∀ u, I u = 0 ↔ ∀ x, f u (x,0) = 0) →
            ∀ B : ChartPoints s K → E →L[ℝ] M,
            (∀ p u, B p u = chartLevi slice((f u),p.2.val.1) (e p.1) p.2.val.2) →
            (∀ i j, ∃ L R : E →L[ℝ] ↥(chartPieces s K α), ∀ u p,
              (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im) →
            let A := fun p : ChartPoints s K ↦ metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
            (∀ r : ↥(chartForcing s e K α), ∀ z : Z, ∃ u, I u = z ∧ ∀ p : ChartPoints s K,
              (T u).val.1 (chartPoint e p) - ((A p)⁻¹ * B p u).trace.re =
                r.val.1 (chartPoint e p)) →
            ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ u : E, (∀ x, ψ 0 x + f u (x,0) = 0) ∧
              ∀ p : ChartPoints s K,
                let x := (chartPoint e p).1
                let t := p.2.val.1
                let Y := chartLevi slice((f u),t) (e p.1) p.2.val.2
                (A p + Y).PosDef ∧ (t ≤ ε →
                  HasDerivWithinAt (fun r ↦ ψ r x + f u (x,r))
                    (kahlerLog (g t) Ω x + Real.log ((A p + Y).det.re / (A p).det.re))
                    (Icc 0 ε) t) :=
  exists_trial_heat_step h₀

end KAWA

assert_no_sorry KAWA.chartForcing_continuous_time
assert_no_sorry KAWA.chartForcing_hasDerivWithinAt
assert_no_sorry KAWA.exists_trial_heat_step
