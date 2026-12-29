module

import LeanGeometry.Bridges.Kahler.DiracRellichDerivative
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local notation "V" => (Fin n → ℂ)
private local instance : MeasurableSpace X := borel X

example (μ : Measure V) [μ.IsAddHaarMeasure] (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hKt : K ⊆ e.val.target) :
    ∃ c > (0 : ℝ), ∀ u : PolySection hw f,
      c * (∑ p : Fin n × Finset (Fin n), ∫ z in K,
        ‖wirtingerBar (u.coeff e) z (Pi.single p.1 1) p.2‖ ^ 2 ∂μ) ≤
        ∫ x, (u.barPair u x).re ∂(hw.weightedVolume f) :=
  PolySection.exists_barPair_chart_lower_bound μ e hK hKt

assert_no_sorry LeanGeometry.Kahler.PolySection.exists_barPair_chart_lower_bound
