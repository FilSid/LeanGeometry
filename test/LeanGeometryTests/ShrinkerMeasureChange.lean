module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureChange
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Filter Set IsManifold
open scoped Manifold ContDiff ENNReal

universe u
variable {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [T2Space X] [SigmaCompactSpace X] [T2Space Y] [SigmaCompactSpace Y]
    {w : ↥(closedForms n X)} {b : ↥(closedForms n Y)}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "E" => EuclideanSpace ℂ (Fin n)

example
    (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (Ω : PositiveVolume n X) (Θ : PositiveVolume n Y)
    (L : X ≃ₜ Y) (hL : ContMDiff I I ω L) (hi : ContMDiff I I ω L.symm)
    {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ (e : Chart n X) (j : Chart n Y) z, z ∈ e.val.target →
      L (e.val.symm z) ∈ j.val.source →
      let F := j.val ∘ L ∘ e.val.symm
      let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
      Ω.density e z = k * (Complex.normSq J.det * Θ.density j (F z))) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    hw.measureOfVolume Ω = ENNReal.ofReal k • (hb.measureOfVolume Θ).map L.symm :=
  hw.measureOfVolume_eq_map_of_biholomorphic hb Ω Θ L hL hi hk h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_eq_map_of_biholomorphic
