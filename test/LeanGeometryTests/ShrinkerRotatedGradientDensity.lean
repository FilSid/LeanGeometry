module

import LeanGeometry.Bridges.Kahler.RotatedGradientDensity
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import Mathlib.Util.AssertNoSorry

/-! The continuous density client of projected-volume rotation invariance. -/

open LeanGeometry.Kahler KAWA MeasureTheory
open scoped Manifold ContDiff ENNReal

example {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [SigmaFinite ν] [ν.IsOpenPosMeasure] (L : Y ≃ₜ Y)
    (hL : MeasurePreserving L ν ν) {ρ : Y → ℝ≥0∞} (hρ : Continuous ρ)
    (h : MeasurePreserving L (ν.withDensity ρ) (ν.withDensity ρ)) :
    ρ ∘ L = ρ :=
  hL.comp_eq_of_withDensity L hρ h

local notation "E(" d ")" => EuclideanSpace ℂ (Fin d)
variable {d : ℕ}

example (a : Fin d → ℝ) (t : ℝ) (y : E(d)) :
    euclideanRotationFlow a t y =
      euclideanModelEquiv d (diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) t
        ((euclideanModelEquiv d).symm y)) :=
  euclideanRotationFlow_apply a t y

example (a : Fin d → ℝ) (t : ℝ) :
    MeasurePreserving (euclideanRotationFlow a t) volume volume :=
  measurePreserving_euclideanRotationFlow a t

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w)
    (f : FunR) (hp : IsProperMap f)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    {Z : X → V(d)} (hh : ContMDiff I(n) I(d) ω Z) (a : Fin d → ℝ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i = (a i : ℂ) * Z (e.val.symm z) i)
    (t : ℝ) :
    letI : MeasurableSpace X := borel X
    let μ := (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ Z)
    MeasurePreserving (euclideanRotationFlow a t) μ μ :=
  hw.measurePreserving_euclideanRotationFlow_map_volume f hp ha hh a hwgt t

section Shrinker

variable [T3Space X] [PreconnectedSpace X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {c : ℝ} (hs : IsKahlerRicciShrinker w f c) (hR : ∀ x, 0 ≤ hs.positive.scalar x)
    {Z : X → Fin d → ℂ} (hh : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin d → ℂ) ω Z)
    (a : Fin d → ℝ) (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) i =
        (a i : ℂ) * Z (e.val.symm z) i)
    {m : EuclideanSpace ℂ (Fin d) → ℝ} (hm : Continuous m) (hm₀ : ∀ y, 0 ≤ m y)
    (hρ : letI : MeasurableSpace X := borel X
      (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ Z) =
        volume.withDensity (ENNReal.ofReal ∘ m))

include hs hR hh hwgt hm hm₀ hρ

example : ∀ t y, m (euclideanRotationFlow a t y) = m y :=
  hs.positive.comp_euclideanRotationFlow_eq_of_map_volume f (hs.isProperMap hR)
    hs.holomorphic hh a hwgt hm hm₀ hρ

example (t : ℝ) (y : V(d)) :
    (m ∘ euclideanModelEquiv d) (diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) t y) =
      (m ∘ euclideanModelEquiv d) y := by
  have h := hs.positive.comp_euclideanRotationFlow_eq_of_map_volume f (hs.isProperMap hR)
    hs.holomorphic hh a hwgt hm hm₀ hρ t (euclideanModelEquiv d y)
  simpa only [euclideanRotationFlow_apply, ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply] using h

end Shrinker

assert_no_sorry MeasureTheory.MeasurePreserving.comp_eq_of_withDensity
assert_no_sorry LeanGeometry.Kahler.euclideanRotationFlow
assert_no_sorry LeanGeometry.Kahler.euclideanRotationFlow_apply
assert_no_sorry LeanGeometry.Kahler.measurePreserving_euclideanRotationFlow
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measurePreserving_euclideanRotationFlow_map_volume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.comp_euclideanRotationFlow_eq_of_map_volume
