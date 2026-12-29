module

import LeanGeometry.Bridges.Kahler.RotatedGradientVolume
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import Mathlib.Util.AssertNoSorry

/-! Exact types for equivariance and invariance of total and projected volumes. -/

open LeanGeometry.Kahler KAWA MeasureTheory Set
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)}
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

section Equivariance

variable (hw : IsPositiveForm w) {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {Z : X → Fin d → ℂ} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin d → ℂ) ω Z) (a : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i = a i * Z (e.val.symm z) i)

include hγ hh hwgt

example : ∀ t x, Z (Φ t x) = diagonalFlow (fun i ↦ Complex.I * a i) t (Z x) :=
  hw.diagonalFlow_equivariant_of_rotated_gradient Φ hγ hh a hwgt

example [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (hμ : ∀ t, MeasurePreserving (Φ t) μ μ) (t : ℝ) :
    MeasurePreserving (diagonalFlow (fun i ↦ Complex.I * a i) t) (μ.map Z) (μ.map Z) :=
  hw.measurePreserving_diagonalFlow_map_of_rotated_gradient Φ hγ hh a hwgt μ hμ t

end Equivariance

example {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] (Ψ : Flow ℝ Y)
    (μ : Measure Y) (hμ : ∀ t, MeasurePreserving (Ψ t) μ μ)
    {S : Set Y} (hS : MeasurableSet S) (hinv : IsInvariant Ψ S) (t : ℝ) :
    MeasurePreserving (Ψ t) (μ.restrict S) (μ.restrict S) :=
  measurePreserving_flow_restrict_of_isInvariant Ψ μ hμ hS hinv t

variable [T2Space X] [SigmaCompactSpace X]

example (hw : IsPositiveForm w) (L : X ≃ₜ X)
    (hL : ContMDiff I(n) I(n) ω L) (hLi : ContMDiff I(n) I(n) ω L.symm)
    (hω : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
      pullbackPairing w L e z u v = w.val e z ![u,v]) :
    letI : MeasurableSpace X := borel X
    MeasurePreserving L (hw.measureOfVolume hw.volume) (hw.measureOfVolume hw.volume) :=
  hw.measurePreserving_of_pullbackPairing_eq L hL hLi hω

example (hw : IsPositiveForm w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hsm : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff I(n) I(n) ω (Φ t)) (t : ℝ) :
    letI : MeasurableSpace X := borel X
    MeasurePreserving (Φ t) (hw.measureOfVolume hw.volume) (hw.measureOfVolume hw.volume) :=
  hw.measurePreserving_rotated_gradient_flow f Φ hγ hsm hh t

example [T3Space X] [PreconnectedSpace X] {f : FunR} {c : ℝ} (hs : IsKahlerRicciShrinker w f c)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) {Z : X → V(d)} (hh : ContMDiff I(n) I(d) ω Z)
    (a : Fin d → ℝ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) i =
        (a i : ℂ) * Z (e.val.symm z) i) (t : ℝ) :
    letI : MeasurableSpace X := borel X
    let μ := (hs.positive.measureOfVolume hs.positive.volume).map Z
    MeasurePreserving (diagonalFlow (fun i ↦ Complex.I * (a i : ℂ)) t) μ μ :=
  hs.positive.measurePreserving_diagonalFlow_map_volume f (hs.isProperMap hR)
    hs.holomorphic hh (fun i ↦ (a i : ℂ)) hwgt t

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.diagonalFlow_equivariant_of_rotated_gradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measurePreserving_diagonalFlow_map_of_rotated_gradient
assert_no_sorry LeanGeometry.Kahler.measurePreserving_flow_restrict_of_isInvariant
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measurePreserving_of_pullbackPairing_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measurePreserving_rotated_gradient_flow
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measurePreserving_diagonalFlow_map_volume
