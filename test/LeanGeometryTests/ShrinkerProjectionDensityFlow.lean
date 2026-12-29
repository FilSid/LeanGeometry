module

import LeanGeometry.Bridges.Kahler.ProjectionDensityFlow
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Ring

open LeanGeometry.Kahler
open KAWA MeasureTheory Filter Set
open Real (exp)
open scoped ContDiff Manifold ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {d : ℕ}

example
    (F : V(d) ≃ₜ V(d)) (hF : Differentiable ℂ F) (m : V(d) → ℝ≥0∞) :
    let e := euclideanModelEquiv d
    ((MeasureTheory.volume : Measure E(d)).withDensity (m ∘ e.symm)).map (e ∘ F.symm ∘ e.symm) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (Complex.normSq (fderiv ℂ F (e.symm y)).toLinearMap.det) * m (F (e.symm y))) :=
  map_withDensity_of_holomorphic_homeomorph F hF m

assert_no_sorry LeanGeometry.Kahler.map_withDensity_of_holomorphic_homeomorph

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    {π : X → V(d)} (hπ : Continuous π)
    (Ψ : Flow ℝ V(d)) (hΨ : ∀ t, Differentiable ℂ (Ψ t))
    (heq : ∀ t x, π (Φ t x) = Ψ t (π x))
    {r : ℕ} (hn : n = d + r) {m : V(d) → ℝ}
    (hμ : letI : MeasurableSpace X := borel X
          (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ π) =
            (MeasureTheory.volume : Measure E(d)).withDensity
              (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y)))) :
    letI : MeasurableSpace X := borel X
    ∀ t : ℝ, ((hw.measureOfVolume hw.volume).withDensity
      (fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) t x))).map (euclideanModelEquiv d ∘ π) =
        (MeasureTheory.volume : Measure E(d)).withDensity (fun y ↦
          let z := (euclideanModelEquiv d).symm y
          ENNReal.ofReal (exp (-2 * a * d * t) *
            (Complex.normSq (fderiv ℂ (Ψ t) z).toLinearMap.det * m (Ψ t z)))) :=
  hw.map_scalarTransport_eq_holomorphicDensity he Φ hγ hreg hπ Ψ hΨ heq hn hμ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.map_scalarTransport_eq_holomorphicDensity

example (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    {π : X → V(d)} (hπ : Continuous π) (rate : Fin d → ℝ)
    (heq : ∀ t x, π (Φ t x) = diagonalFlow (fun j ↦ (rate j : ℂ)) t (π x))
    {r : ℕ} (hn : n = d + r) {m : V(d) → ℝ}
    (hμ : letI : MeasurableSpace X := borel X
          (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ π) =
            (MeasureTheory.volume : Measure E(d)).withDensity
              (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y)))) :
    letI : MeasurableSpace X := borel X
    ∀ t : ℝ, ((hw.measureOfVolume hw.volume).withDensity
      (fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) t x))).map (euclideanModelEquiv d ∘ π) =
        (MeasureTheory.volume : Measure E(d)).withDensity (fun y ↦
          ENNReal.ofReal (exp ((2 * (∑ j, rate j) - 2 * a * d) * t) *
            m (diagonalFlow (fun j ↦ (rate j : ℂ)) t ((euclideanModelEquiv d).symm y)))) :=
  hw.map_scalarTransport_eq_diagonalDensity he Φ hγ hreg hπ rate heq hn hμ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.map_scalarTransport_eq_diagonalDensity

-- The equal-weight flow from the shrinker fibration has no residual
-- dimension factor, including in base dimension zero.
example (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    {π : X → V(d)} (hπ : Continuous π)
    (heq : ∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x))
    {r : ℕ} (hn : n = d + r) {m : V(d) → ℝ}
    (hμ : letI : MeasurableSpace X := borel X
          (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ π) =
            (MeasureTheory.volume : Measure E(d)).withDensity
              (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y)))) :
    letI : MeasurableSpace X := borel X
    ∀ t : ℝ, ((hw.measureOfVolume hw.volume).withDensity
      (fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) t x))).map (euclideanModelEquiv d ∘ π) =
        (MeasureTheory.volume : Measure E(d)).withDensity (fun y ↦
          ENNReal.ofReal (m (diagonalFlow (fun _ ↦ (a : ℂ)) t ((euclideanModelEquiv d).symm y)))) := by
  intro t
  have h0 : 2 * (∑ _ : Fin d, a) - 2 * a * d = 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simpa only [h0, zero_mul, Real.exp_zero, one_mul] using
    hw.map_scalarTransport_eq_diagonalDensity he Φ hγ hreg hπ (fun _ ↦ a) heq hn hμ t
