module

import LeanGeometry.Geometry.Kahler.DiracLogChange
import Mathlib.Util.AssertNoSorry

open KAWA Matrix Filter LeanGeometry.Kahler
open scoped ContDiff Topology Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {z : Fin n → ℂ}

example {m : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (Fin m → ℂ) Y] {b : ↥(closedForms m Y)} (e : Chart n X) (q : Chart m Y)
    {t : Fin m → ℂ} (ht : t ∈ q.val.target) (L : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ))
    (h : ∀ u v, w.val e z ![u, v] = b.val q t ![L u, L v]) :
    let J := LinearMap.toMatrix' L.toLinearMap
    metricMatrix w e z = Jᴴ * metricMatrix b q t * J :=
  metricMatrix_eq_of_form_pullback e q ht L h

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    {b : ↥(closedForms n Y)} {f : X → ℝ} {g : Y → ℝ} {F : X → Y}

example (hw : IsPositiveForm w) (e : Chart n X) (q : Chart n Y)
    (hz : z ∈ e.val.target) {t : Fin n → ℂ} (hf : g (q.val.symm t) = f (e.val.symm z))
    {J : Matrix (Fin n) (Fin n) ℂ}
    (hM : metricMatrix w e z = Jᴴ * metricMatrix b q t * J) :
    IsUnit J ∧ chartLogWeight w f e z =
      chartLogWeight b g q t + Real.log (Complex.normSq J.det) :=
  IsPositiveForm.chartLogWeight_of_pullback hw e q hz hf hM

example (hw : IsPositiveForm w) (e : Chart n X) (q : Chart n Y)
    (hz : z ∈ e.val.target) (hq : F (e.val.symm z) ∈ q.val.source)
    (hc : ContinuousAt F (e.val.symm z)) (hf : ∀ x, g (F x) = f x)
    (hi : ∀ y, y ∈ e.val.target → F (e.val.symm y) ∈ q.val.source →
      let H := q.val ∘ F ∘ e.val.symm
      ContDiffAt ℂ ω H y ∧ ∀ u v, w.val e y ![u, v] =
        b.val q (H y) ![fderiv ℂ H y u, fderiv ℂ H y v]) :
    let H := q.val ∘ F ∘ e.val.symm
    let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ H y).toLinearMap
    ContDiffAt ℂ ω H z ∧ IsUnit (J z) ∧
      metricMatrix w e z = (J z)ᴴ * metricMatrix b q (H z) * J z ∧
      ∀ᶠ y in 𝓝 z, chartLogWeight w f e y =
        chartLogWeight b g q (H y) + Real.log (Complex.normSq (J y).det) :=
  IsPositiveForm.chartLogWeight_isometry hw e q hz hq hc hf hi

example [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] (hw : IsPositiveForm w)
    (f : X → ℝ) (e q : Chart n X)
    (hz : z ∈ e.val.target) (hq : e.val.symm z ∈ q.val.source) :
    let H := q.val ∘ e.val.symm
    let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ H y).toLinearMap
    ContDiffAt ℂ ω H z ∧ IsUnit (J z) ∧
      metricMatrix w e z = (J z)ᴴ * metricMatrix w q (H z) * J z ∧
      ∀ᶠ y in 𝓝 z, chartLogWeight w f e y =
        chartLogWeight w f q (H y) + Real.log (Complex.normSq (J y).det) :=
  IsPositiveForm.chartLogWeight_change hw f e q hz hq

-- The action on the compact zero fiber in ShrinkerCoverObstruction.
example (hw : IsPositiveForm w) (f : X → ℝ) (E : X ≃ₜ X)
    (hf : ∀ (i : ℕ) x, f ((E ^ i) x) = f x)
    (hi : ∀ (i : ℕ) (e q : Chart n X) y, y ∈ e.val.target →
      (E ^ i) (e.val.symm y) ∈ q.val.source →
      let H := q.val ∘ (E ^ i) ∘ e.val.symm
      ContDiffAt ℂ ω H y ∧ ∀ u v, w.val e y ![u, v] =
        w.val q (H y) ![fderiv ℂ H y u, fderiv ℂ H y v])
    (i : ℕ) (e q : Chart n X) (hz : z ∈ e.val.target)
    (hq : (E ^ i) (e.val.symm z) ∈ q.val.source) :
    let H := q.val ∘ (E ^ i) ∘ e.val.symm
    let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ H y).toLinearMap
    ContDiffAt ℂ ω H z ∧ IsUnit (J z) ∧
      metricMatrix w e z = (J z)ᴴ * metricMatrix w q (H z) * J z ∧
      ∀ᶠ y in 𝓝 z, chartLogWeight w f e y =
        chartLogWeight w f q (H y) + Real.log (Complex.normSq (J y).det) :=
  hw.chartLogWeight_isometry (F := ⇑(E ^ i)) (f := f) (g := f) e q hz hq
    (E ^ i).continuous.continuousAt (hf i) (hi i e q)

assert_no_sorry metricMatrix_eq_of_form_pullback
assert_no_sorry IsPositiveForm.chartLogWeight_of_pullback
assert_no_sorry IsPositiveForm.chartLogWeight_isometry
assert_no_sorry IsPositiveForm.chartLogWeight_change
