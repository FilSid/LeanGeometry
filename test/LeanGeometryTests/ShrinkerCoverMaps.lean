module

import LeanGeometry.Geometry.Kahler.ShrinkerCoverMaps
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {p : Y → X} (hp : IsLocalHomeomorph p)
    (w : ↥(closedForms n X)) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)

local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "CY" => IsLocalHomeomorph.chartedSpaceComap (H := V) hp
local notation "C" => @Chart n Y _ CY

example (d : Y ≃ₜ Y) (hd : ∀ y, p (d y) = p y) :
    letI := CY
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω d :=
  contMDiff_deck hp d hd

example (d : Y ≃ₜ Y) (hd : ∀ y, p (d y) = p y) (y : Y) :
    liftPotential hp f (d y) = liftPotential hp f y :=
  liftPotential_deck_apply hp f d hd y

example (y : Y) :
    letI := CY
    mfderiv J J p y = ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) :=
  mfderiv_chartedSpaceComap hp y

example (y : Y) :
    letI := CY
    ∀ (u v : TangentSpace J y), realMetricAt (liftClosed hp w) y u v =
      realMetricAt w (p y) (mfderiv J J p y u) (mfderiv J J p y v) :=
  realMetricAt_liftClosed hp w y

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (e : C) (q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : p (e.val.symm z) ∈ q.val.source) :
    let F : V → V := q.val ∘ p ∘ e.val.symm
    ContDiffAt ℂ ω F z ∧ ∀ u v : V,
      (liftClosed hp w).val e z ![u, v] =
        w.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] :=
  liftClosed_projection_chart hp w e q hz hq

example (d : Y ≃ₜ Y) (hd : ∀ y, p (d y) = p y) (e q : C)
    {z : V} (hz : z ∈ e.val.target) (hq : d (e.val.symm z) ∈ q.val.source) :
    let F : V → V := q.val ∘ d ∘ e.val.symm
    ContDiffAt ℂ ω F z ∧ ∀ u v : V,
      (liftClosed hp w).val e z ![u, v] =
        (liftClosed hp w).val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] :=
  liftClosed_deck_chart hp w d hd e q hz hq

assert_no_sorry contMDiff_deck
assert_no_sorry liftPotential_deck_apply
assert_no_sorry liftClosed_projection_chart
assert_no_sorry liftClosed_deck_chart
assert_no_sorry mfderiv_chartedSpaceComap
assert_no_sorry realMetricAt_liftClosed
