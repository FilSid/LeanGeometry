module

import LeanGeometry.Geometry.Kahler.ShrinkerCoverForm
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {p : Y → X} (hp : IsLocalHomeomorph p)
    (w : ↥(closedForms n X)) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)

local notation "V" => (Fin n → ℂ)
local notation "CY" => IsLocalHomeomorph.chartedSpaceComap (H := V) hp
local notation "C" => @Chart n Y _ CY

noncomputable example :
    letI := CY
    ↥(closedForms n X) →ₗ[ℝ] ↥(closedForms n Y) :=
  liftClosed hp

example (e : C) :
    ∃ q : Chart n X, e.val.target ⊆ q.val.target ∧ MapsTo p e.val.source q.val.source ∧
      (∀ y, e.val y = q.val (p y)) ∧ EqOn (p ∘ e.val.symm) q.val.symm e.val.target ∧
      (∀ z ∈ e.val.target, (liftClosed hp w).val e z = w.val q z) := by
  exact ⟨coverBaseChart hp e, coverBaseChart_target hp e, coverBaseChart_source hp e,
    coverBaseChart_apply hp e, fun _ hz ↦ coverBaseChart_symm_apply hp e hz,
    fun _ hz ↦ liftClosed_apply hp w e hz⟩

example (e : C) (q : Chart n X) (ht : e.val.target ⊆ q.val.target)
    (heq : EqOn (p ∘ e.val.symm) q.val.symm e.val.target) {z : V} (hz : z ∈ e.val.target) :
    (liftClosed hp w).val e z = w.val q z :=
  liftClosed_apply_of_chart hp w e q ht heq hz

example (y : Y) :
    letI := CY
    ∀ {z : V}, z ∈ (chartAt V y).target →
      (liftClosed hp w).val (achart V y) z = w.val (achart V (p y)) z :=
  liftClosed_apply_achart hp w y

example (y : Y) : liftPotential hp f y = f (p y) :=
  liftPotential_apply hp f y

example (hw : IsPositiveForm w) :
    letI := CY
    IsPositiveForm (liftClosed hp w) :=
  positive_liftClosed hp hw

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

local notation "MY" => IsLocalHomeomorph.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω) hp

example :
    letI := CY
    letI := MY
    ddC n Y (liftPotential hp f) = liftClosed hp (ddC n X f) :=
  ddC_liftPotential hp f

example (hw : IsPositiveForm w) :
    letI := CY
    letI := MY
    (positive_liftClosed hp hw).ricci = liftClosed hp hw.ricci :=
  ricci_liftClosed hp hw

example (hw : IsPositiveForm w) (e : C) {z : V} (hz : z ∈ e.val.target) :
    letI := CY
    letI := MY
    (positive_liftClosed hp hw).chartGradient (liftPotential hp f) e z =
      hw.chartGradient f (coverBaseChart hp e) z :=
  chartGradient_liftPotential hp hw f e hz

example (hw : IsPositiveForm w)
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    letI := CY
    letI := MY
    ∀ (e : Chart n Y) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((positive_liftClosed hp hw).chartGradient (liftPotential hp f) e) z :=
  holomorphic_liftPotential hp hw f h

assert_no_sorry coverBaseChart
assert_no_sorry coverBaseChart_target
assert_no_sorry coverBaseChart_source
assert_no_sorry coverBaseChart_apply
assert_no_sorry coverBaseChart_symm_apply
assert_no_sorry liftClosed
assert_no_sorry liftClosed_apply
assert_no_sorry liftClosed_apply_of_chart
assert_no_sorry liftClosed_apply_achart
assert_no_sorry positive_liftClosed
assert_no_sorry liftPotential
assert_no_sorry liftPotential_apply
assert_no_sorry ddC_liftPotential
assert_no_sorry ricci_liftClosed
assert_no_sorry chartGradient_liftPotential
assert_no_sorry holomorphic_liftPotential
