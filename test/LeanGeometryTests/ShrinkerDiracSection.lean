module

import LeanGeometry.Geometry.Kahler.DiracSection
import Mathlib.Util.AssertNoSorry

noncomputable section

open KAWA LeanGeometry.Kahler LeanGeometry.Exterior Matrix Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)

example : Submodule ℂ (Chart n X → V → W) := polyvectorFields n X
example : Module ℂ (PolySection hw f) := inferInstance

open PolySection

example (u : Chart n X → V → W) (hu : u ∈ polyvectorFields n X) :
    (ofCoeff hw f u hu).coeff = u := coeff_ofCoeff hw f u hu
example (u : PolySection hw f) : u.coeff ∈ polyvectorFields n X := u.coeff_mem
example : (0 : PolySection hw f).coeff = 0 := coeff_zero
example (u v : PolySection hw f) : (u + v).coeff = u.coeff + v.coeff := coeff_add u v
example (u v : PolySection hw f) : (u - v).coeff = u.coeff - v.coeff := coeff_sub u v
example (c : ℂ) (u : PolySection hw f) : (c • u).coeff = c • u.coeff := coeff_smul c u
example (u : PolySection hw f) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (u.coeff e) z := u.smooth e hz
example (u : PolySection hw f) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ q.val.source) :
    u.coeff q (q.val (e.val.symm z)) =
      lift (LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap) *ᵥ u.coeff e z :=
  u.change e q hz hx
example (u : PolySection hw f) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ q.val.source) :
    ∀ᶠ y in 𝓝 z, u.coeff q (q.val (e.val.symm y)) =
      lift (LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) y).toLinearMap) *ᵥ u.coeff e y :=
  u.change_eventually e q hz hx
example {u v : PolySection hw f}
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target → u.coeff e z = v.coeff e z) : u = v :=
  PolySection.ext h
example (b : ℕ) : Submodule ℂ (PolySection hw f) := grade hw f b

assert_no_sorry polyvectorFields
assert_no_sorry PolySection
assert_no_sorry coeff
assert_no_sorry coeff_mem
assert_no_sorry ofCoeff
assert_no_sorry coeff_ofCoeff
assert_no_sorry coeff_zero
assert_no_sorry coeff_add
assert_no_sorry coeff_sub
assert_no_sorry coeff_smul
assert_no_sorry PolySection.smooth
assert_no_sorry PolySection.change
assert_no_sorry change_eventually
assert_no_sorry PolySection.ext
assert_no_sorry grade
