module

import LeanGeometry.Geometry.Kahler.DiracDegreePairing
import Mathlib.Util.AssertNoSorry

open KAWA Matrix LeanGeometry.Kahler LeanGeometry.Kahler.PolySection LeanGeometry.Exterior
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

example (g : ℕ → ℂ) (A : M n) :
    diagonal (fun I : Finset (Fin n) ↦ g I.card) * lift A =
      lift A * diagonal (fun I : Finset (Fin n) ↦ g I.card) := diagonal_card_mul_lift g A

noncomputable example (g : ℕ → ℂ) : PolySection hw f →ₗ[ℂ] PolySection hw f :=
  degreeMultiplier hw f g

example (g : ℕ → ℂ) (u : PolySection hw f) (e : Chart n X) (z : Fin n → ℂ) :
    (degreeMultiplier hw f g u).coeff e z =
      diagonal (fun I : Finset (Fin n) ↦ g I.card) *ᵥ u.coeff e z :=
  degreeMultiplier_coeff g u e z

noncomputable example (u v : PolySection hw f) : X → ℂ := degreePair u v

example (u v : PolySection hw f) (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    u.degreePair v (e.val.symm z) =
      star (u.coeff e z) ⬝ᵥ lift (metricMatrix w e z) *ᵥ
        (diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v.coeff e z) :=
  degreePair_chart u v e hz

example (u v : PolySection hw f) : Continuous (u.degreePair v) :=
  degreePair_continuous u v

example (u v t : PolySection hw f) (x : X) :
    (u + v).degreePair t x = u.degreePair t x + v.degreePair t x :=
  degreePair_add_left u v t x

assert_no_sorry diagonal_card_mul_lift
assert_no_sorry degreeMultiplier
assert_no_sorry degreeMultiplier_coeff
assert_no_sorry degreePair
assert_no_sorry degreePair_chart
assert_no_sorry degreePair_continuous
assert_no_sorry degreePair_add_left
