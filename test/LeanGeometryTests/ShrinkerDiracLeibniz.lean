module

import LeanGeometry.Geometry.Kahler.DiracLeibniz
import Mathlib.Util.AssertNoSorry

open KAWA Matrix Filter LeanGeometry.Exterior LeanGeometry.Kahler
open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)

variable (G : (Fin n → ℂ) → M n) (L : (Fin n → ℂ) → ℝ)
  {u v : (Fin n → ℂ) → Finset (Fin n) → ℂ} {h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}

example (h : V → ℂ) (z : V) :
    diracSymbol G h z =
      (∑ i, raisedBar G i h z • create i) - ∑ i, wirtinger h z (Pi.single i 1) • annihilate i :=
  rfl

example (h : u =ᶠ[𝓝 z] v) : polyDirac G L u z = polyDirac G L v z :=
  polyDirac_congr G L h

example (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    polyDirac G L (fun y ↦ u y + v y) z = polyDirac G L u z + polyDirac G L v z :=
  polyDirac_add G L hu hv

example (hh : DifferentiableAt ℝ h z) (hu : DifferentiableAt ℝ u z) :
    polyDirac G L (fun y ↦ h y • u y) z =
      h z • polyDirac G L u z + diracSymbol G h z *ᵥ u z :=
  polyDirac_smul G L hh hu

example (c : ℂ) (hu : DifferentiableAt ℝ u z) :
    polyDirac G L (fun y ↦ c • u y) z = c • polyDirac G L u z :=
  polyDirac_const_smul G L c hu

example (z : V) : polyDirac G L (fun _ ↦ Pi.single ∅ 1) z = 0 :=
  polyDirac_vacuum G L z

example {b : ℕ} (hg : ∀ᶠ y in 𝓝 z, ∀ J : Finset (Fin n), J.card % 2 ≠ b → u y J = 0)
    (I : Finset (Fin n)) (hI : I.card % 2 ≠ (b + 1) % 2) : polyDirac G L u z I = 0 :=
  polyDirac_parity G L hg I hI

example (hG : ContinuousAt G z) (hu : IsUnit (G z)) (hh : ContDiffAt ℝ 1 h z) :
    ContinuousAt (diracSymbol G h) z := continuousAt_diracSymbol hG hu hh

example {K : Set V} (hK : IsCompact K) (hG : ∀ z ∈ K, ContinuousAt G z)
    (hu : ∀ z ∈ K, IsUnit (G z)) (hh : ∀ z ∈ K, ContDiffAt ℝ 1 h z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ v : W, ‖diracSymbol G h z *ᵥ v‖ ≤ C * ‖v‖ :=
  exists_bound_diracSymbol hK hG hu hh

assert_no_sorry diracSymbol
assert_no_sorry polyDirac_congr
assert_no_sorry polyDirac_add
assert_no_sorry polyDirac_smul
assert_no_sorry polyDirac_const_smul
assert_no_sorry polyDirac_vacuum
assert_no_sorry polyDirac_parity
assert_no_sorry continuousAt_diracSymbol
assert_no_sorry exists_bound_diracSymbol
