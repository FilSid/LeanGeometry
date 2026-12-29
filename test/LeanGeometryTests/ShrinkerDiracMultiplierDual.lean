module

import LeanGeometry.Bridges.Kahler.DiracMultiplierDual
import Mathlib.Util.AssertNoSorry

open KAWA Matrix LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

noncomputable example (b : ℕ) (h : FunC) :
    ↥(grade hw f b) →L[ℂ] ↥(grade hw f ((b + 1) % 2)) := gradeCommutator hw f b h

example (b : ℕ) (h : FunC) (u : ↥(grade hw f b)) :
    gradeCommutator hw f b h u = gradeDirac hw f b (gradeMultiplier hw f b h u) -
      gradeMultiplier hw f ((b + 1) % 2) h (gradeDirac hw f b u) :=
  gradeCommutator_apply b h u

example (b : ℕ) (h : FunC) (u : ↥(grade hw f b))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (gradeCommutator hw f b h u).val.coeff e z =
      diracSymbol (metricMatrix w e) (h ∘ e.val.symm) z *ᵥ u.val.coeff e z :=
  gradeCommutator_coeff b h u e hz

example (b : ℕ) (h : FunC) (u : ↥(grade hw f b)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∉ tsupport (h : X → ℂ)) :
    (gradeCommutator hw f b h u).val.coeff e z = 0 :=
  gradeCommutator_coeff_eq_zero b h u e hz hx

example (b : ℕ) (h ψ : FunC) (hψ : ∀ x ∈ tsupport (h : X → ℂ), ψ x = 1)
    (u : ↥(grade hw f b)) :
    gradeCommutator hw f b h (gradeMultiplier hw f b ψ u) = gradeCommutator hw f b h u :=
  gradeCommutator_cutoff b h ψ hψ u

example (ℓ : ↥(grade hw f 1) →L[ℂ] ℂ)
    (hℓ : ∀ t, ℓ (gradeDirac hw f 0 t) = 0) (h : FunC) :
    ∃ ℓ' : ↥(grade hw f 0) →L[ℂ] ℂ, ∀ ψ : FunC,
      (∀ x ∈ tsupport (h : X → ℂ), ψ x = 1) → ∀ t,
        ℓ (gradeMultiplier hw f 1 h (gradeDirac hw f 0 t)) = ℓ' (gradeMultiplier hw f 0 ψ t) :=
  exists_dual_multiplier ℓ hℓ h

assert_no_sorry gradeCommutator
assert_no_sorry gradeCommutator_apply
assert_no_sorry gradeCommutator_coeff
assert_no_sorry gradeCommutator_coeff_eq_zero
assert_no_sorry gradeCommutator_cutoff
assert_no_sorry exists_dual_multiplier
