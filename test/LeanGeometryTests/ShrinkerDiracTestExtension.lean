module

import LeanGeometry.Geometry.Kahler.DiracTestExtension
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection Filter
open scoped ContDiff Manifold Topology Distributions

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
  (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (e : Chart n X)
  (b : ℕ) {Ω : TopologicalSpace.Opens (Fin n → ℂ)} (hΩ : (Ω : Set (Fin n → ℂ)) ⊆ e.val.target)

local notation "Idx" => {I : Finset (Fin n) // Finset.card I % 2 = b}

example : (Idx → 𝓓(Ω, ℂ)) →ₗ[ℂ] ↥(grade hw f b) := extendGrade hw f e b hΩ

example (v : Idx → 𝓓(Ω, ℂ)) (z : Fin n → ℂ) (I : Idx) :
    (extendGrade hw f e b hΩ v).val.coeff e z I.val = v I z :=
  extendGrade_coeff hw f e b hΩ v z I

example (I : Idx) (v : 𝓓(Ω, ℂ)) (z : Fin n → ℂ) :
    (extendGrade hw f e b hΩ (Pi.single I v)).val.coeff e z = Pi.single I.val (v z) :=
  extendGrade_coeff_single hw f e b hΩ I v z

example (v : Idx → 𝓓(Ω, ℂ)) (q : Chart n X) {z : Fin n → ℂ} (hz : z ∈ q.val.target)
    (hout : q.val.symm z ∉ e.val.symm '' (⋃ i, tsupport (v i))) :
    (extendGrade hw f e b hΩ v).val.coeff q =ᶠ[𝓝 z] 0 :=
  extendGrade_coeff_eventually_eq_zero hw f e b hΩ v q hz hout

assert_no_sorry extendGrade
assert_no_sorry extendGrade_coeff
assert_no_sorry extendGrade_coeff_single
assert_no_sorry extendGrade_coeff_eventually_eq_zero

end
