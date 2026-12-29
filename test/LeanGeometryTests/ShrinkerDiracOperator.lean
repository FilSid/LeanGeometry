module

import LeanGeometry.Geometry.Kahler.DiracOperator
import LeanGeometry.Geometry.Kahler.DiracBochner
import Mathlib.Util.AssertNoSorry

open KAWA Matrix LeanGeometry.Kahler LeanGeometry.Kahler.PolySection LeanGeometry.Exterior
open scoped ContDiff Manifold Topology

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)

local notation "V" => (Fin n → ℂ)

section Glue

variable (u : Chart n X → (Fin n → ℂ) → Finset (Fin n) → ℂ)
    (hs : ∀ e z, z ∈ e.val.target → ContDiffAt ℝ ∞ (u e) z)
    (hc : ∀ e q z, z ∈ e.val.target → e.val.symm z ∈ q.val.source →
      u q (q.val (e.val.symm z)) =
        lift (LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap) *ᵥ u e z)

example : PolySection hw f := ofLocal hw f u hs hc

example (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (ofLocal hw f u hs hc).coeff e z = u e z :=
  ofLocal_coeff e hz

end Glue

example : PolySection hw f := vacuum hw f

example (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (vacuum hw f).coeff e z = Pi.single ∅ 1 := vacuum_coeff hw f e hz

example : vacuum hw f ∈ grade hw f 0 := vacuum_mem_grade hw f

example [Nonempty X] : vacuum hw f ≠ 0 := vacuum_ne_zero hw f

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example : PolySection hw f →ₗ[ℂ] PolySection hw f := dirac hw f

example (u : PolySection hw f) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (dirac hw f u).coeff e z = polyDirac (metricMatrix w e) (chartLogWeight w f e) (u.coeff e) z :=
  dirac_coeff u e hz

example (u : PolySection hw f) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (dirac hw f (dirac hw f u)).coeff e z =
      polyDirac (metricMatrix w e) (chartLogWeight w f e)
        (polyDirac (metricMatrix w e) (chartLogWeight w f e) (u.coeff e)) z :=
  dirac_sq_coeff u e hz

example : dirac hw f (vacuum hw f) = 0 := dirac_vacuum hw f

example {b : ℕ} {u : PolySection hw f} (hu : u ∈ grade hw f b) :
    dirac hw f u ∈ grade hw f ((b + 1) % 2) := dirac_mem_grade hu

example (b : ℕ) : ↥(grade hw f b) →ₗ[ℂ] ↥(grade hw f ((b + 1) % 2)) := gradeDirac hw f b

example (b : ℕ) (u : ↥(grade hw f b)) :
    (gradeDirac hw f b u).val = dirac hw f u.val := gradeDirac_apply b u

-- The even restriction has a nonzero kernel on any nonempty manifold.
example [Nonempty X] : ∃ u : ↥(grade hw f 0), u ≠ 0 ∧ gradeDirac hw f 0 u = 0 := by
  refine ⟨⟨vacuum hw f, vacuum_mem_grade hw f⟩, ?_, ?_⟩
  · exact fun he ↦ vacuum_ne_zero hw f (congrArg Subtype.val he)
  · exact Subtype.ext ((gradeDirac_apply _ _).trans (dirac_vacuum hw f))

-- Applying the chart identity directly to the square of the global operator.
example [T3Space X] {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (u : PolySection hw f)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    lift (G z) *ᵥ (dirac hw f (dirac hw f u)).coeff e z =
      -(∑ i, weightedPartial L i (fun y ↦ lift (G y) *ᵥ raisedBar G i (u.coeff e) y) z) +
      (a : ℂ) • (lift (G z) *ᵥ (Matrix.diagonal
        (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ u.coeff e z)) := by
  rw [dirac_sq_coeff u e hz]
  exact hs.polyDirac_sq e hz ((u.smooth e hz).of_le (by simp))

assert_no_sorry ofLocal
assert_no_sorry ofLocal_coeff
assert_no_sorry vacuum
assert_no_sorry vacuum_coeff
assert_no_sorry vacuum_mem_grade
assert_no_sorry vacuum_ne_zero
assert_no_sorry dirac
assert_no_sorry dirac_coeff
assert_no_sorry dirac_sq_coeff
assert_no_sorry dirac_vacuum
assert_no_sorry dirac_mem_grade
assert_no_sorry gradeDirac
assert_no_sorry gradeDirac_apply

end
