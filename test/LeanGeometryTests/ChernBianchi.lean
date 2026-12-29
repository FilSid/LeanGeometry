module

import LeanGeometry.Geometry.Kahler.ChernBianchi
import LeanGeometry.Geometry.Kahler.ChernSymmetry
import Mathlib.Util.AssertNoSorry

open KAWA Matrix
open scoped ContDiff Manifold Matrix.Norms.Elementwise

assert_no_sorry KAWA.chernSymbol_smooth
assert_no_sorry KAWA.chernCurvature_smooth
assert_no_sorry KAWA.chernCurvature_differentiableAt
assert_no_sorry KAWA.chernCurvature_bianchi

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g : ↥(closedForms n X)} {z : Fin n → ℂ}

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ chernSymbol g e y k) z :=
  chernSymbol_smooth hg e hz k

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (k l : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ chernCurvature g e y k l) z :=
  chernCurvature_smooth hg e hz k l

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (k l : Fin n) :
    DifferentiableAt ℝ (fun y ↦ chernCurvature g e y k l) z :=
  chernCurvature_differentiableAt hg e hz k l

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (a k l : Fin n) :
    wirtinger (fun y ↦ chernCurvature g e y k l) z (Pi.single a 1) +
      chernSymbol g e z a * chernCurvature g e z k l -
      chernCurvature g e z k l * chernSymbol g e z a =
    wirtinger (fun y ↦ chernCurvature g e y a l) z (Pi.single k 1) +
      chernSymbol g e z k * chernCurvature g e z a l -
      chernCurvature g e z a l * chernSymbol g e z k :=
  chernCurvature_bianchi hg e hz a k l

-- Include the covariant correction for the lower holomorphic direction.
-- In the contraction the same inverse metric weights occur on both sides.
example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) :
    let Q := (metricMatrix g e z)⁻¹
    let Γ := chernSymbol g e z
    let R := chernCurvature g e
    let D := fun a i l ↦
      wirtinger (fun y ↦ R y i l) z (Pi.single a 1) + Γ a * R z i l - R z i l * Γ a -
        ∑ j, Γ a j i • R z j l
    (∑ a, ∑ l, Q a l • D a k l) = ∑ a, ∑ l, Q a l • D k a l := by
  intro Q Γ R D
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  unfold D Γ R
  rw [chernCurvature_bianchi hg e hz a k l]
  have he : (∑ j, Γ a j k • R z j l) = ∑ j, Γ k j a • R z j l := by
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • R z j l) (chernSymbol_symm hg e hz a k j)
  rw [he]
