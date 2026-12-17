module

import LeanGeometry.GMT.QValued.DLSIntrinsicCylinder
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedIntrinsicCylinder
open LeanGeometry.QValued TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {p : ℝ≥0∞} {b c : Fin m → Source m → ℝ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
local notation "μΩ" => volume.restrict (Ω : Set X)

example [NeZero Q] (s t : ℝ) (A B : Z) :
    dist (dlsIntrinsicPath s A B) (dlsIntrinsicPath t A B) ≤
      2 * dlsCenterCost Q * |s-t| * dist A B :=
  dlsIntrinsicPath_time s t A B

example [NeZero Q] {τ : Source m → ℝ} {L : ℝ≥0}
    (hb : IsBounded (Ω : Set X)) (hp : 1 ≤ p)
    (hf : IsSobolevBound Ω p f b) (hg : IsSobolevBound Ω p g c)
    (hτ : LipschitzWith L τ) :
    IsSobolevBound Ω p (fun x => dlsIntrinsicPath (τ x) (f x) (g x))
      (fun j x => dlsIntrinsicCost Q * (L * dist (f x) (g x) + (b j x + c j x))) :=
  hf.intrinsic_path hb hp hg hτ

example (m Q : ℕ) [NeZero Q] :
    ∃ A : ℝ, 0 < A ∧ ∀ {n : ℕ} (U : Opens (Source m)), IsBounded (U : Set (Source m)) →
      ∀ ε : ℝ, 0 < ε → ∀ (f g : Source m → Sym (Source n) Q) (F G : ℝ),
      HasDirichletEnergy U f F → HasDirichletEnergy U g G →
      ∃ (h : Source (m+1) → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsCylinder 0 ε U) h D ∧
        (∀ x, h (dlsCylCons (0,x)) = f x ∧ h (dlsCylCons (ε,x)) = g x) ∧
        (∀ s t : ℝ, ∀ x, dist (h (dlsCylCons (s,x))) (h (dlsCylCons (t,x))) ≤
          2 * dlsCenterCost Q * |s-t| / ε * dist (f x) (g x)) ∧
        D ≤ A * ε * (F+G) +
          A / ε * (∫ x in (U : Set (Source m)), matchingDist (f x) (g x)^2) :=
  dls_proposition_E_1 m Q

assert_no_sorry LeanGeometry.QValued.dlsCenterPath
assert_no_sorry LeanGeometry.QValued.dlsCenterPath_start
assert_no_sorry LeanGeometry.QValued.dlsCenterPath_meet
assert_no_sorry LeanGeometry.QValued.dlsCenterCost
assert_no_sorry LeanGeometry.QValued.dlsCenterPath_space
assert_no_sorry LeanGeometry.QValued.dlsCenterPath_time
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicPath
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicPath_start
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicPath_end
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicPath_space
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicPath_time
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicPath_diagonal
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.dist_scalar
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicCost
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicCost_pos
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.intrinsic_path
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicEnergyCost
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicEnergyCost_pos
assert_no_sorry LeanGeometry.QValued.dls_intrinsic_energy
assert_no_sorry LeanGeometry.QValued.dls_proposition_E_1

end LeanGeometryTests.QValuedIntrinsicCylinder
