module

import LeanGeometry.GMT.QValued.DLSInteriorRegularity
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedHighComparison
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q d : ℕ} [NeZero m] [NeZero n] [NeZero Q]
local notation "X" => Source (d+1)

example (hd : 3 ≤ d+1) :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧
      ∀ (x : X) (r : ℝ), 0 < r → ∀ (f a : X → Sym (Source n) Q) (D G : ℝ),
        IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f → HasDirichletEnergy (ball x r) f D →
        HasSobolevTrace ⟨ball x r,isOpen_ball⟩ f a →
        HasSphereDirichletEnergy r (fun θ => a (x+r • θ.val)) G → D ≤ C*r*G :=
  dls_proposition_3_10_high hd Q n

example (hm : 2 ≤ m) :
    ∃ α : ℝ≥0, 0 < α ∧ ∀ {U : Opens (Source m)} {f : Source m → Sym (Source n) Q},
      IsDirMinimizing U f → f =ᵐ[volume.restrict (U : Set (Source m))] dlsEssentialRep f ∧
        ∀ K : Set (Source m), IsCompact (closure K) → closure K ⊆ (U : Set (Source m)) →
          ∃ C, HolderOnWith C α (dlsEssentialRep f) K := by
  obtain ⟨α,hα,h⟩ := dls_theorem_0_9_fixed_target m n Q hm
  exact ⟨α,hα,fun {_ _} hf => ⟨(h hf).1,(h hf).2.2⟩⟩

example (hm : 2 ≤ m) :
    ∃ α : ℝ, 0 < α ∧ ∀ δ : ℝ, δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : Source m → Sym (Source n) Q},
        IsDirMinimizing ⟨ball 0 1,isOpen_ball⟩ f →
        ∀ x ∈ ball (0:Source m) δ, ∀ y ∈ ball (0:Source m) δ,
          matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
            C * Real.sqrt (dlsBallEnergy f 0 1) * dist x y ^ α := by
  obtain ⟨α,hα,h⟩ := dls_theorem_3_9_fixed_target m n Q hm
  refine ⟨α,hα,fun δ hδ => ?_⟩
  obtain ⟨C,hC,h'⟩ := h δ hδ
  exact ⟨C,hC,fun {_} hf => (h' hf).2⟩

example {r F : ℝ} (hr : 0 < r) (c : X) (h a : X → Sym (Source n) Q)
    (ht : HasSobolevTrace ⟨ball 0 1,isOpen_ball⟩ h a)
    (hh : HasDirichletEnergy (ball 0 1) h F) :
    HasSobolevTrace ⟨ball c r,isOpen_ball⟩ (h ∘ dlsZoom c hr) (a ∘ dlsZoom c hr) :=
  ht.zoom_disk hh c hr

assert_no_sorry LeanGeometry.QValued.dls_angular_moment
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.join_le
assert_no_sorry LeanGeometry.QValued.dls_angular_split
assert_no_sorry LeanGeometry.QValued.dls_angular_tails
assert_no_sorry LeanGeometry.QValued.dls_strict_filling
assert_no_sorry LeanGeometry.QValued.DLSFillingBound.comparison
assert_no_sorry LeanGeometry.QValued.DLSFillingBound.tangential
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_10_high
assert_no_sorry LeanGeometry.QValued.dls_angular_step
assert_no_sorry LeanGeometry.QValued.DLSFillingBound
assert_no_sorry LeanGeometry.QValued.DLSFillingBound.mono
assert_no_sorry LeanGeometry.QValued.dls_direction_slice
assert_no_sorry LeanGeometry.QValued.MemSphereSobolev.trace_unit_radial
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.zoom_angular
assert_no_sorry LeanGeometry.QValued.DLSFillingBound.scale
assert_no_sorry LeanGeometry.QValued.dls_lower_pair_filling
assert_no_sorry LeanGeometry.QValued.dls_radial_exponent_of_filling
assert_no_sorry LeanGeometry.QValued.dls_radial_exponent
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_9_fixed_target
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_9_fixed_target
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.nonneg
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.from_unit
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.unique
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.sphere_of_radial
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.radial_lower
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.radial_exact
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.short_pair

end LeanGeometryTests.QValuedHighComparison
