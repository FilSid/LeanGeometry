module

import LeanGeometry.GMT.QValued.DLSBranchRepresentative
import LeanGeometry.GMT.QValued.DLSRateZero
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedTangentRepresentatives
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n Q : ℕ} [NeZero n] [NeZero Q] {α : ℝ} {f : Source 2 → Sym (Source n) Q}
local notation "B" => ball (0:Source 2) 1
local notation "U" => dlsUnitBall (Source 2)

example (hα : 0 < α) (hm : IsDirMinimizing U f)
    (hh : ∀ t : ℝ, 0 < t → ∀ᵐ x ∂volume.restrict B,
      t • x ∈ B → f (t • x) = dilate (t ^ α) (f x))
    (hz : ∀ᵐ x ∂volume.restrict B, sheetBarycenter (f x) = 0)
    (hn : ¬ f =ᵐ[volume.restrict B] fun _ => Sym.replicate Q 0) :
    ∃ k P s S b, DLSMonomialExpansion (dlsEssentialRep f) α k P s S b ∧
      (P = 1 → 2 ≤ S.card ∨ 0 < s) ∧
      ∀ g ∈ S, ∃ A : ℂ →L[ℝ] Source n, Function.Injective A ∧ g = dlsMonomial P k A :=
  dls_proposition_5_1_ae hα hm hh hz hn

example (hm : IsDirMinimizing U f) (hc : ContinuousOn f B)
    (hD : 0 < dlsBallEnergy f 0 1) (ht : HasSobolevTrace U f f) :
    ∃ a ≥ (0:ℝ), Tendsto (dlsFrequency f 0) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
      ∃ γ > (0:ℝ), ∃ C > (0:ℝ), ∃ H₀ > (0:ℝ), ∃ D₀ ≥ (0:ℝ), D₀ = a*H₀ ∧
        (0 < D₀ ↔ f 0 = Sym.replicate Q 0) ∧
        ∀ r ∈ Ioc 0 1, DLSRateBounds f 0 a γ C H₀ D₀ r :=
  dls_proposition_5_2_corrected hm hc one_pos hD ht

assert_no_sorry LeanGeometry.QValued.dls_homogeneous_of_ae
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_1_ae
assert_no_sorry LeanGeometry.QValued.dls_scaled_height_center
assert_no_sorry LeanGeometry.QValued.dls_rate_nonzero_center
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_2_corrected
assert_no_sorry LeanGeometry.QValued.dls_rate_to_trace
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_2_up_to_trace

end LeanGeometryTests.QValuedTangentRepresentatives
