module

import LeanGeometry.GMT.QValued.DLSBranchSplit
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedBranchSplit
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
local notation "X" => Source 2
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "Γ" => sphere (0:X) (1/2)
local notation "Σ₁" => sphere (0:X) 1
variable {n Q : ℕ} {α : ℝ} {F : X → Sym (Source n) Q}
local notation "Y" => Source n
example [NeZero n] [NeZero Q] (hα : 0 < α)
    (hc : ContinuousOn F 𝔹) (hh : IsDLSHomogeneous F 0 1 α) (hm : IsDirMinimizing 𝒟 F)
    (hz : ∀ x ∈ 𝔹, sheetBarycenter (F x) = 0) (hn : ∃ x ∈ 𝔹, F x ≠ Sym.replicate Q 0) :
    (∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K+L=Q ∧
      ∃ (U : X → Sym Y K) (V : X → Sym Y L),
        ContinuousOn U Γ ∧ ContinuousOn V Γ ∧
        (∀ x ∈ Γ, (U x).val + (V x).val = (F x).val) ∧
        ∀ x ∈ Γ, ∀ a ∈ U x, a ∉ V x) ∨
    (∃ P K : ℕ, 1 < P ∧ 0 < K ∧ P*K=Q ∧
      ∃ A : X → Y, ContinuousOn A Σ₁ ∧
        (∀ x ∈ Σ₁, (F ((1/2:ℝ) • dlsPowerPoint P x)).val =
          ∑ i : Fin P, Multiset.replicate K (A (dlsOrbitPoint i x))) ∧
        ∀ x ∈ Σ₁, Function.Injective (fun i : Fin P => A (dlsOrbitPoint i x))) :=
  dls_branch_split hα hc hh hm hz hn
end

assert_no_sorry LeanGeometry.QValued.dlsMonomial_continuousOn
assert_no_sorry LeanGeometry.QValued.dls_branch_split

end LeanGeometryTests.QValuedBranchSplit
