module

import LeanGeometry.GMT.QValued.DLSIsolatedInduction
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedIsolatedInduction
open LeanGeometry.QValued TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n Q : ℕ} {Ω : Opens (Source 2)} {f : Source 2 → Sym (Source n) Q} {x : Source 2}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "Z" => Sym Y Q
variable [NeZero n] [NeZero Q]

example (hstep : DLSIsolatedCenteredStep n Q) (hmin : IsDirMinimizing Ω f)
    (hc : ContinuousOn f Ω) (hx : x ∈ (Ω : Set X)) :
    ∀ᶠ z in 𝓝[≠] x, ∀ᶠ w in 𝓝 z, dlsSupportCard (f w) = dlsSupportCard (f z) :=
  dls_isolated_support_of_centered hstep hmin hc hx

example (hstep : ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ {U : Opens X} {v : X → Sym (Source n) q} {x : X},
    IsDLSCenteredMinimizer U v → x ∈ (U : Set X) → v x = Sym.replicate q 0 →
    (∀ (K : ℕ) [NeZero K], K < q → ∀ (u : X → Sym (Source n) K),
      IsDirMinimizing (dlsUnitBall X) u → ContinuousOn u (ball 0 1) →
      ∀ᶠ z in 𝓝[≠] (0:X), ∀ᶠ w in 𝓝 z, dlsSupportCard (u w) = dlsSupportCard (u z)) →
    ∀ᶠ z in 𝓝[≠] x, ∀ᶠ w in 𝓝 z, dlsSupportCard (v w) = dlsSupportCard (v z))
    (hmin : IsDirMinimizing Ω f) :
    IsClosed ((Subtype.val : Ω → X) ⁻¹' dlsSingularSet Ω f) ∧
    IsDiscrete (dlsSingularSet Ω f) ∧ dimH (dlsSingularSet Ω f) = 0 ∧
    ∀ K : Set X, IsCompact K → K ⊆ (Ω : Set X) → (K ∩ dlsSingularSet Ω f).Finite :=
  dls_theorem_0_12_of_centered hstep hmin

assert_no_sorry LeanGeometry.QValued.DLSIsolatedCenteredStep
assert_no_sorry LeanGeometry.QValued.dls_isolated_support_of_centered
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_12_of_centered

end LeanGeometryTests.QValuedIsolatedInduction
