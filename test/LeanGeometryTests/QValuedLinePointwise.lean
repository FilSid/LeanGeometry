module

import LeanGeometry.GMT.QValued.DLSIsolatedCentered
import LeanGeometry.GMT.QValued.DLSLinePointwise
import LeanGeometry.GMT.QValued.DLSSingularAll
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedLinePointwise
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open TopologicalSpace MeasureTheory
open scoped ENNReal
example {m n Q : ℕ} [NeZero n] [NeZero Q]
    {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q} (hmin : IsDirMinimizing Ω f) :
    IsClosed ((Subtype.val : Ω → Source m) ⁻¹' dlsSingularSet Ω f) ∧
      (m = 2 → (dlsSingularSet Ω f).Countable) ∧
      (3 ≤ m → dimH (dlsSingularSet Ω f) ≤ (m:ℝ≥0∞) - 2) := dls_theorem_0_11_all hmin
section
variable (d Q n : ℕ) [NeZero Q]
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q

example :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ f g : S → Z, MemSphereSobolev 2 f → MemSphereSobolev 2 g →
      ∃ (h : X → Z) (F G D : ℝ),
        HasSphereDirichletEnergy 1 f F ∧ HasSphereDirichletEnergy 1 g G ∧
        HasDirichletEnergy (dlsAnnulus (0:X) (1-ε) 1) h D ∧
        HasSobolevTrace (dlsAnnulus (0:X) (1-ε) 1) h (dlsAnnulusData (0:X) (1-ε) f g) ∧
        (∀ θ : S, h θ.val = g θ ∧ h ((1-ε) • θ.val) = f θ) ∧
        D ≤ C * (ε * F + ε * G + ε⁻¹ * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := dls_lemma_4_12_pointwise d Q n
end
example {n Q : ℕ} [NeZero n] [NeZero Q] {Ω : Opens (Source 2)}
    {f : Source 2 → Sym (Source n) Q} (hmin : IsDirMinimizing Ω f) :
    IsClosed ((Subtype.val : Ω → Source 2) ⁻¹' dlsSingularSet Ω f) ∧
      IsDiscrete (dlsSingularSet Ω f) ∧ dimH (dlsSingularSet Ω f) = 0 ∧
      ∀ K : Set (Source 2), IsCompact K → K ⊆ (Ω : Set (Source 2)) →
        (K ∩ dlsSingularSet Ω f).Finite :=
  dls_theorem_0_12 hmin
example {m n Q : ℕ} {Ω : Opens (Source m)}
    {f g : Source m → Sym (Source n) Q} (he : f =ᵐ[volume.restrict (Ω : Set (Source m))] g) :
    dlsSingularSet Ω f = dlsSingularSet Ω g :=
  dlsSingularSet_congr he
end

assert_no_sorry LeanGeometry.QValued.dls_theorem_0_11_all
assert_no_sorry LeanGeometry.QValued.dls_lemma_4_12_pointwise
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_12
assert_no_sorry LeanGeometry.QValued.dlsSingularSet_congr
assert_no_sorry LeanGeometry.QValued.MemSphereSobolev.existsUnique_sphereEnergy

end LeanGeometryTests.QValuedLinePointwise
