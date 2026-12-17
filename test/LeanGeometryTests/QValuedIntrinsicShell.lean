module

import LeanGeometry.GMT.QValued.DLSIntrinsicInterpolation
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedIntrinsicShell
open LeanGeometry.QValued MeasureTheory Set Filter Metric TopologicalSpace Bornology Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {d n Q : ℕ} {a R r ε F G D : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "𝒜" => dlsAnnulus (0:X) a R
local notation "μA" => volume.restrict (𝒜 : Set X)
local notation "M" => ((d+1:ℕ):ℝ)
local notation "E" => dlsIntrinsicEnergyCost Q
variable {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}

example (Q n : ℕ) (hd : 2 ≤ d+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : S → Sym (Source n) Q) (b : Fin (d+1) → S → ℝ),
      IsSphereSobolevBound 2 g b →
      ∃ T, (∫ θ : S, matchingDist (g θ) T ^ 2 ∂σ) ≤ C * ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ :=
  dls_intrinsic_angular_poincare Q n hd

example (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ (f g : S → Sym (Source n) Q) (F G : ℝ),
      HasSphereDirichletEnergy 1 f F → HasSphereDirichletEnergy 1 g G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsAnnulus (0:X) (1-ε) 1) h D ∧
        HasSobolevTrace (dlsAnnulus (0:X) (1-ε) 1) h (dlsAnnulusData (0:X) (1-ε) f g) ∧
        D ≤ C * (ε * F + ε * G + ε⁻¹ * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) :=
  dls_lemma_4_12_intrinsic hd Q n

assert_no_sorry LeanGeometry.QValued.dls_matching_net
assert_no_sorry LeanGeometry.QValued.dls_least_lp_radius
assert_no_sorry LeanGeometry.QValued.dls_intrinsic_poincare_of_probes
assert_no_sorry LeanGeometry.QValued.dls_intrinsic_angular_poincare
assert_no_sorry LeanGeometry.QValued.dls_constant_energy
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.shell
assert_no_sorry LeanGeometry.QValued.dlsShellPath
assert_no_sorry LeanGeometry.QValued.dlsShellTime_lipschitz
assert_no_sorry LeanGeometry.QValued.dlsShellPath_energy
assert_no_sorry LeanGeometry.QValued.dlsIntrinsicPath_tendsto
assert_no_sorry LeanGeometry.QValued.dlsDoubleShellPath
assert_no_sorry LeanGeometry.QValued.dlsShellPath_trace
assert_no_sorry LeanGeometry.QValued.dlsDoubleShellPath_trace
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.annulus_split
assert_no_sorry LeanGeometry.QValued.dlsDoubleShellPath_energy
assert_no_sorry LeanGeometry.QValued.dls_intrinsic_thick
assert_no_sorry LeanGeometry.QValued.dls_lemma_4_12_intrinsic

end LeanGeometryTests.QValuedIntrinsicShell
