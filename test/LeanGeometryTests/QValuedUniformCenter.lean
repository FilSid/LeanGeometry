module

import LeanGeometry.GMT.QValued.DLSAngularTails
import LeanGeometry.GMT.QValued.DLSSmallFilling
import LeanGeometry.GMT.QValued.DLSUniformPoincare
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedUniformCenter
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {d Q : ℕ} [NeZero Q]
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)

example (hd : 3 ≤ d+1) :
    ∃ p C : ℝ, 2 < p ∧ 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (u : S → Sym (Source n) Q) (G : ℝ),
      HasSphereDirichletEnergy 1 u G →
      ∃ T, Integrable (fun θ => matchingDist (u θ) T ^ p) σ ∧
        (∫ θ : S, matchingDist (u θ) T ^ p ∂σ) ≤ C * (Real.sqrt G)^p :=
  dls_angular_moment_uniform hd Q

example (hd : 3 ≤ d+1) (Q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧
      ∀ (n : ℕ) (g : S → Sym (Source n) Q) (G : ℝ), HasSphereDirichletEnergy 1 g G →
      (∫ θ : S, matchingDist (g θ) (Sym.replicate Q 0)^2 ∂σ) ≤ G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (ball 0 1) h D ∧
        HasSobolevTrace ⟨ball 0 1,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧ D ≤ C*G := by
  obtain ⟨C,hC,hC',h⟩ := dls_small_filling_uniform hd Q 1 zero_le_one
  exact ⟨C,hC,hC',fun n g G hg he => h n g G hg 0 (by rwa [one_mul])⟩

assert_no_sorry LeanGeometry.QValued.dls_uniform_good_center
assert_no_sorry LeanGeometry.QValued.dls_uniform_poincare
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.moving
assert_no_sorry LeanGeometry.QValued.dls_angular_moment_uniform
assert_no_sorry LeanGeometry.QValued.dls_angular_tails_uniform
assert_no_sorry LeanGeometry.QValued.dls_small_filling_uniform

end LeanGeometryTests.QValuedUniformCenter
