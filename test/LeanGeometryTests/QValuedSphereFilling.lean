module

import LeanGeometry.GMT.QValued.DLSFilling
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedSphereFilling
open LeanGeometry.QValued Metric MeasureTheory Set
open scoped ENNReal
section
variable {d : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "𝔹" => ball (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
example (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : S → Sym (Source n) Q) (G : ℝ),
      HasSphereDirichletEnergy 1 g G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ), HasDirichletEnergy 𝔹 h D ∧
        HasSobolevTrace ⟨𝔹,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧
        D ≤ C * G + C * ∫ θ : S, matchingDist (g θ) (Sym.replicate Q 0) ^ 2 ∂σ := dls_corollary_2_16 hd Q n
end
assert_no_sorry LeanGeometry.QValued.IsSphereSobolevBound.radial_one
assert_no_sorry LeanGeometry.QValued.dlsQuadraticFill
assert_no_sorry LeanGeometry.QValued.dls_quadratic_gradient
assert_no_sorry LeanGeometry.QValued.dls_filling_center
assert_no_sorry LeanGeometry.QValued.dls_corollary_2_16

end LeanGeometryTests.QValuedSphereFilling
