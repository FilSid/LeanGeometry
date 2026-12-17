module

import LeanGeometry.GMT.QValued.DLSAnnulusPoincare
import LeanGeometry.GMT.QValued.DLSInterpolation
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedAnnulus
open LeanGeometry.QValued Metric MeasureTheory Set
open scoped ENNReal
section
variable {d : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
example (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (R ε : ℝ), 0 < R → 0 < ε → ε < 1 →
      ∀ (f g : S → Sym (Source n) Q) (F G : ℝ),
      HasSphereDirichletEnergy (R*(1-ε)) f F → HasSphereDirichletEnergy R g G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsAnnulus x (R*(1-ε)) R) h D ∧
        HasSobolevTrace (dlsAnnulus x (R*(1-ε)) R) h (dlsAnnulusData x (R*(1-ε)) f g) ∧
        D ≤ C * ε * R * (F + G) +
          C / (ε*R) * (R^d * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := dls_lemma_2_15 hd Q n

example (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ (f g : S → Sym (Source n) Q) (F G : ℝ),
      HasSphereDirichletEnergy 1 f F → HasSphereDirichletEnergy 1 g G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsAnnulus (0:X) (1-ε) 1) h D ∧
        HasSobolevTrace (dlsAnnulus (0:X) (1-ε) 1) h (dlsAnnulusData (0:X) (1-ε) f g) ∧
        D ≤ C * (ε * F + ε * G + ε⁻¹ * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := dls_lemma_4_12 hd Q n
end
assert_no_sorry LeanGeometry.QValued.dlsAnnulus
assert_no_sorry LeanGeometry.QValued.dls_annulus_frontier_subset
assert_no_sorry LeanGeometry.QValued.dls_annulus_lipschitz
assert_no_sorry LeanGeometry.QValued.dls_annulus_connected
assert_no_sorry LeanGeometry.QValued.dls_angular_poincare
assert_no_sorry LeanGeometry.QValued.dls_lipschitz_inverse
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.retract
assert_no_sorry LeanGeometry.QValued.dlsBlend
assert_no_sorry LeanGeometry.QValued.dlsBlendGradient
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.blend
assert_no_sorry LeanGeometry.QValued.dlsInnerWeight
assert_no_sorry LeanGeometry.QValued.dlsOuterWeight
assert_no_sorry LeanGeometry.QValued.dlsShellWeight
assert_no_sorry LeanGeometry.QValued.dls_shellWeight_integral
assert_no_sorry LeanGeometry.QValued.dls_innerWeight_deriv
assert_no_sorry LeanGeometry.QValued.dls_outerWeight_deriv
assert_no_sorry LeanGeometry.QValued.dls_blend_profile_bounds
assert_no_sorry LeanGeometry.QValued.dls_dist_contDiff
assert_no_sorry LeanGeometry.QValued.dls_blend_gradient_estimate
assert_no_sorry LeanGeometry.QValued.IsDLSShell.integral_le
assert_no_sorry LeanGeometry.QValued.MemSphereSobolev.memLp_dist
assert_no_sorry LeanGeometry.QValued.dlsBlendCost
assert_no_sorry LeanGeometry.QValued.dls_blend_cost_integral
assert_no_sorry LeanGeometry.QValued.dlsAnnulusBlend
assert_no_sorry LeanGeometry.QValued.dls_annulus_blend_energy
assert_no_sorry LeanGeometry.QValued.dlsAnnulusData
assert_no_sorry LeanGeometry.QValued.dls_annulus_trace_of_density
assert_no_sorry LeanGeometry.QValued.dls_annulus_blend_trace
assert_no_sorry LeanGeometry.QValued.dls_annulus_interpolation
assert_no_sorry LeanGeometry.QValued.dls_lemma_2_15
assert_no_sorry LeanGeometry.QValued.dls_lemma_4_12

end LeanGeometryTests.QValuedAnnulus
