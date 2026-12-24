module

import LeanGeometry.GMT.QValued.DLSRadialComparison
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedAngular
open LeanGeometry.QValued Metric MeasureTheory Set Filter
open scoped ENNReal
section
variable {m Q n : ℕ} {c : Source (m+1)} {R A B : ℝ}
    {f a : Source (m+1) → Sym (Source n) Q}

example (hf : MemMetricSobolev (ball c R) 2 f) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasSobolevTrace ⟨ball c r,isOpen_ball⟩ f f :=
  dls_ae_ball_trace hf

example (hm : 3 ≤ m+1) (hR : 0 < R)
    (hmin : IsDirMinimizing ⟨ball c R,isOpen_ball⟩ f)
    (hD : HasDirichletEnergy (ball c R) f A)
    (ht : HasSobolevTrace ⟨ball c R,isOpen_ball⟩ f a)
    (hB : HasSphereDirichletEnergy R (dlsSphereSlice c R a) B) :
    A ≤ R / (((m+1:ℕ):ℝ)-2) * B :=
  hmin.radial_comparison hm hR hD ht hB

example (hm : 3 ≤ m+1) (hR : 0 < R)
    (hB : HasSphereDirichletEnergy R (dlsSphereSlice c R a) B) :
    HasSobolevTrace ⟨ball c R,isOpen_ball⟩ (dlsSphereSlice c R a ∘ dlsDirection c) a :=
  hB.1.radial_trace hm hR
end
assert_no_sorry LeanGeometry.QValued.dlsSphereVector
assert_no_sorry LeanGeometry.QValued.IsWeakSpherePartial
assert_no_sorry LeanGeometry.QValued.IsSphereSobolevBound
assert_no_sorry LeanGeometry.QValued.MemSphereSobolev
assert_no_sorry LeanGeometry.QValued.IsLeastSphereSobolevBound
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy
assert_no_sorry LeanGeometry.QValued.dlsSphereSlice
assert_no_sorry LeanGeometry.QValued.IsWeakSpherePartial.ae_eq
assert_no_sorry LeanGeometry.QValued.MemSphereSobolev.exists_least_bound
assert_no_sorry LeanGeometry.QValued.MemSphereSobolev.existsUnique_sphereEnergy
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.le_of_bound
assert_no_sorry LeanGeometry.QValued.dlsDirection
assert_no_sorry LeanGeometry.QValued.dls_direction_polar
assert_no_sorry LeanGeometry.QValued.dls_polar_embedding
assert_no_sorry LeanGeometry.QValued.dls_ae_direction
assert_no_sorry LeanGeometry.QValued.dls_aemeasurable_direction
assert_no_sorry LeanGeometry.QValued.IsDLSShell
assert_no_sorry LeanGeometry.QValued.IsDLSShell.ball
assert_no_sorry LeanGeometry.QValued.IsDLSShell.annulus
assert_no_sorry LeanGeometry.QValued.IsDLSShell.integrable_product
assert_no_sorry LeanGeometry.QValued.IsDLSShell.integral_spheres
assert_no_sorry LeanGeometry.QValued.IsDLSShell.memLp_product
assert_no_sorry LeanGeometry.QValued.IsDLSShell.memLp_lift
assert_no_sorry LeanGeometry.QValued.IsWeakSpherePartial.radial
assert_no_sorry LeanGeometry.QValued.IsDLSShell.radial_weight
assert_no_sorry LeanGeometry.QValued.IsSphereSobolevBound.radial
assert_no_sorry LeanGeometry.QValued.MemSphereSobolev.radial
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.le_bound_integral
assert_no_sorry LeanGeometry.QValued.IsSphereSobolevBound.radial_energy
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.radial
assert_no_sorry LeanGeometry.QValued.dls_hausdorff_ac_toSphere
assert_no_sorry LeanGeometry.QValued.dls_ae_boundary_of_spheres
assert_no_sorry LeanGeometry.QValued.dls_center_add_direction
assert_no_sorry LeanGeometry.QValued.dls_radial_locallyIntegrable
assert_no_sorry LeanGeometry.QValued.dls_ae_lebesgue_polar
assert_no_sorry LeanGeometry.QValued.IsDLSShell.density_of_lebesgue
assert_no_sorry LeanGeometry.QValued.IsDLSShell.radial_density
assert_no_sorry LeanGeometry.QValued.dls_ae_ball_trace
assert_no_sorry LeanGeometry.QValued.MemSphereSobolev.radial_trace
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.radial_comparison

end LeanGeometryTests.QValuedAngular
