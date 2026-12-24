module

import LeanGeometry.GMT.QValued.DLSCubeJacobian
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCubeFilling
open LeanGeometry.QValued MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology

variable {d : ℕ} {R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "M" => ((d+1:ℕ):ℝ)
local notation "H" => dlsCubeGauge
variable {x y : Source (d+1)}
attribute [local instance] matchingMetric
variable {n Q : ℕ}

example (f : S → ℝ) (g : Fin (d+1) → S → ℝ)
    (hf : Integrable f σ) (hg : ∀ i, Integrable (g i) σ)
    (hw : ∀ i, IsWeakSpherePartial f (g i) i) :
    ∀ᵐ θ : S ∂σ, ∑ i, θ.val i * g i θ = 0 := dls_weak_sphere_tangent hf hg hw

example (hR : 0 < R) (hy : y ∈ frontier (dlsClosedCube x R)) :
    dlsCubePolar x R (dlsDirection x y) = y := dlsCubePolar_direction hR hy

example (φ : X → Sym (Source n) Q) (hf : MemCubeBoundarySobolev x R φ) :
    ∃! F, HasCubeBoundaryEnergy x R φ F := hf.existsUnique_energy

example [NeZero Q] (hd : 2 ≤ d+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : X) {r : ℝ}, 0 < r →
      ∀ {φ : X → Sym (Source n) Q} {F : ℝ}, HasCubeBoundaryEnergy z r φ F →
      ∃ (g : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsOpenCube z r) g D ∧
        HasSobolevTrace (dlsOpenCube z r) g φ ∧
        EqOn g φ (frontier (dlsClosedCube z r)) ∧ D ≤ C*(2*r)*F :=
  dls_lemma_E_2 Q n hd

example (θ : S) (i : Fin (d+1)) :
    (dlsCubeFaceGram θ i).det = (θ.val i)^2 := dlsCubeFaceGram_det θ i

example (φ : X → Sym (Source n) Q) (F : ℝ) (hR : 0 < R) :
    HasCubeBoundaryEnergy x R φ F ↔ MemCubeBoundarySobolev x R φ ∧
      ∃ b, IsLeastSphereSobolevBound 2 (φ ∘ dlsCubePolar x R) b ∧
        F = ∫ θ, dlsCubePhysicalDensity R b θ ∂σ := hasCubeBoundaryEnergy_iff_physical hR


assert_no_sorry LeanGeometry.QValued.dls_weak_sphere_tangent
assert_no_sorry LeanGeometry.QValued.IsLeastSphereSobolevBound.erase
assert_no_sorry LeanGeometry.QValued.dlsOpenCube
assert_no_sorry LeanGeometry.QValued.dlsCubeGauge
assert_no_sorry LeanGeometry.QValued.dlsCubePolar
assert_no_sorry LeanGeometry.QValued.dlsOpenCube_frontier
assert_no_sorry LeanGeometry.QValued.dls_cube_dist_le
assert_no_sorry LeanGeometry.QValued.dls_cube_ofLp_le
assert_no_sorry LeanGeometry.QValued.dlsOpenCube_subset_ball
assert_no_sorry LeanGeometry.QValued.dlsOpenCube_bounded
assert_no_sorry LeanGeometry.QValued.dlsCubeGauge_bound
assert_no_sorry LeanGeometry.QValued.dlsCubeGauge_pos
assert_no_sorry LeanGeometry.QValued.dlsCubeGauge_le
assert_no_sorry LeanGeometry.QValued.dlsCubeGauge_radius
assert_no_sorry LeanGeometry.QValued.dlsCubePolar_mem
assert_no_sorry LeanGeometry.QValued.dlsCubePolar_direction
assert_no_sorry LeanGeometry.QValued.dlsCubeGauge_lipschitz
assert_no_sorry LeanGeometry.QValued.dlsCubePolar_lipschitz
assert_no_sorry LeanGeometry.QValued.dls_ae_cube_boundary
assert_no_sorry LeanGeometry.QValued.MemCubeBoundarySobolev
assert_no_sorry LeanGeometry.QValued.dlsCubeSector
assert_no_sorry LeanGeometry.QValued.dlsCubeAngularDensity
assert_no_sorry LeanGeometry.QValued.HasCubeBoundaryEnergy
assert_no_sorry LeanGeometry.QValued.MemCubeBoundarySobolev.existsUnique_energy
assert_no_sorry LeanGeometry.QValued.HasCubeBoundaryEnergy.angular
assert_no_sorry LeanGeometry.QValued.MemCubeBoundarySobolev.radial_trace
assert_no_sorry LeanGeometry.QValued.dls_intrinsic_radial_collar
assert_no_sorry LeanGeometry.QValued.dlsClosedCube_lower_corner
assert_no_sorry LeanGeometry.QValued.dls_lemma_E_2
assert_no_sorry LeanGeometry.QValued.dlsCubeFaceGram
assert_no_sorry LeanGeometry.QValued.dlsCubeFaceGram_det
assert_no_sorry LeanGeometry.QValued.dls_cube_direction_derivative
assert_no_sorry LeanGeometry.QValued.dlsCubeInverseJacobian
assert_no_sorry LeanGeometry.QValued.dlsCubeFaceGram_of_derivative
assert_no_sorry LeanGeometry.QValued.dlsCubeInverseJacobian_eq
assert_no_sorry LeanGeometry.QValued.dlsCubePhysicalDensity
assert_no_sorry LeanGeometry.QValued.dlsCubePhysicalDensity_eq
assert_no_sorry LeanGeometry.QValued.hasCubeBoundaryEnergy_iff_physical

end LeanGeometryTests.QValuedCubeFilling
