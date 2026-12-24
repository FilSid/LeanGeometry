module

import LeanGeometry.GMT.QValued.DLSHomogeneousMeasure
import LeanGeometry.GMT.QValued.DLSSphereMeasure
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedSphereMeasure
open LeanGeometry.QValued MeasureTheory Set Filter Metric TauCeti
open scoped ENNReal Manifold
variable (m : ℕ)
local notation "X" => Source (m+1)
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)

example : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ σ =
    letI : Fact (Module.finrank ℝ X = m+1) := ⟨by simp [Source]⟩
    c • riemannianVolume 𝓘(ℝ, Source m) S :=
  dls_toSphere_eq_smul_riemannianVolume m

example : letI : Fact (Module.finrank ℝ X = m+1) := ⟨by simp [Source]⟩
    ae σ = ae (riemannianVolume 𝓘(ℝ, Source m) S) :=
  dls_ae_toSphere_eq_riemannianVolume m

example (g : S → ℝ) (p : ℝ≥0∞) :
    letI : Fact (Module.finrank ℝ X = m+1) := ⟨by simp [Source]⟩
    MemLp g p σ ↔ MemLp g p (riemannianVolume 𝓘(ℝ, Source m) S) :=
  dls_memLp_toSphere_iff_riemannianVolume m g p

example (g : S → ℝ) :
    letI : Fact (Module.finrank ℝ X = m+1) := ⟨by simp [Source]⟩
    Integrable g σ ↔ Integrable g (riemannianVolume 𝓘(ℝ, Source m) S) :=
  dls_integrable_toSphere_iff_riemannianVolume m g
assert_no_sorry LeanGeometry.QValued.dls_homogeneous_measure
assert_no_sorry LeanGeometry.QValued.dls_toSphere_eq_smul_riemannianVolume
assert_no_sorry LeanGeometry.QValued.dls_ae_toSphere_eq_riemannianVolume
assert_no_sorry LeanGeometry.QValued.dls_memLp_toSphere_iff_riemannianVolume
assert_no_sorry LeanGeometry.QValued.dls_integrable_toSphere_iff_riemannianVolume

end LeanGeometryTests.QValuedSphereMeasure
