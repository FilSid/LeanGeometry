module

import LeanGeometry.Ilmanen1995.AnnularIndexMass
import LeanGeometry.Ilmanen1995.PrescribedComponentBands
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenAnnularIndexMass

open LeanGeometry.Ilmanen1995

assert_no_sorry HasSliceWinding.normalized_length_error
assert_no_sorry exists_common_slice_winding
assert_no_sorry deriv_prod_fixed_radius
assert_no_sorry continuous_angular_speed
assert_no_sorry radial_band_density_bounds
assert_no_sorry counted_hausdorff_area_eq_gram_integral
assert_no_sorry exists_smooth_annular_band
assert_no_sorry radial_slice_lintegral_eq
assert_no_sorry radial_band_mass_bounds
assert_no_sorry radial_length_lintegral_bounds
assert_no_sorry radial_mass_error_of_bounds
assert_no_sorry EmbeddedShrinkerChartAtlas.exists_polar_coordinates
assert_no_sorry EmbeddedShrinkerChartAtlas.polar_tangent
assert_no_sorry EmbeddedShrinkerChartAtlas.winding_of_polar_coordinates
assert_no_sorry EmbeddedShrinkerChartAtlas.exists_annular_index_and_mass

assert_no_sorry exists_smooth_level_transport
assert_no_sorry UnconditionalShrinkerAtlasData.isCompact_component_radial_band

open TopologicalSpace Metric Set
open scoped ENNReal

-- In the vanishing tilt case the area is exactly a positive integral
-- multiple of the plane disk area. Multiplicity is counted before immersion.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : EmbeddedShrinkerChartAtlas E)
    {q : E} {R K : ℝ} (U : Opens A.manifold)
    (hconn : IsConnected (U : Set A.manifold))
    (hr : ∀ x : U, ‖A.immersion x - q‖ ∈ Ioo 0 R)
    (hc : ∀ c d : ℝ, 0 < c → d < R → IsCompact {x : U | ‖A.immersion x - q‖ ∈ Icc c d})
    (hfin : ∀ y, (A.immersion ⁻¹' {y}).Finite)
    (hw : ∀ s ∈ Ioo 0 R, A.HasBoundedTraversalWindings q s K 0 0 U) :
    ∃ κ : ℕ, 0 < κ ∧ (A.regionMass U).toReal = κ * Real.pi * R^2 := by
  obtain ⟨κ, hκ, _, _, h, _⟩ := A.exists_annular_index_and_mass U hconn hr hc hfin
    (by norm_num) (by norm_num) (by simpa using Real.pi_pos) hw
  refine ⟨κ, hκ, sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
  simpa using h

end LeanGeometryTests.IlmanenAnnularIndexMass
