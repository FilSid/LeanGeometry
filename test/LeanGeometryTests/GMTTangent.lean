module

import GMTFoundations.GMT.ApproxTangent
import LeanGeometry.GMT.Rectifiable.HalfPlane
import TauCeti.Geometry.MeasureTheory.Rectifiable.Subspace
import Mathlib.Util.AssertNoSorry

/-! Local codimension-one tangents. The conclusion concerns almost every carrier point.
The edge test rules out replacing this by a pointwise statement. -/

open GMTFoundations GMTFoundations.GMT LeanGeometry.GMT MeasureTheory Metric Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace GMTTangentTests

private theorem unit_ae {n : ℕ} (hn : 2 ≤ n) {Ω S : Set (Rn n)}
    (hΩ : IsOpen Ω) (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    (hr : TauCeti.CountablyRectifiable (n - 1) S)
    (hf : ∀ K, IsCompact K → K ⊆ Ω → μHE[n - 1] (K ∩ S) < ∞) :
    ∀ᵐ x ∂μHE[n - 1].restrict S, ∃! P : OpenGA.Grassmannian (Rn n) (n - 1),
      HasUnitTangentAt S x P := by
  obtain ⟨f, hlip, hnull⟩ := hr.exists_lipschitzWith_cover
  have hrect : IsCountablyRectifiable n (n - 1) S :=
    ⟨f, hlip, hausdorffN_eq_zero_iff_euclidean.mpr hnull⟩
  have hgood := measure_not_forall_exists_isGoodPiece hn hΩ hS hSΩ hrect
    fun K hK hKΩ => (hf K hK hKΩ).ne
  apply (ae_restrict_iff' hS).mpr
  rw [ae_iff]
  refine measure_mono_null ?_ hgood
  rintro x hx
  push Not at hx
  refine ⟨hx.1, fun h => hx.2 ?_⟩
  obtain ⟨ν, hν, ht⟩ := exists_tendsto_integral_blowup hn h
  have hne : ν ≠ 0 := norm_pos_iff.mp (hν.symm ▸ one_pos)
  let P : OpenGA.Grassmannian (Rn n) (n - 1) :=
    ⟨(ℝ ∙ ν)ᗮ, finrank_orthogonal_span_singleton' (by omega) hne⟩
  have hu : HasUnitTangentAt S x P := by
    refine ⟨one_pos, ?_, fun φ => ?_⟩
    · obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds (hSΩ hx.1))
      refine ⟨closedBall x r, closedBall_mem_nhds x hr, ?_⟩
      rw [Measure.restrict_apply measurableSet_closedBall]
      exact hf _ (isCompact_closedBall x r) hsub
    · have lim := ht φ φ.continuous φ.hasCompactSupport
      rw [hyperplane_eq_orthogonal] at lim
      rw [one_mul]
      exact lim
  exact ⟨P, hu, fun Q hQ => (HasFlatTangentAt.unique hQ hu).1⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ}

private theorem plane_rectifiable (P : OpenGA.Grassmannian E k) :
    TauCeti.CountablyRectifiable k (P.plane : Set E) := by
  simpa only [P.finrank_plane] using P.plane.countablyRectifiable

private theorem plane_finite (P : OpenGA.Grassmannian E k) :
    IsLocallyFiniteMeasure (μHE[k].restrict (P.plane : Set E)) := by
  rw [restrict_plane_eq_map_volume]
  refine ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
  rw [Measure.map_apply measurable_subtype_coe measurableSet_ball]
  refine (measure_mono (t := ball (0 : P.plane) (1 + dist x 0)) ?_).trans_lt measure_ball_lt_top
  intro y hy
  change dist (y : E) x < 1 at hy
  change dist (y : E) 0 < 1 + dist x 0
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_left hy _)

private theorem plane_subset {P : OpenGA.Grassmannian (Rn 3) 2} {S : Set (Rn 3)}
    (hs : MeasurableSet S) (hp : S ⊆ (P.plane : Set (Rn 3))) :
    ∀ᵐ x ∂μHE[2].restrict S, ∃! Q : OpenGA.Grassmannian (Rn 3) 2, HasUnitTangentAt S x Q := by
  have := plane_finite P
  refine unit_ae (n := 3) (by decide) isOpen_univ hs (subset_univ _)
    ((plane_rectifiable P).mono hp) fun K hK _ => ?_
  have h : (μHE[2].restrict (P.plane : Set (Rn 3))) K < ∞ := hK.measure_lt_top
  rw [Measure.restrict_apply hK.measurableSet] at h
  exact (measure_mono (inter_subset_inter Subset.rfl hp)).trans_lt h

private theorem plane (P : OpenGA.Grassmannian (Rn 3) 2) :
    ∀ᵐ x ∂μHE[2].restrict (P.plane : Set (Rn 3)),
      ∀ Q : OpenGA.Grassmannian (Rn 3) 2, HasUnitTangentAt (P.plane : Set (Rn 3)) x Q ↔ Q = P := by
  have hs := P.plane.isClosed_of_finiteDimensional.measurableSet
  filter_upwards [plane_subset (P := P) hs Subset.rfl, ae_restrict_mem hs] with x hx hp Q
  have hu := hasUnitTangentAt_plane (P := P) hp
  exact ⟨fun h => hx.unique h hu, fun h => h.symm ▸ hu⟩

private theorem edge {P : OpenGA.Grassmannian (Rn 3) 2} {v : Rn 3}
    (hv : v ∈ P.plane) (hne : v ≠ 0) :
    (∀ᵐ x ∂μHE[2].restrict (halfPlane P v),
      ∃! Q : OpenGA.Grassmannian (Rn 3) 2, HasUnitTangentAt (halfPlane P v) x Q) ∧
    (∀ Q : OpenGA.Grassmannian (Rn 3) 2, ¬ HasUnitTangentAt (halfPlane P v) 0 Q) :=
  ⟨plane_subset (P := P) (isClosed_halfPlane P v).measurableSet (fun _ h => h.1),
    fun _ => not_hasFlatTangentAt_halfPlane hv hne⟩

assert_no_sorry measure_not_forall_exists_isGoodPiece
assert_no_sorry exists_tendsto_integral_blowup
assert_no_sorry unit_ae
assert_no_sorry plane
assert_no_sorry edge

end GMTTangentTests
