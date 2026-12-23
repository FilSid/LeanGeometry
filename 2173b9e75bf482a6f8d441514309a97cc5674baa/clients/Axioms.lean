module

import all LeanGeometryTests.FixedTimeSlice
import LeanGeometry.MeanCurvatureFlow.Material
import LeanGeometry.GMT.Varifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Util.AssertNoSorry

/-!
# A fixed smooth slice has a countably rectifiable image

The chart domains in a material cover carry the sup norm. Transport the
coordinates to Euclidean space before applying the normalized area estimate.
Compactness is needed only for truncating the cover to one common radius.
-/

open Set MeasureTheory LeanGeometry.Huisken1990
open scoped Manifold ContDiff NNReal

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "e(" n ")" => EuclideanSpace.equiv (Fin n) ℝ

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P] [MeasurableSpace P]

namespace LeanGeometry.Huisken1990.SmoothMaterialCover

variable (B : SmoothMaterialCover n P) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : P → E}

/-- Every material point lies in an open ball in Euclidean chart coordinates. -/
theorem exists_mem_chart_ball (p : P) :
    ∃ (r : ℕ) (i : Fin B.count),
      p ∈ (B.coords.chart i ∘ e(n)) '' Metric.ball 0 (r : ℝ) := by
  obtain ⟨i, x, rfl⟩ := B.coords.cover p
  obtain ⟨r, hr⟩ := exists_nat_gt (dist ((e(n)).symm x) 0)
  exact ⟨r, i, (e(n)).symm x, hr, congrArg (B.coords.chart i) ((e(n)).apply_symm_apply x)⟩

/-- On a compact material space the same integer radius works for every chart
and does not depend on the map to be parametrized. -/
theorem exists_uniform_chart_radius [CompactSpace P] :
    ∃ r : ℕ, ∀ p : P, ∃ i : Fin B.count,
      p ∈ (B.coords.chart i ∘ e(n)) '' Metric.closedBall 0 (r : ℝ) := by
  let U (r : ℕ) := ⋃ i, (B.coords.chart i ∘ e(n)) '' Metric.ball 0 (r : ℝ)
  have ho (r : ℕ) : IsOpen (U r) := by
    apply isOpen_iUnion
    intro i
    rw [image_comp]
    exact (B.open_chart i).isOpenMap _ ((e(n)).toHomeomorph.isOpenMap _ Metric.isOpen_ball)
  have hc : (univ : Set P) ⊆ ⋃ r, U r := by
    intro p _
    obtain ⟨r, i, hp⟩ := B.exists_mem_chart_ball p
    exact mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨i, hp⟩⟩
  have hm : Monotone U := fun _ _ h ↦ iUnion_mono fun _ ↦
    image_mono (Metric.ball_subset_ball (Nat.cast_le.mpr h))
  obtain ⟨r, hr⟩ := isCompact_univ.elim_directed_cover U ho hc hm.directed_le
  refine ⟨r, fun p ↦ ?_⟩
  obtain ⟨i, hp⟩ := mem_iUnion.mp (hr (mem_univ p))
  exact ⟨i, image_mono Metric.ball_subset_closedBall hp⟩

/-- Smooth material charts followed by a C¹ map are Lipschitz on each closed ball. -/
theorem exists_lipschitzOnWith_chart (hF : ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, E) 1 F)
    (i : Fin B.count) (r : ℕ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (F ∘ B.coords.chart i ∘ e(n)) (Metric.closedBall 0 (r : ℝ)) := by
  have h : ContDiff ℝ 1 (F ∘ B.coords.chart i ∘ e(n)) :=
    (hF.comp ((B.smooth_chart i).of_le (by simp))).contDiff.comp (e(n)).contDiff
  exact h.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)

/-- Exact countable cover, with no discarded null set and no compactness assumption. -/
theorem exists_countable_lipschitz_cover (hF : ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, E) 1 F) :
    ∃ K : Fin B.count → ℕ → ℝ≥0,
      (∀ i r, LipschitzOnWith (K i r) (F ∘ B.coords.chart i ∘ e(n))
        (Metric.closedBall 0 (r : ℝ))) ∧
      range F = ⋃ i, ⋃ r : ℕ, (F ∘ B.coords.chart i ∘ e(n)) '' Metric.closedBall 0 (r : ℝ) := by
  choose K hK using B.exists_lipschitzOnWith_chart hF
  refine ⟨K, hK, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨r, i, x, hx, rfl⟩ := B.exists_mem_chart_ball p
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨r, x, Metric.ball_subset_closedBall hx, rfl⟩⟩
  · refine iUnion_subset fun i ↦ iUnion_subset fun r ↦ ?_
    rintro _ ⟨x, _, rfl⟩
    exact mem_range_self _

/-- A single radius gives a finite cover simultaneously for all C¹ maps.
Only the Lipschitz constants depend on the map. -/
theorem exists_finite_lipschitz_cover [CompactSpace P] :
    ∃ r : ℕ, ∀ F : P → E, ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, E) 1 F →
      ∃ K : Fin B.count → ℝ≥0,
        (∀ i, LipschitzOnWith (K i) (F ∘ B.coords.chart i ∘ e(n))
          (Metric.closedBall 0 (r : ℝ))) ∧
        range F = ⋃ i, (F ∘ B.coords.chart i ∘ e(n)) '' Metric.closedBall 0 (r : ℝ) := by
  obtain ⟨r, hr⟩ := B.exists_uniform_chart_radius
  refine ⟨r, fun F hF ↦ ?_⟩
  choose K hK using fun i ↦ B.exists_lipschitzOnWith_chart hF i r
  refine ⟨K, hK, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := hr p
    exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  · refine iUnion_subset fun i ↦ ?_
    rintro _ ⟨x, _, rfl⟩
    exact mem_range_self _

variable [MeasurableSpace E] [BorelSpace E]

include B in
theorem countablyRectifiable_range (hF : ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, E) 1 F) :
    TauCeti.CountablyRectifiable n (range F) := by
  obtain ⟨_, hK, hcover⟩ := B.exists_countable_lipschitz_cover hF
  rw [hcover]
  exact .iUnion fun i ↦ .iUnion fun r ↦ .of_lipschitzOnWith (hK i r)

include B in
/-- Truncating the cover controls normalized Hausdorff measure of the entire image. -/
theorem euclideanHausdorffMeasure_range_lt_top [CompactSpace P]
    (hF : ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, E) 1 F) :
    μHE[n] (range F) < ⊤ := by
  obtain ⟨r, hr⟩ := B.exists_finite_lipschitz_cover (E := E)
  obtain ⟨K, hK, hcover⟩ := hr F hF
  rw [hcover, ← biUnion_univ]
  refine measure_biUnion_lt_top finite_univ fun i _ ↦ ?_
  refine ((hK i).euclideanHausdorffMeasure_image_le n).trans_lt ?_
  rw [← ENNReal.coe_pow, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (isCompact_closedBall _ _).measure_lt_top

assert_no_sorry exists_countable_lipschitz_cover
assert_no_sorry exists_finite_lipschitz_cover
assert_no_sorry countablyRectifiable_range
assert_no_sorry euclideanHausdorffMeasure_range_lt_top

end LeanGeometry.Huisken1990.SmoothMaterialCover

namespace LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow

variable [IsManifold 𝓘(ℝ, V(n)) ∞ P] {I : Set ℝ} (A : GeneralSmoothFlow n P I) {t : ℝ}

/-- The material parametrizations work at every actual time, including both endpoints. -/
theorem exists_countable_lipschitz_slice_cover (B : SmoothMaterialCover n P) (ht : t ∈ I) :
    ∃ K : Fin B.count → ℕ → ℝ≥0,
      (∀ i r, LipschitzOnWith (K i r) ((fun p ↦ A.position (t, p)) ∘ B.coords.chart i ∘ e(n))
        (Metric.closedBall 0 (r : ℝ))) ∧
      range (fun p ↦ A.position (t, p)) =
        ⋃ i, ⋃ r : ℕ, ((fun p ↦ A.position (t, p)) ∘ B.coords.chart i ∘ e(n)) ''
          Metric.closedBall 0 (r : ℝ) :=
  B.exists_countable_lipschitz_cover ((A.immersion t ht).contMDiff.of_le (by simp))

/-- The compact slice carrier supplies measurability, rectifiability and the area bound
required of a carrier in a rectifiable varifold representation. -/
theorem slice_carrier [CompactSpace P] [BorelSpace P] (ht : t ∈ I) :
    let M := range (fun p ↦ A.position (t, p))
    MeasurableSet M ∧ TauCeti.CountablyRectifiable n M ∧ μHE[n] M < ⊤ := by
  let B := classicalMaterialCover n P
  have hF := (A.immersion t ht).contMDiff
  exact ⟨(isCompact_range hF.continuous).measurableSet,
    B.countablyRectifiable_range (hF.of_le (by simp)),
    B.euclideanHausdorffMeasure_range_lt_top (hF.of_le (by simp))⟩

assert_no_sorry exists_countable_lipschitz_slice_cover
assert_no_sorry slice_carrier

/-- Regression at the two endpoints of an arbitrary closed interval. -/
theorem slice_carrier_endpoints [CompactSpace P] [BorelSpace P] {a b : ℝ} (hab : a ≤ b)
    (G : GeneralSmoothFlow n P (Icc a b)) :
    TauCeti.CountablyRectifiable n (range fun p ↦ G.position (a, p)) ∧
    TauCeti.CountablyRectifiable n (range fun p ↦ G.position (b, p)) :=
  ⟨(G.slice_carrier (left_mem_Icc.mpr hab)).2.1, (G.slice_carrier (right_mem_Icc.mpr hab)).2.1⟩

assert_no_sorry slice_carrier_endpoints

end LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow

/-- Static regression on the actual inclusion of the embedded unit sphere, including n = 0. -/
theorem unit_sphere_carrier (n : ℕ) :
    TauCeti.CountablyRectifiable n (Metric.sphere (0 : V(n+1)) 1) ∧
      μHE[n] (Metric.sphere (0 : V(n+1)) 1) < ⊤ := by
  let S := Metric.sphere (0 : V(n+1)) 1
  let B := classicalMaterialCover n S
  have : Fact (Module.finrank ℝ V(n+1) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, V(n+1)) 1 (Subtype.val : S → V(n+1)) :=
    contMDiff_coe_sphere
  simpa only [Subtype.range_coe] using
    And.intro (B.countablyRectifiable_range hc) (B.euclideanHausdorffMeasure_range_lt_top hc)

assert_no_sorry unit_sphere_carrier

/-!
# Ambient planes of compact embedded slices

The graph measure below uses the pushforward of induced area.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow

open Set MeasureTheory LeanGeometry.GMT.Varifold
open scoped Manifold ContDiff

/-- An off-image value independent of the material manifold, even when it is empty. -/
theorem nonempty_hypersurface_plane (n : ℕ) :
    Nonempty (OpenGA.Grassmannian V(n+1) n) := by
  have h : Module.finrank ℝ V(n) ≤ Module.finrank ℝ V(n+1) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact Nat.le_succ n
  obtain ⟨L, hL⟩ := finrank_le_iff_exists_linearMap.mp h
  exact ⟨⟨L.range, (LinearMap.finrank_range_of_inj hL).trans finrank_euclideanSpace_fin⟩⟩

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
  {I : Set ℝ} (A : GeneralSmoothFlow n P I) {t : ℝ}

/-- At a single injective slice the material plane descends to a Borel field.
It is continuous on the carrier, with pointwise agreement at every material point.
The graph and weight identities retain the pushforward area measure. -/
theorem exists_ambient_slice_plane (ht : t ∈ I)
    (hinj : Function.Injective (fun p ↦ A.position (t, p))) :
    let F := fun p ↦ A.position (t, p)
    let M := range F
    MeasurableSet M ∧ TauCeti.CountablyRectifiable n M ∧ μHE[n] M < ⊤ ∧
      ∃ (T : P → OpenGA.Grassmannian V(n+1) n) (Q : V(n+1) → OpenGA.Grassmannian V(n+1) n),
        Continuous T ∧ Measurable Q ∧ ContinuousOn Q M ∧ Q ∘ F = T ∧
        (∀ p, (Q (F p)).plane = (mvfderiv 𝓘(ℝ, V(n)) F p).range) ∧
        (A.inducedArea t).map (fun p ↦ (F p, T p)) =
          ((A.inducedArea t).map F).map (fun x ↦ (x, Q x)) ∧
        weight ((A.inducedArea t).map (fun p ↦ (F p, T p))) = (A.inducedArea t).map F := by
  intro F M
  obtain ⟨hm, hr, ha⟩ := A.slice_carrier ht
  obtain ⟨T, hc, hplane, hw⟩ := exists_continuous_slice_plane A ht
  have hF : Continuous F := (A.immersion t ht).contMDiff.continuous
  have he := hF.isClosedEmbedding hinj
  obtain ⟨Q, hQ, heq⟩ := he.measurableEmbedding.exists_measurable_extend hc.measurable
    (fun _ ↦ nonempty_hypersurface_plane n)
  refine ⟨hm, hr, ha, T, Q, hc, hQ, ?_, heq, ?_, ?_, hw⟩
  · change ContinuousOn Q (range F)
    rw [← image_univ, he.isInducing.continuousOn_image_iff, heq]
    exact hc.continuousOn
  · intro p
    rw [show Q (F p) = T p from congrFun heq p]
    exact hplane p
  · have hgraph : Measurable (fun x ↦ (x, Q x)) := measurable_id.prodMk hQ
    rw [Measure.map_map hgraph hF.measurable, ← heq]
    rfl

assert_no_sorry nonempty_hypersurface_plane
assert_no_sorry exists_ambient_slice_plane

/-- Both endpoints, including when the interval consists of one point. -/
theorem exists_ambient_slice_plane_at_endpoints {a b : ℝ} (hab : a ≤ b)
    (G : GeneralSmoothFlow n P (Icc a b)) (ht : t = a ∨ t = b)
    (hinj : Function.Injective (fun p ↦ G.position (t, p))) :
    let F := fun p ↦ G.position (t, p)
    ∃ Q : V(n+1) → OpenGA.Grassmannian V(n+1) n,
      Measurable Q ∧ ContinuousOn Q (range F) ∧
      ∀ p, (Q (F p)).plane = (mvfderiv 𝓘(ℝ, V(n)) F p).range := by
  have h : t ∈ Icc a b := by
    rcases ht with rfl | rfl
    · exact left_mem_Icc.mpr hab
    · exact right_mem_Icc.mpr hab
  obtain ⟨_, _, _, _, Q, _, hm, hc, _, hp, _⟩ := G.exists_ambient_slice_plane h hinj
  exact ⟨Q, hm, hc, hp⟩

assert_no_sorry exists_ambient_slice_plane_at_endpoints

example [IsEmpty P] (ht : t ∈ I) :
    ∃ Q : V(n+1) → OpenGA.Grassmannian V(n+1) n,
      Measurable Q ∧ ContinuousOn Q (range fun p ↦ A.position (t, p)) := by
  obtain ⟨_, _, _, _, Q, _, hm, hc, _⟩ :=
    A.exists_ambient_slice_plane ht (fun {p} ↦ isEmptyElim p)
  exact ⟨Q, hm, hc⟩

end LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
#print axioms LeanGeometry.Huisken1990.SmoothMaterialCover.exists_mem_chart_ball
#print axioms LeanGeometry.Huisken1990.SmoothMaterialCover.exists_uniform_chart_radius
#print axioms LeanGeometry.Huisken1990.SmoothMaterialCover.exists_lipschitzOnWith_chart
#print axioms LeanGeometry.Huisken1990.SmoothMaterialCover.exists_countable_lipschitz_cover
#print axioms LeanGeometry.Huisken1990.SmoothMaterialCover.exists_finite_lipschitz_cover
#print axioms LeanGeometry.Huisken1990.SmoothMaterialCover.countablyRectifiable_range
#print axioms LeanGeometry.Huisken1990.SmoothMaterialCover.euclideanHausdorffMeasure_range_lt_top
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.exists_countable_lipschitz_slice_cover
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.slice_carrier
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.slice_carrier_endpoints
#print axioms unit_sphere_carrier
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.nonempty_hypersurface_plane
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.exists_ambient_slice_plane
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.exists_ambient_slice_plane_at_endpoints
