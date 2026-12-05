module

public import LeanGeometry.Ilmanen1995.ChartArea
public import LeanGeometry.Ilmanen1995.TriangleStokes
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! # Material area of a curvilinear triangulation

The inverse material chart transports the induced Gram area measure.
The boundary of every coordinate triangle has zero area, including after
a differentiable face parametrization. Consequently a geometric interior
disjointness condition suffices for summing the material area integrals.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open LeanGeometry.Huisken1990 (surfaceDensity)
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

private theorem chart_preimage_image_inter_target {M : Type*} [TopologicalSpace M]
    (a : OpenPartialHomeomorph M Plane) {p : Plane → M}
    (hp : EqOn p a.symm a.target) {S : Set Plane} (hS : S ⊆ a.target) :
    p ⁻¹' (p '' S) ∩ a.target = S := by
  ext z
  constructor
  · rintro ⟨⟨w, hw, hwz⟩, hz⟩
    have h := a.symm.injOn (hS hw) hz ((hp (hS hw)).symm.trans (hwz.trans (hp hz)))
    exact h ▸ hw
  · intro hz
    exact ⟨⟨z, hz, rfl⟩, hS hz⟩

private theorem chart_image_subset_source {M : Type*} [TopologicalSpace M]
    (a : OpenPartialHomeomorph M Plane) {p : Plane → M}
    (hp : EqOn p a.symm a.target) {S : Set Plane} (hS : S ⊆ a.target) :
    p '' S ⊆ a.source := by
  rintro _ ⟨z, hz, rfl⟩
  rw [hp (hS hz)]
  exact a.map_target (hS hz)

/-- The Gram measure assigns zero area to the material image of a compact
chart set of zero planar volume. Global injectivity of the surface immersion
is irrelevant because the pushforward here is the inverse material chart. -/
public theorem measure_material_chart_image_eq_zero {M E : Type*} [TopologicalSpace M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure M) (a : OpenPartialHomeomorph M Plane) (p : Plane → M)
    (hp : Measurable p) (hInv : EqOn p a.symm a.target) (F : Plane → E)
    (hμ : μ.restrict a.source = (volume.withDensity (coareaAreaDensity F a.target)).map p)
    {S : Set Plane} (hS : IsCompact S) (hST : S ⊆ a.target) (h₀ : volume S = 0) :
    μ (p '' S) = 0 := by
  have hP : ContinuousOn p a.target := a.symm.continuousOn.congr hInv
  have hPS : MeasurableSet (p '' S) := (hS.image_of_continuousOn (hP.mono hST)).isClosed.measurableSet
  have hSupp : p '' S ⊆ a.source := chart_image_subset_source a hInv hST
  have hRestrict : μ.restrict a.source (p '' S) = μ (p '' S) := by
    rw [Measure.restrict_apply hPS, inter_eq_left.mpr hSupp]
  rw [← hRestrict, hμ, Measure.map_apply hp hPS,
    withDensity_apply _ (hp hPS), coareaAreaDensity, lintegral_indicator a.open_target.measurableSet,
    Measure.restrict_restrict a.open_target.measurableSet, inter_comm,
    chart_preimage_image_inter_target a hInv hST, Measure.restrict_eq_zero.mpr h₀, lintegral_zero_measure]

/-- On the image of a compact coordinate region, integration uses the
actual induced surface density in that chart. The scalar field can be
signed, as required for intrinsic Gaussian curvature. -/
public theorem integral_material_chart_image_eq_integral_surfaceDensity
    {M E : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure M) (a : OpenPartialHomeomorph M Plane) (p : Plane → M)
    (hp : Measurable p) (hInv : EqOn p a.symm a.target) (F : Plane → E)
    (hF : ContDiffOn ℝ 1 F a.target)
    (hμ : μ.restrict a.source = (volume.withDensity (coareaAreaDensity F a.target)).map p)
    {S : Set Plane} (hS : IsCompact S) (hST : S ⊆ a.target) (K : M → ℝ) (hK : Measurable K) :
    (∫ x in p '' S, K x ∂μ) = ∫ z in S, K (p z) * surfaceDensity F frame z := by
  have hP : ContinuousOn p a.target := a.symm.continuousOn.congr hInv
  have hPS : MeasurableSet (p '' S) := (hS.image_of_continuousOn (hP.mono hST)).isClosed.measurableSet
  have hSupp : p '' S ⊆ a.source := chart_image_subset_source a hInv hST
  let d := coareaAreaDensity F a.target
  have hd : Measurable d := measurable_coareaAreaDensity a.open_target hF
  have hdFin : ∀ᵐ z ∂(volume : Measure Plane).restrict (p ⁻¹' (p '' S)), d z < (⊤ : ℝ≥0∞) := by
    apply ae_of_all
    intro z
    by_cases hz : z ∈ a.target
    · simp [d, coareaAreaDensity, hz]
    · simp [d, coareaAreaDensity, hz]
  rw [← Measure.restrict_restrict_of_subset (μ := μ) hSupp, hμ,
    setIntegral_map hPS hK.aestronglyMeasurable hp.aemeasurable,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hd hdFin _ (hp hPS)]
  have hEq : EqOn (fun z : Plane ↦ (d z).toReal • K (p z))
      (a.target.indicator (fun z ↦ K (p z) * surfaceDensity F frame z)) (p ⁻¹' (p '' S)) := by
    intro z _
    dsimp only
    by_cases hz : z ∈ a.target
    · rw [show d z = ENNReal.ofReal (surfaceDensity F frame z) by simp [d, coareaAreaDensity, hz],
        ENNReal.toReal_ofReal (show 0 ≤ surfaceDensity F frame z from Real.sqrt_nonneg _), smul_eq_mul, indicator_of_mem hz, mul_comm]
    · simp [d, coareaAreaDensity, hz]
  rw [setIntegral_congr_fun (hp hPS) hEq, integral_indicator a.open_target.measurableSet,
    Measure.restrict_restrict a.open_target.measurableSet, inter_comm,
    chart_preimage_image_inter_target a hInv hST]

private theorem volume_horizontal_graph_eq_zero (f : ℝ → ℝ) (hf : Measurable f) :
    volume {z : Plane | z.2 = f z.1} = 0 := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hS : MeasurableSet {z : Plane | z.2 = f z.1} :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  apply Measure.measure_prod_null_of_ae_null hS
  apply ae_of_all
  intro x
  change volume {y : ℝ | y = f x} = 0
  exact measure_singleton (f x)

private theorem volume_vertical_line_eq_zero (x : ℝ) :
    volume {z : Plane | z.1 = x} = 0 := by
  rw [show {z : Plane | z.1 = x} = ({x} : Set ℝ) ×ˢ (univ : Set ℝ) by
    ext z
    simp]
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, measure_singleton, zero_mul]

/-- The three sides of the standard triangle have zero planar area. -/
public theorem volume_frontier_standardCoordinateTriangle :
    volume (frontier standardCoordinateTriangle) = 0 := by
  let A : Set Plane := {z | z.1 = 0}
  let B : Set Plane := {z | z.2 = 0}
  let C : Set Plane := {z | z.2 = 1 - z.1}
  have hA : volume A = 0 := volume_vertical_line_eq_zero 0
  have hB : volume B = 0 := volume_horizontal_graph_eq_zero (fun _ ↦ 0) measurable_const
  have hC : volume C = 0 := volume_horizontal_graph_eq_zero (fun x ↦ 1 - x) (measurable_const.sub measurable_id)
  suffices hsub : frontier standardCoordinateTriangle ⊆ A ∪ B ∪ C from
    measure_mono_null hsub (measure_union_null (measure_union_null hA hB) hC)
  intro z hz
  have hClosed := isCompact_standardCoordinateTriangle.isClosed
  rw [frontier, hClosed.closure_eq] at hz
  rcases hz with ⟨⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, hnot⟩
  by_contra! h
  have hx : z.1 ≠ 0 := fun he ↦ h (Or.inl (Or.inl he))
  have hy : z.2 ≠ 0 := fun he ↦ h (Or.inl (Or.inr he))
  have hd : z.2 ≠ 1 - z.1 := fun he ↦ h (Or.inr he)
  let U : Set Plane := {w | 0 < w.1 ∧ 0 < w.2 ∧ w.2 < 1 - w.1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_const.sub continuous_fst)))
  have hSub : U ⊆ standardCoordinateTriangle := by
    intro w hw
    rcases hw with ⟨hx, hy, hd⟩
    exact ⟨⟨hx.le, by linarith⟩, ⟨hy.le, hd.le⟩⟩
  exact hnot (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (hU.mem_nhds ⟨lt_of_le_of_ne hx₀ (Ne.symm hx), lt_of_le_of_ne hy₀ (Ne.symm hy),
      lt_of_le_of_ne hy₁ hd⟩) hSub))

/-- A differentiable curved face sends the boundary of its parameter
triangle to a null set for the material Gram measure. -/
public theorem measure_material_triangle_frontier_eq_zero {M E : Type*}
    [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure M) (a : OpenPartialHomeomorph M Plane) (p : Plane → M)
    (hp : Measurable p) (hInv : EqOn p a.symm a.target) (F : Plane → E)
    (hμ : μ.restrict a.source = (volume.withDensity (coareaAreaDensity F a.target)).map p)
    (q : Plane → Plane) (hq : DifferentiableOn ℝ q standardCoordinateTriangle)
    (hImage : MapsTo q standardCoordinateTriangle a.target) :
    μ ((p ∘ q) '' frontier standardCoordinateTriangle) = 0 := by
  let D := standardCoordinateTriangle
  have hClosed : IsClosed D := isCompact_standardCoordinateTriangle.isClosed
  have hSub : frontier D ⊆ D := hClosed.frontier_subset
  have hK : IsCompact (frontier D) :=
    isCompact_standardCoordinateTriangle.of_isClosed_subset isClosed_frontier hSub
  have : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [image_comp]
  refine measure_material_chart_image_eq_zero μ a p hp hInv F hμ
    (hK.image_of_continuousOn (hq.continuousOn.mono hSub)) (image_subset_iff.mpr (hImage.mono hSub Subset.rfl)) ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hq.mono hSub)
    volume_frontier_standardCoordinateTriangle

/-- A geometrically disjoint system of face interiors gives compact
material faces with area-null pairwise overlaps. For this step there is
no need to prescribe how the edges or vertices meet. -/
public theorem compact_aedisjoint_material_triangle_images
    {M E T : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure M) (a : T → OpenPartialHomeomorph M Plane) (p : T → Plane → M)
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : T → Plane → E) (hμ : ∀ i,
      μ.restrict (a i).source = (volume.withDensity (coareaAreaDensity (F i) (a i).target)).map (p i))
    (q : T → Plane → Plane) (hq : ∀ i, DifferentiableOn ℝ (q i) standardCoordinateTriangle)
    (hImage : ∀ i, MapsTo (q i) standardCoordinateTriangle (a i).target)
    (hDisjoint : Pairwise (Disjoint on fun i ↦ (p i ∘ q i) '' interior standardCoordinateTriangle)) :
    let piece (i : T) := (p i ∘ q i) '' standardCoordinateTriangle
    (∀ i, IsCompact (piece i)) ∧ Pairwise (AEDisjoint μ on piece) := by
  intro piece
  have hCompact (i : T) : IsCompact (piece i) :=
    isCompact_standardCoordinateTriangle.image_of_continuousOn
      (((a i).symm.continuousOn.congr (hInv i)).comp ((hq i).continuousOn) (hImage i))
  refine ⟨hCompact, ?_⟩
  have hB (i : T) : μ ((p i ∘ q i) '' frontier standardCoordinateTriangle) = 0 :=
    measure_material_triangle_frontier_eq_zero μ (a i) (p i) (hp i) (hInv i)
      (F i) (hμ i) (q i) (hq i) (hImage i)
  intro i j hij
  change μ (piece i ∩ piece j) = 0
  refine measure_mono_null ?_ (measure_union_null (hB i) (hB j))
  rintro x ⟨⟨zᵢ, hzi, hxi⟩, ⟨zⱼ, hzj, hxj⟩⟩
  have hf := isCompact_standardCoordinateTriangle.isClosed.closure_eq
  by_cases hi : zᵢ ∈ interior standardCoordinateTriangle
  · by_cases hj : zⱼ ∈ interior standardCoordinateTriangle
    · exact False.elim (Set.disjoint_left.mp (hDisjoint hij) ⟨zᵢ, hi, hxi⟩ ⟨zⱼ, hj, hxj⟩)
    · exact Or.inr ⟨zⱼ, ⟨hf.symm ▸ hzj, hj⟩, hxj⟩
  · exact Or.inl ⟨zᵢ, ⟨hf.symm ▸ hzi, hi⟩, hxi⟩


/-- A boundary-adapted family of faces has the same material
area integral on its open and closed cuts. The boundary adaptation
is expressed by the fact that the removed set lies on the face skeleton. -/
public theorem material_open_cut_ae_eq_of_triangle_cover
    {M E T : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype T]
    (μ : Measure M) (a : T → OpenPartialHomeomorph M Plane) (p : T → Plane → M)
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : T → Plane → E) (hμ : ∀ i,
      μ.restrict (a i).source = (volume.withDensity (coareaAreaDensity (F i) (a i).target)).map (p i))
    (q : T → Plane → Plane) (hq : ∀ i, DifferentiableOn ℝ (q i) standardCoordinateTriangle)
    (hImage : ∀ i, MapsTo (q i) standardCoordinateTriangle (a i).target)
    {cut : Set M} (hInside : cut ⊆ ⋃ i, (p i ∘ q i) '' standardCoordinateTriangle)
    (hBoundary : (⋃ i, (p i ∘ q i) '' standardCoordinateTriangle) \ cut ⊆
      ⋃ i, (p i ∘ q i) '' frontier standardCoordinateTriangle) :
    cut =ᵐ[μ] ⋃ i, (p i ∘ q i) '' standardCoordinateTriangle := by
  have h₀ : μ (⋃ i, (p i ∘ q i) '' frontier standardCoordinateTriangle) = 0 := by
    apply measure_iUnion_null
    intro i
    exact measure_material_triangle_frontier_eq_zero μ (a i) (p i) (hp i) (hInv i)
      (F i) (hμ i) (q i) (hq i) (hImage i)
  rw [ae_eq_set, sdiff_eq_empty.mpr hInside, measure_empty]
  exact ⟨rfl, measure_mono_null hBoundary h₀⟩


end LeanGeometry.Ilmanen1995
