module

public import LeanGeometry.Ilmanen1995.MeasurableStrongTangent
public import LeanGeometry.Ilmanen1995.StaticShrinkerSpatialTangents
public import Mathlib.Geometry.Euclidean.Volume.Measure
import LeanGeometry.Ilmanen1995.PrescribedZoomSpatialTangents
import LeanGeometry.Ilmanen1995.PlanarStationaryMarks
import LeanGeometry.Ilmanen1995.C1TangentGraphMetric
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Abel

/-! # Flat stationary measures and full convergence to a tangent plane

A stationary measure supported on a two-plane is radial about every
point of that plane. Composing the dilation identities at two centers
gives translation invariance. Haar uniqueness and the unit disk mass
then determine the coefficient. All tangent subsequences at a strong
tangent point give this same marked plane.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [SecondCountableTopology E] in
private theorem map_translate_eq_of_two_dilations
    {μ : Measure E} (v : E)
    (h0 : dilateAreaMeasure 2 μ = μ)
    (hv : dilateAreaMeasure 2 (μ.map (fun x ↦ x-v)) = μ.map (fun x ↦ x-v)) :
    μ.map (fun x ↦ x-v) = μ := by
  have hm : Measurable (fun x : E ↦ x-v) := measurable_id.sub_const _
  have hp : Measurable (fun x : E ↦ x+v) := measurable_id.add_const _
  have hd : Measurable (fun x : E ↦ (2:ℝ) • x) := measurable_const.smul measurable_id
  have he : (fun x ↦ x-v) ∘ (fun x : E ↦ (2:ℝ) • x) =
      (fun x ↦ x+v) ∘ ((fun x : E ↦ (2:ℝ) • x) ∘ (fun x ↦ x-v)) := by
    ext x
    simp only [comp_apply, smul_sub, two_smul ℝ v]
    abel
  calc
    μ.map (fun x ↦ x-v) = (dilateAreaMeasure 2 μ).map (fun x ↦ x-v) := by rw [h0]
    _ = (dilateAreaMeasure 2 (μ.map (fun x ↦ x-v))).map (fun x ↦ x+v) := by
      rw [dilateAreaMeasure,dilateAreaMeasure,Measure.map_smul _ hm.aemeasurable,
        Measure.map_smul _ hp.aemeasurable,Measure.map_map hm hd,Measure.map_map hd hm,
        Measure.map_map hp (hd.comp hm),he]
    _ = μ := by
      rw [hv,Measure.map_map hp hm, show (fun x ↦ x+v) ∘ (fun x ↦ x-v) = id from
        funext fun x ↦ sub_add_cancel x v, Measure.map_id]

private theorem map_translate_eq_of_stationary_flat
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsStationarySurfaceVarifold W)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2)
    (hS : (surfaceVarifoldMass W).support ⊆ L) {v : E} (hv : v ∈ L) :
    (surfaceVarifoldMass W).map (fun x ↦ x-v) = surfaceVarifoldMass W := by
  have ha : ∀ᵐ q ∂W, q.1 ∈ L ∧ q.2 = SurfacePlane.ofSubmodule L hL := by
    have hh : ∀ᵐ q ∂W, q.1 ∈ (surfaceVarifoldMass W).support :=
      ae_of_ae_map measurable_fst.aemeasurable (Measure.support_mem_ae (μ := surfaceVarifoldMass W))
    filter_upwards [hh,Measure.support_mem_ae (μ := W)] with q hq hp
    exact ⟨hS hq, hW.mark_eq_of_support_subset_affinePlane L hL 0 isOpen_univ
      (fun x hx _ ↦ by rw [sub_zero]; exact hS hx) hp (mem_univ _)⟩
  apply map_translate_eq_of_two_dilations v
  · apply dilateAreaMeasure_eq_of_stationary_radialProjection W hW _ (by norm_num)
    filter_upwards [ha] with q hq
    rw [hq.2]
    exact Submodule.starProjection_eq_self_iff.mpr hq.1
  let V := parabolicSurfaceVarifoldRescale v 1 W
  let : IsFiniteMeasureOnCompacts V :=
    isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale v zero_lt_one W
  have hstat : IsStationarySurfaceVarifold V := by
    intro Y hY hYc
    unfold V
    rw [surfaceVarifoldFirstVariation_parabolicSurfaceVarifoldRescale v 1 W hY]
    simp only [inv_one,one_smul,one_mul]
    exact hW _ (hY.comp (contDiff_id.sub contDiff_const))
      (hYc.comp_homeomorph (Homeomorph.subRight v))
  have hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1 := by
    simp only [V,parabolicSurfaceVarifoldRescale,inv_one,one_pow,ENNReal.ofReal_one,one_smul]
    have hm : Measurable (fun q : SurfaceVarifoldPoint E ↦ (q.1-v,q.2)) :=
      (measurable_fst.sub_const v).prodMk measurable_snd
    have he : MeasurableSet {q : SurfaceVarifoldPoint E | q.2.val q.1 = q.1} :=
      measurableSet_eq_fun
        ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_fst).measurable
        measurable_fst
    rw [ae_map_iff hm.aemeasurable he]
    filter_upwards [ha] with q hq
    rw [hq.2]
    exact Submodule.starProjection_eq_self_iff.mpr (L.sub_mem hq.1 hv)
  simpa only [V,surfaceVarifoldMass_parabolicSurfaceVarifoldRescale,parabolicAreaRescale,
    inv_one,one_pow,ENNReal.ofReal_one,one_smul] using
    dilateAreaMeasure_eq_of_stationary_radialProjection V hstat hrad (by norm_num : (0:ℝ)<2)

/-- A stationary surface varifold supported in a two-plane has constant
weight there. The coefficient is fixed by one open unit ball. -/
public theorem IsStationarySurfaceVarifold.mass_eq_plane_of_support_subset
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsStationarySurfaceVarifold W)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2)
    (hS : (surfaceVarifoldMass W).support ⊆ L)
    {θ : ℝ} (hθ : surfaceVarifoldMass W (Metric.ball 0 1) = ENNReal.ofReal (Real.pi * θ)) :
    surfaceVarifoldMass W = ENNReal.ofReal θ • ((μHE[2] : Measure E).restrict L) := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let f : L → E := Subtype.val
  let ν := μ.comap f
  have he : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe L.isClosed_of_finiteDimensional.measurableSet
  have hr : range f = (L : Set E) := Subtype.range_coe
  have hm : ν.map f = μ := by
    rw [show ν = μ.comap f from rfl,he.map_comap,hr]
    exact Measure.restrict_eq_self_of_ae_mem (Filter.mem_of_superset Measure.support_mem_ae hS)
  let : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    rw [show ν = μ.comap f from rfl, Measure.comap_apply f he.injective
      (fun _ h ↦ he.measurableSet_image.mpr h) μ hK.isClosed.measurableSet]
    exact (hK.image continuous_subtype_val).measure_lt_top
  let : ν.IsAddLeftInvariant := by
    constructor
    intro v
    have hv : Measurable (fun x : L ↦ v+x) := measurable_const.add measurable_id
    have hv' : Measurable (fun x : E ↦ x - (-v.val)) := measurable_id.sub_const _
    have hcomp : f ∘ (fun x ↦ v+x) = (fun x ↦ x - (-v.val)) ∘ f := by
      ext x
      simp only [comp_apply, f, Submodule.coe_add, sub_neg_eq_add,add_comm]
    apply he.map_injective
    rw [Measure.map_map he.measurable hv,hcomp,← Measure.map_map hv' he.measurable,hm]
    exact map_translate_eq_of_stationary_flat hW L hL hS (L.neg_mem v.property)
  let σ : Measure L := μHE[2]
  let : σ.IsAddHaarMeasure := by
    change (μHE[2] : Measure L).IsAddHaarMeasure
    rw [← hL]
    infer_instance
  let c := ν.addHaarScalarFactor σ
  have heq : ν = (c : ℝ≥0∞) • σ := by
    simpa only [c,ENNReal.smul_def] using Measure.isAddLeftInvariant_eq_smul ν σ
  have hball : ν (Metric.ball 0 1) = ENNReal.ofReal (Real.pi * θ) := by
    change μ _ = _ at hθ
    rw [← hm,Measure.map_apply he.measurable Metric.isOpen_ball.measurableSet] at hθ
    exact hθ
  rw [heq,smul_apply,smul_eq_mul, show σ = μHE[2] from rfl,
    euclideanHausdorffArea_ball_of_finrank_two hL 0 zero_le_one,
    one_pow,mul_one,mul_comm,ENNReal.ofReal_mul Real.pi_pos.le] at hball
  have hc := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
    ENNReal.ofReal_ne_top).mp hball
  have hi : Isometry f := isometry_subtype_coe
  change μ = _
  rw [← hm,heq,Measure.map_smul _ he.measurable.aemeasurable, hc,show σ = μHE[2] from rfl,
    hi.map_euclideanHausdorffMeasure,hr]

/-- Two-dimensional Euclidean Hausdorff measure on the linear plane
represented by this orthogonal projection. -/
@[expose] public noncomputable def SurfacePlane.area (P : SurfacePlane E) : Measure E :=
  (μHE[2] : Measure E).restrict {x | P.val x = x}

omit [SecondCountableTopology E] in
/-- Disk area on the plane uses Euclidean normalization. -/
public theorem SurfacePlane.area_ball (P : SurfacePlane E) {r : ℝ} (hr : 0 ≤ r) :
    P.area (Metric.ball 0 r) = ENNReal.ofReal (Real.pi * r^2) := by
  obtain ⟨L,hL,hLP⟩ := P.property
  have he : {x | P.val x = x} = range (Subtype.val : L → E) := by
    rw [Subtype.range_coe, ← hLP]
    ext x
    exact Submodule.starProjection_eq_self_iff
  have hi : Isometry (Subtype.val : L → E) := isometry_subtype_coe
  rw [SurfacePlane.area,he,← hi.map_euclideanHausdorffMeasure,
    Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet]
  exact euclideanHausdorffArea_ball_of_finrank_two hL 0 hr

/-- The full joint tangent at a strong tangent point of a weak static
shrinker. The filter runs over all positive scales approaching zero. -/
public theorem HasStrongSurfaceTangent.vague_tendsto_plane_of_weakStaticShrinker
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {x : E} {θ : ℝ} (hpos : 0 < θ)
    (hθ : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball x r) /
      (Real.pi * r^2)) (𝓝[>] 0) (𝓝 θ))
    {P : SurfacePlane E}
    (ht : HasStrongSurfaceTangent (surfaceVarifoldMass W).support x P) :
    VagueMeasureTendsto (fun r ↦ parabolicSurfaceVarifoldRescale x r W) (𝓝[>] 0)
      ((ENNReal.ofReal θ • P.area).map (fun y ↦ (y,P))) := by
  intro f hf hc U hU
  change ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ z, f z ∂parabolicSurfaceVarifoldRescale x r W) ∈ U
  by_contra hn
  have hfreq := (not_eventually.mp hn).and_eventually (eventually_mem_set.mpr self_mem_nhdsWithin)
  obtain ⟨r,hz,hbad⟩ := exists_seq_forall_of_frequently hfreq
  have hr (i : ℕ) : 0 < r i := (hbad i).2
  have hr0 := tendsto_nhds_of_tendsto_nhdsWithin hz
  obtain ⟨φ,V,hφ,hreg,_,hv,hstat,hball,_⟩ :=
    exists_stationary_spatial_tangent_of_positive_density W hW x r hr hr0 hpos hθ
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hm := hv.surfaceVarifoldMass
  simp only [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale] at hm
  obtain ⟨L,hL,hLP⟩ := P.property
  have hS : (surfaceVarifoldMass V).support ⊆ L := by
    intro z hz'
    rw [SetLike.mem_coe, ← Submodule.starProjection_eq_self_iff, hLP]
    exact ht.projection_eq_of_vague_rescale (fun i ↦ hr (φ i))
      (hr0.comp hφ.tendsto_atTop) hm hz'
  have he : V = (ENNReal.ofReal θ • P.area).map (fun y ↦ (y,P)) := by
    have hmass := hstat.mass_eq_plane_of_support_subset L hL hS (θ := θ)
      (by simpa using hball 1 zero_lt_one)
    have he : {z | P.val z = z} = (L : Set E) := by
      rw [← hLP]
      ext z
      exact Submodule.starProjection_eq_self_iff
    rw [hstat.eq_map_of_support_subset_affinePlane L hL 0
      (fun z hz' ↦ by rw [sub_zero]; exact hS hz'),hmass,SurfacePlane.area,he,
      show SurfacePlane.ofSubmodule L hL = P from Subtype.ext hLP]
  rw [he] at hv
  obtain ⟨j,hj⟩ := ((hv f hf hc).eventually hU).exists
  exact (hbad (φ j)).1 hj

omit [SecondCountableTopology E] in
/-- The plane area is finite on compact subsets of the ambient space. -/
public theorem SurfacePlane.isFiniteMeasureOnCompacts_area (P : SurfacePlane E) :
    IsFiniteMeasureOnCompacts P.area := by
  constructor
  intro K hK
  obtain ⟨R,hR0,hR⟩ := hK.isBounded.subset_ball_lt 0 (0:E)
  exact (measure_mono hR).trans_lt (by rw [P.area_ball hR0.le]; exact ENNReal.ofReal_lt_top)

/-- The unmarked rescalings in the definition of local rectifiability
converge to the calibrated plane area with the same density. -/
public theorem HasStrongSurfaceTangent.vague_tendsto_area_of_weakStaticShrinker
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {x : E} {θ : ℝ} (hpos : 0 < θ)
    (hθ : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball x r) /
      (Real.pi * r^2)) (𝓝[>] 0) (𝓝 θ))
    {P : SurfacePlane E}
    (ht : HasStrongSurfaceTangent (surfaceVarifoldMass W).support x P) :
    VagueMeasureTendsto (fun r ↦ parabolicAreaRescale x r (surfaceVarifoldMass W))
      (𝓝[>] 0) (ENNReal.ofReal θ • P.area) := by
  have h := (ht.vague_tendsto_plane_of_weakStaticShrinker hW hpos hθ).surfaceVarifoldMass
  have hm : Measurable (fun z : E ↦ (z,P)) := measurable_id.prodMk measurable_const
  have he (μ : Measure E) : surfaceVarifoldMass (μ.map (fun z ↦ (z,P))) = μ := by
    rw [surfaceVarifoldMass,Measure.map_map measurable_fst hm]
    exact Measure.map_id
  simpa only [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale,he] using h

end LeanGeometry.Ilmanen1995
