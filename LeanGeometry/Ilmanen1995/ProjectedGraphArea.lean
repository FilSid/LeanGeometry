module

public import LeanGeometry.Ilmanen1995.ProjectedSurfaceChart
public import LeanGeometry.Ilmanen1995.ImmersedChartAreaFormula

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Graph area and identification of the weak limit's marks -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E} {m : ℝ}

/-- The projected parameters use the existing calibrated Gram area
on their actual open domain. No condition on the graph map off the
domain is needed. -/
public theorem IsProjectedSurfaceChart.area
    (h : IsProjectedSurfaceChart A U p V G) :
    (μHE[2] : Measure E).restrict (A ∩ U) =
      ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G := by
  have ⟨_,hv,he,_,hf⟩ := h
  have hm : AEMeasurable G ((volume.withDensity (coareaAreaDensity G V)).restrict V) :=
    hf.continuousOn.aemeasurable hv.measurableSet
  ext S hs
  have ht : MeasurableSet (G ⁻¹' S ∩ V) := by
    have hemb := MeasurableEmbedding.subtype_coe hv.measurableSet
    have hm' : MeasurableSet (Subtype.val ⁻¹' (G ⁻¹' S) : Set V) :=
      hf.continuousOn.domRestrict.measurable hs
    simpa only [image_preimage_eq_inter_range,Subtype.range_coe] using
      hemb.measurableSet_image.mpr hm'
  have he' : S ∩ (A ∩ U) = G '' (G ⁻¹' S ∩ V) := by
    rw [← he,image_preimage_inter]
  rw [Measure.restrict_apply hs,Measure.map_apply_of_aemeasurable hm hs,
    Measure.restrict_apply' hv.measurableSet,he']
  exact euclideanHausdorffMeasure_image_eq_gramArea hv hf
    (fun z hz ↦ (h.regular.2.2 z hz).2.2.2) h.regular.2.1 inter_subset_right ht

/-- On an entire such patch of constant density the original mass is
exactly that multiplicity times the graph's area. -/
public theorem HasSurfaceTangentGraph.restrict_projected_chart
    (hg : HasSurfaceTangentGraph W A θ τ)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass W).support U p V G)
    (hm : ∀ a ∈ V, θ (G a) = m) :
    (surfaceVarifoldMass W).restrict U = ENNReal.ofReal m •
      ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G := by
  obtain ⟨_,_,_,_,_,_,_,_,ha,_,_,_,_,hμ,_⟩ := hg
  let B := (surfaceVarifoldMass W).support
  have hu := h.1.measurableSet
  rw [← h.area]
  change (surfaceVarifoldMass W).restrict U = ENNReal.ofReal m • (μHE[2] : Measure E).restrict (B ∩ U)
  conv_lhs =>
    rw [hμ,ha,restrict_withDensity hu,Measure.restrict_restrict hu,inter_comm U]
  rw [← withDensity_const]
  apply withDensity_congr_ae
  have hb : MeasurableSet B := Measure.isClosed_support.measurableSet
  filter_upwards [ae_restrict_mem (hb.inter hu)] with z hz
  obtain ⟨a,ha,rfl⟩ := (show z ∈ G '' V from h.2.2.1.symm ▸ hz)
  rw [hm _ ha]

/-- The chart's actual tangent plane equals the marked plane almost
everywhere over the patch, with no extra choice of planes. -/
public theorem HasSurfaceTangentGraph.ae_projected_chart
    (hg : HasSurfaceTangentGraph W A θ τ)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass W).support U p V G) :
    ∀ᵐ q ∂W, q.1 ∈ U → ∃ a : V, q.1 = G a ∧
      q.2 = chartSurfacePlane G a (h.regular.2.2 a a.property).2.2.2 := by
  obtain ⟨_,hAm,_,hτ,hA,_,_,_,_,_,_,ht,_,_,he⟩ := hg
  let Q (q : SurfaceVarifoldPoint E) := q.1 ∈ U → ∃ a : V, q.1 = G a ∧
      q.2 = chartSurfacePlane G a (h.regular.2.2 a a.property).2.2.2
  change ∀ᵐ q ∂W, Q q
  have hh : ∀ b : A, Q (b.val,τ b) := by
    intro b hu
    have hb := h.regular.1 b.val ⟨hA b.property,hu⟩
    refine ⟨⟨p b.val,hb.1⟩,hb.2.symm,?_⟩
    refine Eq.symm (((ht b).1 _).mp ?_)
    have hpb : p b.val ∈ V := hb.1
    have hs := h.strong_tangent hpb
    let P := chartSurfacePlane G (p b.val) (h.regular.2.2 _ hpb).2.2.2
    exact Eq.mp (congrArg (fun z ↦ HasStrongSurfaceTangent (surfaceVarifoldMass W).support z P)
      hb.2) hs
  let f := fun b : A ↦ (b.val,τ b)
  have hf : Measurable f := measurable_subtype_coe.prodMk hτ
  generalize hn : (((μHE[2] : Measure E).restrict A).withDensity
    (fun x ↦ ENNReal.ofReal (θ x))).comap (Subtype.val : A → E) = ν at he
  have hw : W = ν.map f := he
  rw [hw]
  let : StandardBorelSpace A := hAm.standardBorel
  have hi : Injective f := fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)
  exact (hf.measurableEmbedding hi).ae_map_iff.mpr (Eventually.of_forall hh)

end LeanGeometry.Ilmanen1995
