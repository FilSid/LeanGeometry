module

public import LeanGeometry.Ilmanen1995.ProjectedGraphArea
import all LeanGeometry.Ilmanen1995.MaterialSurfaceVarifold
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The actual marked graph measure on a regular patch -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

open Huisken1990 InnerProductSpace

variable {A U : Set E} {V : Set Plane} {p : E →L[ℝ] Plane} {G : Plane → E}

/-- The actual position–plane map in these chart coordinates. -/
@[expose] public noncomputable def IsProjectedSurfaceChart.marked
    (h : IsProjectedSurfaceChart A U p V G) (a : V) : SurfaceVarifoldPoint E :=
  (G a,chartSurfacePlane G a (h.regular.2.2 _ a.property).2.2.2)

/-- Continuity of the mark needs only a continuous differential. -/
public theorem IsProjectedSurfaceChart.continuous_marked
    (h : IsProjectedSurfaceChart A U p V G) : Continuous h.marked := by
  let v (a : V) (i : Fin 2) := fderiv ℝ G a (frame i)
  have hv (i : Fin 2) : Continuous (fun a : V ↦ v a i) :=
    ((h.2.2.2.2.continuousOn_fderiv_of_isOpen h.2.1 le_rfl).clm_apply
      continuousOn_const).domRestrict
  have hD (a : V) (i : Fin 2) : ContinuousAt (fun b : V ↦ dualTangent (v b) i) a := by
    have hc (j : Fin 2) : ContDiffAt ℝ 1 (fun q : Fin 2 → E ↦ q j) (v a) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ E) j).contDiffAt
    exact (contDiffAt_dualTangent hc (h.regular.2.2 _ a.property).2.2.2 i).continuousAt.comp
      (continuous_pi hv).continuousAt
  have he (a : V) : (h.marked a).2.val =
      ∑ i, rankOne ℝ (dualTangent (v a) i) (v a i) :=
    starProjection_eq_dualFrame (h.regular.2.2 _ a.property).2.2.2
  refine Continuous.prodMk h.2.2.2.2.continuousOn.domRestrict ?_
  apply continuous_induced_rng.mpr
  change Continuous (fun a : V ↦ (h.marked a).2.val)
  simp_rw [he]
  apply continuous_finsetSum
  intro i _
  exact ((rankOne ℝ).continuous.comp (continuous_iff_continuousAt.mpr
    (fun a ↦ hD a i))).clm_apply (hv i)

variable [MeasurableSpace E] [BorelSpace E]
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {m : ℝ}

/-- Equality of the full position–plane measure with the marked
parametric area on the whole open patch. -/
public theorem HasSurfaceTangentGraph.restrict_marked_chart
    (hg : HasSurfaceTangentGraph W A θ τ)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass W).support U p V G)
    (hm : ∀ a ∈ V, θ (G a) = m) :
    W.restrict (Prod.fst ⁻¹' U) = ENNReal.ofReal m •
      ((volume.withDensity (coareaAreaDensity G V)).comap (Subtype.val : V → Plane)).map
        h.marked := by
  let ν := volume.withDensity (coareaAreaDensity G V)
  have hi : AEMeasurable G (ν.restrict V) :=
    h.2.2.2.2.continuousOn.aemeasurable h.2.1.measurableSet
  have hj := h.continuous_marked.measurable
  have he := MeasurableEmbedding.subtype_coe h.2.1.measurableSet
  ext S hs
  let B := Subtype.val '' (h.marked ⁻¹' S)
  have hb : MeasurableSet B := he.measurableSet_image.mpr (hj hs)
  have hs' : MeasurableSet (p ⁻¹' B) := p.measurable hb
  have heq : (G ⁻¹' (p ⁻¹' B)) ∩ V = B := by
    ext z
    constructor
    · rintro ⟨hz,hv⟩
      change p (G z) ∈ B at hz
      rwa [h.2.2.2.1 z hv] at hz
    · intro hz
      have hv : z ∈ V := by obtain ⟨a,_,rfl⟩ := hz; exact a.property
      exact ⟨show p (G z) ∈ B from (h.2.2.2.1 z hv).symm ▸ hz,hv⟩
  have hh : S =ᵐ[W.restrict (Prod.fst ⁻¹' U)] Prod.fst ⁻¹' (p ⁻¹' B) := by
    filter_upwards [ae_restrict_mem (measurable_fst h.1.measurableSet),
      ae_restrict_of_ae (hg.ae_projected_chart h)] with q hq hq'
    obtain ⟨a,ha,hm'⟩ := hq' hq
    have eq : q = h.marked a := Prod.ext ha hm'
    change q ∈ S ↔ p q.1 ∈ B
    rw [ha,h.2.2.2.1 _ a.property,eq]
    refine ⟨fun h ↦ ⟨a,h,rfl⟩,?_⟩
    rintro ⟨a',ha',ha''⟩
    exact (Subtype.ext ha'' : a' = a) ▸ (show h.marked a' ∈ S from ha')
  rw [measure_congr hh,← Measure.map_apply measurable_fst hs',
    ← Measure.restrict_map measurable_fst h.1.measurableSet]
  change (surfaceVarifoldMass W).restrict U (p ⁻¹' B) = _
  rw [hg.restrict_projected_chart h hm,smul_apply,Measure.map_apply_of_aemeasurable hi hs',
    Measure.restrict_apply' h.2.1.measurableSet,heq,smul_apply,Measure.map_apply hj hs,
    Measure.comap_apply _ he.injective (fun _ h ↦ he.measurableSet_image.mpr h) _ (hj hs)]

end LeanGeometry.Ilmanen1995
