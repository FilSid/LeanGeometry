module

public import LeanGeometry.Ilmanen1995.MaterialSlitVertexLiftLimits
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels

/-! # Radial shore limits in the actual normalized refined edge parameter -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Filter Function Metric Set Topology

local notation "S¹" => AddCircle (1 : ℝ)
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U) (d : F.RefinedSlitIndex (n := n) f)

local notation "Γ" => Sum.elim α F.path
local notation "edge" => (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d))
local notation "path" => slitDirectedEdgePath (materialSlitEdgePath Γ p)

/-- The normalized outgoing parameter on a real refined slit read from
the chosen endpoint. Interior parameters retain the actual open edge. -/
public noncomputable def refinedSlitDirectedOpenPoint (s : Bool) (t : I°) :
    ↥(F.refinedSlitOpenEdge α p f d) := by
  let r : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩
  refine ⟨path (edge,s) r,?_⟩
  change path (edge,s) r ∈ periodicGraphOpenEdge Γ p edge
  rw [← data.interior]
  cases s
  · exact mem_image_of_mem _ t.property
  · exact mem_image_of_mem _ ⟨sub_pos.mpr t.property.2,sub_lt_self _ t.property.1⟩

section Radial

variable [T2Space M] {x : M} {m : ℕ}
  (B : MaterialSlitRadialBankBasis (F.finalFace f) x m) (i : Fin m)

local notation "dir" => ((slitRayDirection B.base (B.nodes i.castSucc : S¹) : Circle) : ℂ)
local notation "ray" => fun (t : ℝ) ↦ B.chart (t • dir)

omit [T2Space M] in
/-- The actual radial trace contains all sufficiently small positive
parameters of the outgoing normalized refined edge. It is the same
physical material path, proved by the embedded-edge IVT. -/
public theorem exists_refinedSlitDirectedOpenPoint_tail_in_radial_ray (s : Bool)
    (hStart : periodicEdgeEndpoint Γ p (edge,s) = x)
    (hRay : ∀ t ∈ Ioo 0 B.radius, ray t ∈ F.refinedSlitOpenEdge α p f d) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ t : I°, t.val < η →
        (F.refinedSlitDirectedOpenPoint α data f d s t).val ∈ ray '' Ioo 0 B.radius := by
  have hC : ContinuousOn ray (Icc (0 : ℝ) B.radius) :=
    B.chart.continuousOn.comp (continuous_id.smul continuous_const).continuousOn (by
      intro t ht
      apply B.source
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,Circle.norm_coe,mul_one]
      exact ht.2)
  have hAt : ray 0 = periodicEdgeEndpoint Γ p (edge,s) := by
    change B.chart ((0 : ℝ) • dir) = _
    rw [zero_smul,B.center,hStart]
  obtain ⟨η,hη,hη1,hT⟩ := data.exists_directedTail_subset_materialRay (edge,s)
    B.radius_pos hC hAt hRay
  exact ⟨η,hη,hη1,fun t ht ↦ hT ⟨t.val,Ioo_subset_Icc_self t.property⟩ ⟨t.property.1,ht⟩⟩

variable [Finite ι] [Finite (ConnectedComponents ↥U)]
  (hU : IsOpen U) (hOutside : ∀ a, Disjoint (α a '' Icc (0 : ℝ) 1) U)

/-- A fixed observed radial shore has exactly the same center limit in
the normalized outgoing refined-edge parameter. The projection equality
is equality of the actual material points and their signed lift. -/
public theorem tendsto_refinedSlitOpenEdgeLift_of_radial_bank (s b : Bool) (j : Fin m)
    (hStart : periodicEdgeEndpoint Γ p (edge,s) = x)
    (hRay : ∀ t ∈ Ioo 0 B.radius, ray t ∈ F.refinedSlitOpenEdge α p f d)
    (hOn : ∀ t (ht : t ∈ Ioo 0 B.radius),
      (F.refinedSlitOpenEdgeLift α data hU hOutside f d b ⟨ray t,hRay t ht⟩).side.IsOn
        (B.bank B.radius j)) :
    let g := MaterialBankGerm.ofBank B.centeredFamily j
    let x' : ↥(closure (F.finalFace f)) := ⟨x,g.mem_closure_of_isOn g.isOn_face⟩
    Tendsto (fun t : I° ↦ F.refinedSlitOpenEdgeLift α data hU hOutside f d b
        (F.refinedSlitDirectedOpenPoint α data f d s t))
      (comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ)))
      (𝓝 (⟨x',MaterialBankGerm.ofBank B.centeredFamily j⟩ : MaterialCutOpen (F.finalFace f))) := by
  intro g x'
  let L := comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))
  let P (t : I°) : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩
  let u (t : I°) := F.refinedSlitOpenEdgeLift α data hU hOutside f d b
    (F.refinedSlitDirectedOpenPoint α data f d s t)
  obtain ⟨η,hη,_,hTail⟩ := F.exists_refinedSlitDirectedOpenPoint_tail_in_radial_ray
    α data f d B i s hStart hRay
  have hNear : ∀ᶠ t in L, t.val < η :=
    tendsto_comap.eventually (isOpen_Iio.mem_nhds hη)
  have hShore : ∀ᶠ t in L, (u t).side.IsOn (B.bank B.radius j) := by
    filter_upwards [hNear] with t ht
    obtain ⟨a,ha,he⟩ := hTail t ht
    have hEq : (⟨ray a,hRay a ha⟩ : ↥(F.refinedSlitOpenEdge α p f d)) =
      F.refinedSlitDirectedOpenPoint α data f d s t := Subtype.ext he
    change (F.refinedSlitOpenEdgeLift α data hU hOutside f d b
      (F.refinedSlitDirectedOpenPoint α data f d s t)).side.IsOn _
    rw [← hEq]
    exact hOn a ha
  have hP : Tendsto P L (𝓝 (0 : I)) := by
    rw [nhds_induced,tendsto_comap_iff]
    exact tendsto_comap
  have hDir : Tendsto (path (edge,s) ∘ P) L (𝓝 x) := by
    have he : path (edge,s) 0 = x := (data.directedPath_start _).trans hStart
    have hCont : Continuous (path (edge,s)) := (data.directedPath_embedding _).continuous
    simpa only [he] using (hCont.tendsto (0 : I)).comp hP
  apply MaterialCutOpen.tendsto_of_eventually_on_centered_bank x' B.centeredFamily j _ hShore
  rw [nhds_induced,tendsto_comap_iff]
  exact hDir

end Radial

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
