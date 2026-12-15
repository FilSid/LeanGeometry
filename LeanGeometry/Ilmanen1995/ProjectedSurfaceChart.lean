module

public import LeanGeometry.Ilmanen1995.OrthogonalSurfaceGraph
import all LeanGeometry.Ilmanen1995.MaterialNormalField
import LeanGeometry.Ilmanen1995.ImmersedImageTangentCone

/-! # Projected regular charts and the actual strong tangent plane -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-- A marked patch in the same product coordinates as the material
area and divergence formulas. The linear projection is a genuine
inverse on this patch, including points outside any chosen carrier. -/
@[expose] public def IsProjectedSurfaceChart (A U : Set E) (p : E →L[ℝ] Plane)
    (V : Set Plane) (G : Plane → E) : Prop :=
  IsOpen U ∧ IsOpen V ∧ G '' V = A ∩ U ∧ (∀ a ∈ V, p (G a) = a) ∧ ContDiffOn ℝ 1 G V

variable {A U : Set E} {V : Set Plane} {p : E →L[ℝ] Plane} {G : Plane → E}

omit [FiniteDimensional ℝ E] in
/-- The inverse projection recovers the complete local image, and
the two actual chart derivatives are linearly independent everywhere. -/
public theorem IsProjectedSurfaceChart.regular (h : IsProjectedSurfaceChart A U p V G) :
    (∀ x ∈ A ∩ U, p x ∈ V ∧ G (p x) = x) ∧ InjOn G V ∧
    ∀ a ∈ V, G a ∈ A ∩ U ∧
      p.comp (fderiv ℝ G a) = ContinuousLinearMap.id ℝ Plane ∧
      Injective (fderiv ℝ G a) ∧ LinearIndependent ℝ (fun i ↦ fderiv ℝ G a (frame i)) := by
  obtain ⟨_,ho,he,hp,hf⟩ := h
  refine ⟨?_,(show LeftInvOn p G V from fun a ha ↦ hp a ha).injOn,?_⟩
  · rw [← he]
    rintro _ ⟨a,ha,rfl⟩
    rw [hp a ha]
    exact ⟨ha,rfl⟩
  intro a ha
  have hd := (hf.contDiffAt (ho.mem_nhds ha)).differentiableAt_one.hasFDerivAt
  have hde : HasFDerivAt (p ∘ G) (ContinuousLinearMap.id ℝ Plane) a := by
    apply (hasFDerivAt_id a).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ha] with b hb
    exact hp b hb
  have hc := (p.hasFDerivAt.comp a hd).unique hde
  have hi := (show LeftInverse p (fderiv ℝ G a) from fun b ↦ DFunLike.congr_fun hc b).injective
  refine ⟨he ▸ mem_image_of_mem G ha,hc,hi,?_⟩
  rw [frame_eq_basis]
  exact (Module.Basis.finTwoProd ℝ).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hi)

/-- Every point of the graph, even one omitted by a Borel carrier,
has the strong tangent of the projected chart. -/
public theorem IsProjectedSurfaceChart.strong_tangent (h : IsProjectedSurfaceChart A U p V G)
    {a : Plane} (ha : a ∈ V) :
    HasStrongSurfaceTangent A (G a) (chartSurfacePlane G a (h.regular.2.2 a ha).2.2.2) := by
  intro ε hε
  have ⟨hu,ho,_,hp,hf⟩ := h
  obtain ⟨W,hw,ha',_,hw'⟩ := exists_c1_range_projection_cone_near
    (hf.contDiffAt (ho.mem_nhds ha)) (h.regular.2.2 a ha).2.2.1 (ho.mem_nhds ha) hε
  have hpa : p (G a) ∈ W := by rwa [hp a ha]
  filter_upwards [hu.mem_nhds (h.regular.2.2 a ha).1.2,
    p.continuous.continuousAt.eventually (hw.mem_nhds hpa)] with z hz hz'
  intro hs
  have hh := hw' (p z) hz'
  rw [(h.regular.1 z ⟨hs,hz⟩).2] at hh
  change ‖z-G a-(Submodule.span ℝ (range (fun i ↦ fderiv ℝ G a (frame i)))).starProjection
    (z-G a)‖ ≤ _
  have ht : (Submodule.span ℝ (range (fun i ↦ fderiv ℝ G a (frame i)))).starProjection =
      (LinearMap.range (fderiv ℝ G a).toLinearMap).starProjection :=
    congrArg (fun T : Submodule ℝ E ↦ T.starProjection) (tangentSpan_eq_range G a)
  rw [ht]
  exact hh

/-- Pass from the orthogonal base to the fixed real product coordinates
used in the area formula, with explicit dependence on the chosen frame. -/
public theorem IsOrthogonalSurfaceGraph.projected_chart
    {L : Submodule ℝ E} {Ω : Set L} {F : L → E}
    (h : IsOrthogonalSurfaceGraph A U L Ω F)
    (hf : ContDiffOn ℝ 1 F Ω) (e : Plane ≃L[ℝ] L)
    {K : ℝ} (hk : 0 ≤ K)
    (hK : ∀ a ∈ Ω, ∀ b ∈ Ω, ‖fderiv ℝ F b - fderiv ℝ F a‖ ≤ K * Real.sqrt ‖b-a‖) :
    IsProjectedSurfaceChart A U (e.symm.toContinuousLinearMap.comp L.orthogonalProjectionOnto)
      (e ⁻¹' Ω) (F ∘ e) ∧
    ∀ a ∈ e ⁻¹' Ω, ∀ b ∈ e ⁻¹' Ω, ‖fderiv ℝ (F ∘ e) b - fderiv ℝ (F ∘ e) a‖ ≤
      K * Real.sqrt ‖e.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ * Real.sqrt ‖b-a‖ := by
  obtain ⟨_,hu,ho,he,hp⟩ := h
  refine ⟨⟨hu,ho.preimage e.continuous,?_,?_,hf.comp e.contDiff.contDiffOn
    (mapsTo_preimage e Ω)⟩,?_⟩
  · rw [image_comp,image_preimage_eq _ e.surjective,he]
  · intro a ha
    change e.symm (L.orthogonalProjectionOnto (F (e a))) = a
    rw [hp _ ha,e.symm_apply_apply]
  have hd (a : Plane) (ha : a ∈ e ⁻¹' Ω) :
      fderiv ℝ (F ∘ e) a = (fderiv ℝ F (e a)).comp e.toContinuousLinearMap :=
    ((hf.contDiffAt (ho.mem_nhds ha)).differentiableAt_one.hasFDerivAt.comp a
      e.toContinuousLinearMap.hasFDerivAt).fderiv
  intro a ha b hb
  have hle : ‖e b - e a‖ ≤ ‖e.toContinuousLinearMap‖ * ‖b-a‖ := by
    rw [← map_sub]
    exact e.toContinuousLinearMap.le_opNorm _
  rw [hd a ha,hd b hb,← ContinuousLinearMap.sub_comp]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have hh := hK _ ha _ hb
  calc
    _ ≤ K * Real.sqrt (‖e.toContinuousLinearMap‖ * ‖b-a‖) * ‖e.toContinuousLinearMap‖ :=
      mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hle) hk)) (norm_nonneg e.toContinuousLinearMap)
    _ = _ := by
      rw [Real.sqrt_mul (norm_nonneg e.toContinuousLinearMap)]
      ring

end LeanGeometry.Ilmanen1995
