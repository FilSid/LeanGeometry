module

public import LeanGeometry.Huisken1990.NativeMonotonicity
public import LeanGeometry.Huisken1990.TranslationFirstVariation

namespace LeanGeometry.Huisken1990
open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] [Nonempty P] {U : Set ℝ}

private theorem exists_slab {S : Set ℝ} {t : ℝ} (hs : S ∈ 𝓝 t) :
    ∃ l r, l < t ∧ t < r ∧ Icc l r ⊆ S := by
  obtain ⟨l,r,⟨hlt,htr⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨a,hla,hat⟩ := exists_between hlt
  obtain ⟨b,htb,hbr⟩ := exists_between htr
  exact ⟨a,b,hat,htb,fun x hx ↦ h ⟨hla.trans_le hx.1,hx.2.trans_lt hbr⟩⟩

namespace SmoothHypersurfaceFlow

/-- Huisken's Gaussian area derivative at an arbitrary spatial pole.
The area is the induced measure of the original, unshifted immersion. -/
public theorem gaussianArea_derivative_centered (A : SmoothHypersurfaceFlow n P U 0)
    (hU : IsOpen U) (y : V(n+1)) {t₀ t : ℝ} (ht : t ∈ U) (ht₀ : t < t₀) :
    HasDerivAt (fun u ↦ ∫ p, backwardGaussian n t₀ (A.position (u,p) - y) u ∂(A.inducedArea u))
      (-(∫ p, backwardGaussian n t₀ (A.position (t,p) - y) t *
        (A.mean (t,p) - (2 * (t₀-t))⁻¹ * ⟪A.position (t,p) - y,A.normal (t,p)⟫_ℝ)^2
        ∂(A.inducedArea t))) t := by
  obtain ⟨l,r,hl,hr,hsub⟩ := exists_slab ((hU.inter isOpen_Iio).mem_nhds ⟨ht,ht₀⟩)
  let B := classicalMaterialCover n P
  have hI : Icc l r ⊆ U := fun _ hx ↦ (hsub hx).1
  let K := A.toCompactFlowAtlas B hU hI ht
  let : IsFiniteMeasure (B.coords.inducedMeasure (fun p ↦ A.position (t,p))) :=
    A.finite_inducedArea hU ht
  let S : SurfaceSlab P V(n+1) (B.coords.inducedMeasure (fun p ↦ A.position (t,p))) n l r := {
    position := fun z ↦ K.position z - y
    normal := fun z ↦ K.frame z.1 z.2 0
    meanCurvature := K.meanCurvature
    area := K.area
    position_cont := K.position_cont.sub continuousOn_const
    normal_cont := K.normal_cont
    curvature_cont := K.curvature_cont
    area_cont := K.area_cont
    area_pos := fun s hs p ↦ (K.materialLaws s hs p).1
    frame := K.frame
    frame_normal := fun _ _ _ ↦ rfl
    firstVariation := fun s hs ↦ (K.firstVariation s hs).translate y }
  have hflow : S.Evolves 0 := by
    intro s hs p
    obtain ⟨_, hv, ha⟩ := K.materialLaws s hs p
    exact ⟨by simpa only [S, zero_smul, add_zero] using hv.sub_const y, ha⟩
  have h : HasDerivAt
      (fun u ↦ ∫ p, backwardGaussian n t₀ (A.position (u,p) - y) u * K.area (u,p)
        ∂(B.coords.inducedMeasure (fun p ↦ A.position (t,p))))
      (-(∫ p, backwardGaussian n t₀ (A.position (t,p) - y) t * K.area (t,p) *
        (A.mean (t,p) - (2 * (t₀-t))⁻¹ * ⟪A.position (t,p) - y,A.normalFrame t p 0⟫_ℝ)^2
        ∂(B.coords.inducedMeasure (fun p ↦ A.position (t,p))))) t :=
    S.hasDerivAt_gaussianArea hflow hl hr (hsub (right_mem_Icc.mpr (hl.trans hr).le)).2
  apply (h.congr_of_eventuallyEq ?_).congr_deriv
  · rw [A.integral_inducedArea hU ht ht]
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    rw [A.normalFrame_zero ht]
    exact (mul_assoc ..).trans (mul_left_comm ..)
  · filter_upwards [hU.mem_nhds ht] with u hu
    rw [A.integral_inducedArea hU ht hu]
    apply integral_congr_ae
    filter_upwards with p
    exact mul_comm _ _

end SmoothHypersurfaceFlow
end
end LeanGeometry.Huisken1990
