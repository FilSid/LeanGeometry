module

public import LeanGeometry.Huisken1990.ClassicalFlow
public import LeanGeometry.Huisken1990.SliceAtlas
public import LeanGeometry.Huisken1990.MaterialDensity
public import LeanGeometry.Huisken1990.MeasureComparison
public import LeanGeometry.Huisken1990.PaperRescaling

/-! # Huisken's formulas for a smooth compact immersed hypersurface flow

All chart data and the finite reference measure are constructed from the
immersion. The public identities integrate with the moving induced measure.
-/

namespace LeanGeometry.Huisken1990.SmoothHypersurfaceFlow
open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] {U : Set ℝ} {k : ℝ}

variable (A : SmoothHypersurfaceFlow n P U k)

/-- A compact subinterval of the time domain has a material flow atlas, with
area measured relative to any reference slice in the same time domain. -/
@[expose] public def toCompactFlowAtlas (B : SmoothMaterialCover n P) (hU : IsOpen U)
    {l r a : ℝ} (hI : Icc l r ⊆ U) (ha : a ∈ U) :
    CompactFlowAtlas (Fin B.count) n P V(n+1)
      (B.coords.inducedMeasure (fun p ↦ A.position (a,p))) l r k := by
  let R := fun p ↦ A.position (a,p)
  have hR (i) : ContDiff ℝ 1 (R ∘ B.coords.chart i) :=
    (A.smooth_chart_position B hU ha i).of_le (by simp)
  have hRi i x := (A.spatial_geometry B hU ha i x).1
  have hF := fun i t (ht : t ∈ U) x ↦ A.smooth_material_position B hU ht i x
  have hsub : Icc l r ×ˢ (univ : Set P) ⊆ U ×ˢ univ := fun _ hz ↦ ⟨hI hz.1,trivial⟩
  refine {
    position := A.position
    frame := A.normalFrame
    meanCurvature := A.mean
    area := fun z ↦ B.coords.areaRatio (fun p ↦ A.position (z.1,p)) R z.2
    position_cont := A.smooth_position.continuousOn.mono hsub
    normal_cont := (A.smooth_normal.continuousOn.mono hsub).congr (fun z hz ↦ A.normalFrame_zero (hI hz.1) z.2)
    curvature_cont := A.smooth_mean.continuousOn.mono hsub
    area_cont := (B.coords.areaRatio_continuousOn hU B.open_chart A.position R hF hR hRi).mono hsub
    atlas := fun t ht ↦ B.coords.surfaceIntegrationAtlas B.open_chart B.smooth_chart
      (fun p ↦ A.position (t,p)) (fun p ↦ A.normal (t,p)) (fun p ↦ A.mean (t,p)) R (A.normalFrame t)
      (A.normalFrame_zero (hI ht)) (fun i ↦ (A.smooth_chart_position B hU (hI ht) i).of_le (by simp))
      (fun i ↦ (A.smooth_chart_normal B hU (hI ht) i).of_le (by simp))
      hR (A.density_pos B hU ha) (A.spatial_geometry B hU (hI ht))
    material := ?_ }
  intro t ht i x
  exact ⟨(hF i t (hI ht) x).of_le (by simp), A.material_normal_differentiable B hU (hI ht) i x,
    A.material_mean_differentiable B hU (hI ht) i x, A.material_velocity B hU (hI ht) i x,
    B.coords.areaRatio_material_chart hU A.position R hF hR hRi (hI ht) i x⟩

omit [T2Space P] in
/-- A current-slice integral can be evaluated with reference to any other
regular slice in the time domain. The test function is arbitrary. -/
public theorem integral_inducedArea (hU : IsOpen U) {a t : ℝ} (ha : a ∈ U) (ht : t ∈ U)
    (f : P → ℝ) : (∫ p, f p ∂(A.inducedArea t)) =
      ∫ p, (classicalMaterialCover n P).coords.areaRatio (fun q ↦ A.position (t,q))
        (fun q ↦ A.position (a,q)) p * f p ∂(A.inducedArea a) := by
  let B := classicalMaterialCover n P
  exact B.coords.integral_inducedMeasure_eq_areaRatio _ _
    (fun i ↦ (A.smooth_chart_position B hU ht i).of_le (by simp))
    (fun i ↦ (A.smooth_chart_position B hU ha i).of_le (by simp)) (A.density_pos B hU ha) f

omit [T2Space P] in
public theorem finite_inducedArea (hU : IsOpen U) {a : ℝ} (ha : a ∈ U) :
    IsFiniteMeasure (A.inducedArea a) := by
  let B := classicalMaterialCover n P
  exact B.coords.finite_inducedMeasure B.open_chart _ (fun i ↦ (A.smooth_chart_position B hU ha i).of_le (by simp))

private theorem exists_slab {S : Set ℝ} {t : ℝ} (hs : S ∈ 𝓝 t) :
    ∃ l r, l < t ∧ t < r ∧ Icc l r ⊆ S := by
  obtain ⟨l,r,⟨hlt,htr⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨a,hla,hat⟩ := exists_between hlt
  obtain ⟨b,htb,hbr⟩ := exists_between htr
  exact ⟨a,b,hat,htb,fun x hx ↦ h ⟨hla.trans_le hx.1,hx.2.trans_lt hbr⟩⟩

variable [Nonempty P]

/-- Huisken (1990), Theorem 3.1, p. 288. The pole is (0,t₀). -/
public theorem gaussianArea_derivative (A : SmoothHypersurfaceFlow n P U 0) (hU : IsOpen U)
    {t₀ t : ℝ} (ht : t ∈ U) (ht₀ : t < t₀) :
    HasDerivAt (fun u ↦ ∫ p, backwardGaussian n t₀ (A.position (u,p)) u ∂(A.inducedArea u))
      (-(∫ p, backwardGaussian n t₀ (A.position (t,p)) t *
        (A.mean (t,p) - (2 * (t₀-t))⁻¹ * ⟪A.position (t,p),A.normal (t,p)⟫_ℝ)^2
        ∂(A.inducedArea t))) t := by
  obtain ⟨l,r,hl,hr,hsub⟩ := exists_slab ((hU.inter isOpen_Iio).mem_nhds ⟨ht,ht₀⟩)
  let B := classicalMaterialCover n P
  have hI : Icc l r ⊆ U := fun _ hx ↦ (hsub hx).1
  let K := A.toCompactFlowAtlas B hU hI ht
  let : IsFiniteMeasure (B.coords.inducedMeasure (fun p ↦ A.position (t,p))) :=
    A.finite_inducedArea hU ht
  have h := K.gaussianArea_derivative hl hr (hsub (right_mem_Icc.mpr (hl.trans hr).le)).2
  apply (h.congr_of_eventuallyEq ?_).congr_deriv
  · rw [A.integral_inducedArea hU ht ht]
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    change _ * _ * (_ - _ * ⟪_, A.normalFrame t p 0⟫_ℝ)^2 = _
    rw [A.normalFrame_zero ht]
    exact (mul_assoc ..).trans (mul_left_comm ..)
  · filter_upwards [hU.mem_nhds ht] with u hu
    rw [A.integral_inducedArea hU ht hu]
    apply integral_congr_ae
    filter_upwards with p
    exact mul_comm _ _

/-- Huisken (1990), Corollary 3.2, p. 289, for a flow satisfying (4).
The Gaussian is exp(-‖F‖²/2) with no multiplicative normalization. -/
public theorem rescaledArea_derivative (A : SmoothHypersurfaceFlow n P U 1) (hU : IsOpen U)
    {s : ℝ} (hs : s ∈ U) :
    HasDerivAt (fun v ↦ ∫ p, rescaledGaussian (A.position (v,p)) ∂(A.inducedArea v))
      (-(∫ p, rescaledGaussian (A.position (s,p)) *
        (A.mean (s,p) - ⟪A.position (s,p),A.normal (s,p)⟫_ℝ)^2 ∂(A.inducedArea s))) s := by
  obtain ⟨l,r,hl,hr,hI⟩ := exists_slab (hU.mem_nhds hs)
  let B := classicalMaterialCover n P
  let K := A.toCompactFlowAtlas B hU hI hs
  let : IsFiniteMeasure (B.coords.inducedMeasure (fun p ↦ A.position (s,p))) :=
    A.finite_inducedArea hU hs
  have h := K.rescaledArea_derivative hl hr
  apply (h.congr_of_eventuallyEq ?_).congr_deriv
  · rw [A.integral_inducedArea hU hs hs]
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    change _ * _ * (_ - ⟪_, A.normalFrame s p 0⟫_ℝ)^2 = _
    rw [A.normalFrame_zero hs]
    exact (mul_assoc ..).trans (mul_left_comm ..)
  · filter_upwards [hU.mem_nhds hs] with v hv
    rw [A.integral_inducedArea hU hs hv]
    apply integral_congr_ae
    filter_upwards with p
    exact mul_comm _ _

/-- Corollary 3.2 applied directly to the immersion rescaled by §2(3)
from an ordinary mean curvature flow. T is the scale's terminal time. -/
public theorem rescaledArea_derivative_of_ordinary (A : SmoothHypersurfaceFlow n P U 0)
    (hU : IsOpen U) (T s : ℝ) (ht : PaperRescaling.materialTime T s ∈ U) :
    let F := PaperRescaling.position T (fun t p ↦ A.position (t,p))
    let H := PaperRescaling.meanCurvature T (fun t p ↦ A.mean (t,p))
    let C := (classicalMaterialCover n P).coords
    HasDerivAt (fun v ↦ ∫ p, rescaledGaussian (F v p) ∂(C.inducedMeasure (F v)))
      (-(∫ p, rescaledGaussian (F s p) *
        (H s p - ⟪F s p,A.normal (PaperRescaling.materialTime T s,p)⟫_ℝ)^2
        ∂(C.inducedMeasure (F s)))) s :=
  PaperRescaling.hasDerivAt_rescaledArea_of_original (classicalMaterialCover n P).coords T s
    (fun t p ↦ A.position (t,p)) (fun t p ↦ A.normal (t,p)) (fun t p ↦ A.mean (t,p))
    (A.gaussianArea_derivative hU ht (PaperRescaling.materialTime_lt T s))

/-- Closed first variation on the actual moving slice, for every C¹ ambient
vector field. The normal convention is the scalar trace H with vector −Hν. -/
public theorem closedFirstVariation (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (Y : V(n+1) → V(n+1)) (hY : ContDiff ℝ 1 Y) :
    ∫ p, (tangentialDivergence (A.normalFrame t p) Y (A.position (t,p)) -
      A.mean (t,p) * ⟪A.normal (t,p),Y (A.position (t,p))⟫_ℝ) ∂(A.inducedArea t) = 0 := by
  let B := classicalMaterialCover n P
  have hI : Icc t t ⊆ U := by simpa using ht
  let K := A.toCompactFlowAtlas B hU hI ht
  let : IsFiniteMeasure (B.coords.inducedMeasure (fun p ↦ A.position (t,p))) :=
    A.finite_inducedArea hU ht
  rw [A.integral_inducedArea hU ht ht]
  convert K.firstVariation t (by simp) Y hY using 1
  apply integral_congr_ae
  filter_upwards with p
  change _ = _ * (_ - _ * ⟪A.normalFrame t p 0, Y (A.position (t,p))⟫_ℝ)
  rw [A.normalFrame_zero ht]
  rfl

omit [Nonempty P] in
/-- The pointwise material area law, relative to any regular reference slice. -/
public theorem areaRatio_derivative (hU : IsOpen U) {a t : ℝ} (ha : a ∈ U) (ht : t ∈ U) (p : P) :
    let J := fun u ↦ (classicalMaterialCover n P).coords.areaRatio
      (fun q ↦ A.position (u,q)) (fun q ↦ A.position (a,q)) p
    HasDerivAt J (((n : ℝ) * k - A.mean (t,p)^2) * J t) t := by
  let B := classicalMaterialCover n P
  have hI : Icc t t ⊆ U := by simpa using ht
  let K := A.toCompactFlowAtlas B hU hI ha
  exact (K.materialLaws t (by simp) p).2.2

end
end LeanGeometry.Huisken1990.SmoothHypersurfaceFlow
