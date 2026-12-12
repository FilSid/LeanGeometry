module

public import LeanGeometry.Ilmanen1995.RegularBallAtlasGaussBonnet
public import LeanGeometry.Ilmanen1995.TriangleInteriorDirections
public import LeanGeometry.Ilmanen1995.PairedTriangleEdgeRays
import LeanGeometry.Ilmanen1995.RegularProductCharts
import all LeanGeometry.Ilmanen1995.TriangleTangentCones
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Material triangle directions in a common ball-cut chart -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set SignType Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {M E A : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

omit [T2Space M] in
private theorem materialFace_continuousAt (i : C.Triangle) {z : Plane} (hz : z ∈ Δ) :
    ContinuousAt (C.materialFace i) z := by
  let q := C.coordinates i
  let a := S.charts (C.idx i.1)
  have hq : ContinuousAt q z := ((C.pieces i.1).smooth i.2).continuous.continuousAt
  have ht : q z ∈ a.target := C.in_target i.1 i.2 hz
  exact ((a.symm.continuousOn.congr (S.inverse_eq (C.idx i.1))).continuousAt
    (a.open_target.mem_nhds ht)).comp hq

omit [T2Space M] in
private theorem strict_materialFace_in_chart (i : C.Triangle) (j : ℕ) {z : Plane}
    (hz : z ∈ Δ) (hx : C.materialFace i z ∈ (S.charts j).source) :
    ∃ L : Plane ≃L[ℝ] Plane,
      HasStrictFDerivAt ((S.charts j) ∘ C.materialFace i) (L : Plane →L[ℝ] Plane) z := by
  let q := C.coordinates i
  let n := C.idx i.1
  let a := S.charts n
  let b := S.charts j
  let τ := a.symm.trans b
  have hq : ContDiffAt ℝ 1 q z := ((C.pieces i.1).smooth i.2).contDiffAt.of_le (by decide)
  have ht : q z ∈ a.target := C.in_target i.1 i.2 hz
  have hs : q z ∈ τ.source := by
    refine ⟨ht,?_⟩
    change a.symm (q z) ∈ b.source
    rw [← S.inverse_eq n ht]
    exact hx
  have hτ : DifferentiableAt ℝ τ (q z) :=
    (((S.transitions n j).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).contDiffAt
      (τ.open_source.mem_nhds hs)).differentiableAt_one
  have hτInv : DifferentiableAt ℝ τ.symm (τ (q z)) :=
    (((S.transitions j n).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).contDiffAt
      (τ.open_target.mem_nhds (τ.map_source hs))).differentiableAt_one
  have hτI := (bijective_fderiv_symm_of_differentiableAt τ.symm hs hτInv hτ).injective
  have hJet := S.material_face_fderiv_in_chart n j hq ht hx
  let B := fderiv ℝ (b ∘ C.materialFace i) z
  have hB : Injective B := by
    change Injective (fderiv ℝ ((S.charts j) ∘ (S.inverse n ∘ q)) z)
    rw [hJet.2]
    exact hτI.comp ((C.pieces i.1).rank i.2 z hz)
  let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr hB)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hB))
  exact ⟨L,hJet.1.hasStrictFDerivAt_fderiv one_ne_zero⟩

/-- In the chosen material chart, a strict interior ray lies in the
actual open triangle at every sufficiently small positive parameter. -/
@[expose] public def IndexedRegularBallCut.IsInteriorRay
    (i : C.Triangle) (j : ℕ) (x : M) (u : Plane) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (S.charts j).symm (S.charts j x+t • u) ∈ C.materialFace i '' interior Δ

omit [T2Space M] in
private theorem materialRay_of_chartRay (i : C.Triangle) (j : ℕ) (x : M) (u : Plane)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), S.charts j x+t • u ∈
      ((S.charts j) ∘ C.materialFace i) '' (interior Δ ∩ (C.materialFace i) ⁻¹' (S.charts j).source)) :
    C.IsInteriorRay i j x u := by
  filter_upwards [h] with t ht
  obtain ⟨w,⟨hw,hwS⟩,he⟩ := ht
  exact ⟨w,hw,by rw [← he,comp_apply,(S.charts j).left_inv hwS]⟩

omit [T2Space M] in
/-- At every closed triangle parameter, a nonempty open set of common
chart directions belongs to the actual material interior. -/
public theorem IndexedRegularBallCut.exists_open_materialInteriorDirections
    (i : C.Triangle) (j : ℕ) {z : Plane} (hz : z ∈ Δ)
    (hx : C.materialFace i z ∈ (S.charts j).source) :
    ∃ V : Set Plane, IsOpen V ∧ V.Nonempty ∧
      ∀ u ∈ V, C.IsInteriorRay i j (C.materialFace i z) u := by
  obtain ⟨L,hL⟩ := strict_materialFace_in_chart C i j hz hx
  have hW : (C.materialFace i) ⁻¹' (S.charts j).source ∈ 𝓝 z :=
    (materialFace_continuousAt C i hz).eventually ((S.charts j).open_source.mem_nhds hx)
  obtain ⟨V,hV,hVne,hRay⟩ := exists_open_triangleInteriorDirections hL hz hW
  exact ⟨V,hV,hVne,fun u hu ↦ materialRay_of_chartRay C i j _ u (hRay u hu)⟩

omit [T2Space M] in
/-- Inward rays at a strictly open material side fill a linear open
halfplane in any single chart through that side point. -/
public theorem IndexedRegularBallCut.exists_open_materialSideHalfplane
    (i : C.Triangle) (l : Fin 3) (j : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hx : C.materialFace i (coordinateTriangleEdge l s) ∈ (S.charts j).source) :
    ∃ L : Plane →L[ℝ] ℝ, (∃ u, 0 < L u) ∧
      ∀ u, 0 < L u → C.IsInteriorRay i j (C.materialFace i (coordinateTriangleEdge l s)) u := by
  let z := coordinateTriangleEdge l s
  have hz : z ∈ Δ := coordinateTriangleEdge_mem l ⟨hs.1.le,hs.2.le⟩
  obtain ⟨L,hL⟩ := strict_materialFace_in_chart C i j hz hx
  have hW : (C.materialFace i) ⁻¹' (S.charts j).source ∈ 𝓝 z :=
    (materialFace_continuousAt C i hz).eventually ((S.charts j).open_source.mem_nhds hx)
  refine ⟨triangleEdgeInwardCovector l L,triangleEdgeInwardCovector_exists_positive l L s,?_⟩
  intro u hu
  exact materialRay_of_chartRay C i j _ u
    (eventually_mem_interior_image_of_openEdge_inward_ray l hs hL hW hu)

omit [T2Space M] in
/-- A sphere point has a nonzero inward score derivative. Any material
triangle interior ray from that point is nonnegative for this same
derivative because the closed triangle is inside the actual ball cut. -/
public theorem IndexedRegularBallCut.exists_sphere_inwardDirection
    (j : ℕ) {x : M} (hx : x ∈ (S.charts j).source)
    (hSphere : x ∈ S.position ⁻¹' Metric.sphere y r) :
    ∃ L : Plane →L[ℝ] ℝ, (∃ u, 0 < L u) ∧
      ∀ i u, C.IsInteriorRay i j x u → 0 ≤ L u := by
  let a := S.charts j
  let g := -(D.score none ∘ S.inverse j)
  let L := -fderiv ℝ (D.score none ∘ S.inverse j) (a x)
  have hTarget : a x ∈ a.target := a.map_source hx
  have hDzero : D.score none x = 0 := by
    rw [D.boundary_score,← dist_eq_norm]
    have he : dist (S.position x) y = r := hSphere
    rw [he,sub_self]
  have hg : HasFDerivAt g L (a x) :=
    (((D.smooth_score none j).contDiffAt (a.open_target.mem_nhds hTarget)).differentiableAt_one.hasFDerivAt).neg
  have hL : L ≠ 0 := neg_ne_zero.mpr (D.regular j x hx none hDzero)
  have hGzero : g (a x) = 0 := by
    change -D.score none (S.inverse j (a x)) = 0
    rw [S.inverse_eq j hTarget,a.left_inv hx,hDzero,neg_zero]
  have hpos : ∃ u, 0 < L u := by
    by_contra! hs
    apply hL
    apply ContinuousLinearMap.ext
    intro u
    have h := hs u
    have h' := hs (-u)
    rw [map_neg] at h'
    change L u = 0
    linarith
  refine ⟨L,hpos,fun i u hi ↦ ?_⟩
  by_contra! hneg
  have hRayDer : HasDerivAt (fun t : ℝ ↦ a x+t • u) u 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (a x)
  have hg' : HasFDerivAt g L (a x+(0 : ℝ) • u) := by simpa only [zero_smul,add_zero] using hg
  have hDer := hg'.comp_hasDerivAt 0 hRayDer
  have hd : deriv (fun t : ℝ ↦ g (a x+t • u)) 0 < 0 := hDer.deriv.symm ▸ hneg
  have hz : g (a x+(0 : ℝ) • u) = 0 := by simpa only [zero_smul,add_zero] using hGzero
  have hNear := (vertexRay_tendsto (a x) u).eventually (a.open_target.eventually_mem hTarget)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hSign := (eventually_nhdsWithin_sign_eq_of_deriv_neg hd hz).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  obtain ⟨t,ht,hs,htPos,htTarget⟩ := (hi.and (hSign.and (hPos.and hNear))).exists
  have hp : 0 < t := htPos
  have hlt : g (a x+t • u) < 0 := by
    rw [zero_sub,sign_neg (neg_neg_of_pos hp)] at hs
    exact sign_eq_neg_one_iff.mp hs
  have hClosed : a.symm (a x+t • u) ∈ S.position ⁻¹' Metric.closedBall y r := by
    rw [← C.iUnion_materialFace]
    exact mem_iUnion.mpr ⟨i,image_mono interior_subset ht⟩
  have hDist : dist (S.position (a.symm (a x+t • u))) y ≤ r := hClosed
  have hSq := pow_le_pow_left₀ dist_nonneg hDist 2
  change -D.score none (S.inverse j (a x+t • u)) < 0 at hlt
  rw [S.inverse_eq j htTarget,D.boundary_score,← dist_eq_norm] at hlt
  linarith

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
