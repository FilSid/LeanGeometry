module

public import LeanGeometry.Ilmanen1995.UnorientedSharedEdgeCancellation
public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
import Mathlib.Tactic.FinCases

/-! # Actual seam cancellation in the native charts of an immersed surface -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "J" => Icc (0 : ℝ) 1
local notation "J°" => Ioo (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : ProperImmersedSurfaceSlice M E)

private theorem native_chart_immersion (i : ℕ) {x : Plane}
    (hx : x ∈ (S.charts i).target) : Injective (fderiv ℝ (S.position ∘ S.inverse i) x) := by
  let b := Module.Basis.finTwoProd ℝ
  have hb : (b : Fin 2 → Plane) = ![(1,0),(0,1)] := by
    funext j
    fin_cases j <;> simp [b]
  apply LinearMap.injective_of_linearIndependent
    (f := (fderiv ℝ (S.position ∘ S.inverse i) x).toLinearMap) (by rw [b.span_eq])
  rw [hb]
  exact S.frameIndependent i x hx

private theorem native_face_continuousAt
    (i : ℕ) {q : Plane → Plane} {z : Plane} (hz : q z ∈ (S.charts i).target)
    (hQ : ContinuousAt q z) : ContinuousAt (S.inverse i ∘ q) z := by
  have hEq : S.inverse i ∘ q =ᶠ[𝓝 z] (S.charts i).symm ∘ q :=
    (hQ.eventually ((S.charts i).open_target.mem_nhds hz)).mono
      (fun _ hx ↦ S.inverse_eq i hx)
  exact (((S.charts i).symm.continuousAt hz).comp hQ).congr hEq.symm

private theorem native_face_coordinate_germ
    (i j : ℕ) {q : Plane → Plane} {z : Plane}
    (hz : q z ∈ (S.charts i).target)
    (hOverlap : S.inverse i (q z) ∈ (S.charts j).source)
    (hQ : ContDiffAt ℝ 2 q z) (hRank : Injective (fderiv ℝ q z)) :
    ContDiffAt ℝ 2 (S.charts j ∘ S.inverse i ∘ q) z ∧
      Injective (fderiv ℝ (S.charts j ∘ S.inverse i ∘ q) z) := by
  let τ := (S.charts i).symm.trans (S.charts j)
  have hzτ : q z ∈ τ.source := by
    refine ⟨hz,?_⟩
    change (S.charts i).symm (q z) ∈ (S.charts j).source
    rw [← S.inverse_eq i hz]
    exact hOverlap
  have hTau := (S.transitions i j).contDiffAt (τ.open_source.mem_nhds hzτ)
  have hInv' : ContDiffAt ℝ 2 τ.symm (τ (q z)) :=
    (S.transitions j i).contDiffAt (τ.open_target.mem_nhds (τ.map_source hzτ))
  have hTauR := bijective_fderiv_symm_of_differentiableAt τ.symm hzτ
    (hInv'.differentiableAt (by decide)) (hTau.differentiableAt (by decide))
  have hEq : S.charts j ∘ S.inverse i ∘ q =ᶠ[𝓝 z] τ ∘ q := by
    filter_upwards [hQ.continuousAt.eventually ((S.charts i).open_target.mem_nhds hz)] with w hw
    change S.charts j (S.inverse i (q w)) = S.charts j ((S.charts i).symm (q w))
    rw [S.inverse_eq i hw]
  refine ⟨(hTau.comp z hQ).congr_of_eventuallyEq hEq,?_⟩
  rw [hEq.fderiv_eq,fderiv_comp z (hTau.differentiableAt (by decide)) (hQ.differentiableAt (by decide))]
  exact hTauR.1.comp hRank

private theorem native_face_edge_smooth_regular
    (i : ℕ) (j : Fin 3) {q : Plane → Plane}
    (hMap : MapsTo q Δ (S.charts i).target)
    (hQ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q z)
    (hRank : ∀ z ∈ Δ, Injective (fderiv ℝ q z)) {t : ℝ} (ht : t ∈ J) :
    ContDiffAt ℝ 2 (S.position ∘ (S.inverse i ∘ q) ∘ coordinateTriangleEdge j) t ∧
      deriv (S.position ∘ (S.inverse i ∘ q) ∘ coordinateTriangleEdge j) t ≠ 0 := by
  let z := coordinateTriangleEdge j t
  have hz : z ∈ Δ := coordinateTriangleEdge_mem j ht
  have hF := (S.smooth i).contDiffAt ((S.charts i).open_target.mem_nhds (hMap hz))
  have hQz := hQ z hz
  have hEdge : ContDiff ℝ 2 (coordinateTriangleEdge j) := by
    fin_cases j
    · exact contDiff_id.prodMk contDiff_const
    · exact (contDiff_const.sub contDiff_id).prodMk contDiff_id
    · exact contDiff_const.prodMk (contDiff_const.sub contDiff_id)
  have hFQ := hF.comp z hQz
  have hFD := (hF.differentiableAt (by decide)).hasFDerivAt.comp z (hQz.differentiableAt (by decide)).hasFDerivAt
  have hD : HasDerivAt (S.position ∘ (S.inverse i ∘ q) ∘ coordinateTriangleEdge j)
      _ t := hFD.comp_hasDerivAt t (hasDerivAt_coordinateTriangleEdge j t)
  refine ⟨hFQ.comp t hEdge.contDiffAt,?_⟩
  rw [hD.deriv]
  have hv : coordinateTriangleEdgeVelocity j ≠ (0 : Plane) := by
    fin_cases j <;> norm_num [coordinateTriangleEdgeVelocity]
  have hLin : Injective ((fderiv ℝ (S.position ∘ S.inverse i) (q z)).comp (fderiv ℝ q z)) :=
    (native_chart_immersion S i (hMap hz)).comp (hRank z hz)
  exact fun h ↦ hv (hLin (h.trans (map_zero _).symm))

private theorem native_face_continuousOn_and_injOn
    (i : ℕ) {q : Plane → Plane} (hMap : MapsTo q Δ (S.charts i).target)
    (hQ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q z) (hInj : InjOn q Δ) :
    ContinuousOn (S.inverse i ∘ q) Δ ∧ InjOn (S.inverse i ∘ q) Δ := by
  refine ⟨fun z hz ↦ (native_face_continuousAt S i (hMap hz) (hQ z hz).continuousAt).continuousWithinAt,?_⟩
  intro z hz w hw he
  change S.inverse i (q z) = S.inverse i (q w) at he
  rw [S.inverse_eq i (hMap hz),S.inverse_eq i (hMap hw)] at he
  exact hInj hz hw ((S.charts i).symm.injOn (hMap hz) (hMap hw) he)

private theorem native_face_edge_injective (j : Fin 3) :
    Injective (coordinateTriangleEdge j) := by
  intro t u h
  fin_cases j
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · exact sub_right_inj.mp (congrArg Prod.snd h)

private theorem native_shared_face_germs
    (i j : ℕ) {q r : Plane → Plane} {z w : Plane}
    (hz : q z ∈ (S.charts i).target) (hw : r w ∈ (S.charts j).target)
    (hQ : ContDiffAt ℝ 2 q z) (hR : ContDiffAt ℝ 2 r w)
    (hqRank : Injective (fderiv ℝ q z)) (hrRank : Injective (fderiv ℝ r w))
    (hPoint : S.inverse i (q z) = S.inverse j (r w)) :
    let a := S.inverse i ∘ q
    let b := S.inverse j ∘ r
    ∃ e : OpenPartialHomeomorph M Plane,
      a z ∈ e.source ∧ ContDiffAt ℝ 1 (e ∘ a) z ∧ Injective (fderiv ℝ (e ∘ a) z) ∧
        ContDiffAt ℝ 1 (e ∘ b) w ∧ Injective (fderiv ℝ (e ∘ b) w) ∧
        DifferentiableAt ℝ (S.position ∘ e.symm) (e (a z)) ∧
        Injective (fderiv ℝ (S.position ∘ e.symm) (e (a z))) := by
  intro a b
  let e := S.charts i
  have hInv : S.inverse i (q z) = e.symm (q z) := S.inverse_eq i hz
  have hSource : a z ∈ e.source := by
    change S.inverse i (q z) ∈ e.source
    rw [hInv]
    exact e.map_target hz
  obtain ⟨hA,hAI⟩ := native_face_coordinate_germ S i i hz hSource hQ hqRank
  obtain ⟨hB,hBI⟩ := native_face_coordinate_germ S j i hw
    (hPoint ▸ hSource) hR hrRank
  have hRead : e (a z) = q z := by
    change e (S.inverse i (q z)) = q z
    rw [hInv,e.right_inv hz]
  have hNear : S.position ∘ e.symm =ᶠ[𝓝 (q z)] S.position ∘ S.inverse i := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact congrArg S.position (S.inverse_eq i hy).symm
  have hF := (S.smooth i).contDiffAt (e.open_target.mem_nhds hz)
  refine ⟨e,hSource,hA.of_le (by decide),hAI,hB.of_le (by decide),hBI,?_,?_⟩
  · rw [hRead]
    exact (hF.differentiableAt (by decide)).congr_of_eventuallyEq hNear
  · rw [hRead,hNear.fderiv_eq]
    exact native_chart_immersion S i hz

/-- Disjoint actual material triangle interiors force opposite inward
conormals across their common physical edge. The face normals are
computed in their own triangle parameters, with the genuine ambient
metric of the immersion. No orientation of the atlas is needed. -/
public theorem native_referenceConormal_neg_of_disjoint_faces
    [T2Space M] (i j : ℕ) (r s : Fin 3) {q₁ q₂ : Plane → Plane}
    (hMap₁ : MapsTo q₁ Δ (S.charts i).target) (hMap₂ : MapsTo q₂ Δ (S.charts j).target)
    (hQ₁ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q₁ z) (hQ₂ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q₂ z)
    (hRank₁ : ∀ z ∈ Δ, Injective (fderiv ℝ q₁ z))
    (hRank₂ : ∀ z ∈ Δ, Injective (fderiv ℝ q₂ z))
    (hInj₁ : InjOn q₁ Δ) (hInj₂ : InjOn q₂ Δ)
    (hDis : Disjoint ((S.inverse i ∘ q₁) '' interior Δ) ((S.inverse j ∘ q₂) '' interior Δ))
    (hSame : ((S.inverse i ∘ q₁) ∘ coordinateTriangleEdge r) '' J =
      ((S.inverse j ∘ q₂) ∘ coordinateTriangleEdge s) '' J)
    {u v : ℝ} (hu : u ∈ J°) (hv : v ∈ J°)
    (hPoint : S.inverse i (q₁ (coordinateTriangleEdge r u)) =
      S.inverse j (q₂ (coordinateTriangleEdge s v))) :
    planarImmersionPathConormal (S.position ∘ (S.inverse i ∘ q₁)) (coordinateTriangleEdge r) u =
      -planarImmersionPathConormal (S.position ∘ (S.inverse j ∘ q₂)) (coordinateTriangleEdge s) v := by
  let a := S.inverse i ∘ q₁
  let b := S.inverse j ∘ q₂
  let z := coordinateTriangleEdge r u
  let w := coordinateTriangleEdge s v
  have hz : z ∈ Δ := coordinateTriangleEdge_mem r (Ioo_subset_Icc_self hu)
  have hw : w ∈ Δ := coordinateTriangleEdge_mem s (Ioo_subset_Icc_self hv)
  obtain ⟨hCa,hIa⟩ := native_face_continuousOn_and_injOn S i hMap₁ hQ₁ hInj₁
  obtain ⟨hCb,hIb⟩ := native_face_continuousOn_and_injOn S j hMap₂ hQ₂ hInj₂
  let p := a ∘ coordinateTriangleEdge r
  let q := b ∘ coordinateTriangleEdge s
  have hMaps (k : Fin 3) : MapsTo (coordinateTriangleEdge k) J Δ := fun _ ht ↦ coordinateTriangleEdge_mem k ht
  have hp : ContinuousOn p J := hCa.comp (contDiff_coordinateTriangleEdge r).continuous.continuousOn (hMaps r)
  have hq : ContinuousOn q J := hCb.comp (contDiff_coordinateTriangleEdge s).continuous.continuousOn (hMaps s)
  have hpI : InjOn p J := hIa.comp (native_face_edge_injective r).injOn (hMaps r)
  have hqI : InjOn q J := hIb.comp (native_face_edge_injective s).injOn (hMaps s)
  have hVel₁ (t : ℝ) (ht : t ∈ J°) := native_face_edge_smooth_regular S i r hMap₁ hQ₁ hRank₁
    (Ioo_subset_Icc_self ht)
  have hVel₂ (t : ℝ) (ht : t ∈ J°) := native_face_edge_smooth_regular S j s hMap₂ hQ₂ hRank₂
    (Ioo_subset_Icc_self ht)
  obtain ⟨ρ,hρ,hSpeed⟩ := exists_deriv_smul_of_same_sharedEdge hp hq hpI hqI hSame S.position
    (fun t ht ↦ ((hVel₁ t ht).1.of_le (by decide)).contDiffWithinAt)
    (fun t ht ↦ ((hVel₂ t ht).1.of_le (by decide)).contDiffWithinAt)
    (fun t ht ↦ (hVel₁ t ht).2) (fun t ht ↦ (hVel₂ t ht).2) hu hv hPoint
  obtain ⟨e,hSrc,hA,hAI,hB,hBI,hF,hFI⟩ := native_shared_face_germs S i j
    (hMap₁ hz) (hMap₂ hw) (hQ₁ z hz) (hQ₂ w hw) (hRank₁ z hz) (hRank₂ w hw) hPoint
  let D₁ := fderiv ℝ (e ∘ a) z
  let D₂ := fderiv ℝ (e ∘ b) w
  let A := ContinuousLinearEquiv.ofBijective D₁ (LinearMap.ker_eq_bot.mpr hAI)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hAI))
  let B := ContinuousLinearEquiv.ofBijective D₂ (LinearMap.ker_eq_bot.mpr hBI)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hBI))
  exact planarImmersionPathConormal_neg_of_disjoint_material_faces e S.position r s hu hv hPoint hSrc
    (native_face_continuousAt S i (hMap₁ hz) (hQ₁ z hz).continuousAt)
    (native_face_continuousAt S j (hMap₂ hw) (hQ₂ w hw).continuousAt)
    A B hA.differentiableAt_one.hasFDerivAt (hB.hasStrictFDerivAt_fderiv one_ne_zero) hDis hF hFI hρ hSpeed

/-- The physical geodesic-curvature integrals of two genuine regular
material faces cancel along the same closed edge. The statement allows
different native charts and either order of the shared edge endpoints. -/
public theorem native_signedGeodesicEdgeDensity_cancel_of_disjoint_faces
    [T2Space M] (i j : ℕ) (r s : Fin 3) {q₁ q₂ : Plane → Plane}
    (hMap₁ : MapsTo q₁ Δ (S.charts i).target) (hMap₂ : MapsTo q₂ Δ (S.charts j).target)
    (hQ₁ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q₁ z) (hQ₂ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q₂ z)
    (hRank₁ : ∀ z ∈ Δ, Injective (fderiv ℝ q₁ z))
    (hRank₂ : ∀ z ∈ Δ, Injective (fderiv ℝ q₂ z))
    (hInj₁ : InjOn q₁ Δ) (hInj₂ : InjOn q₂ Δ)
    (hDis : Disjoint ((S.inverse i ∘ q₁) '' interior Δ) ((S.inverse j ∘ q₂) '' interior Δ))
    (hSame : ((S.inverse i ∘ q₁) ∘ coordinateTriangleEdge r) '' J =
      ((S.inverse j ∘ q₂) ∘ coordinateTriangleEdge s) '' J) :
    let F := S.position ∘ (S.inverse i ∘ q₁)
    let G := S.position ∘ (S.inverse j ∘ q₂)
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (F ∘ coordinateTriangleEdge r)
        (planarImmersionPathConormal F (coordinateTriangleEdge r)) t) =
      -(∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (G ∘ coordinateTriangleEdge s)
        (planarImmersionPathConormal G (coordinateTriangleEdge s)) t) := by
  intro F G
  obtain ⟨hCa,hIa⟩ := native_face_continuousOn_and_injOn S i hMap₁ hQ₁ hInj₁
  obtain ⟨hCb,hIb⟩ := native_face_continuousOn_and_injOn S j hMap₂ hQ₂ hInj₂
  have hVel₁ (t : ℝ) (ht : t ∈ J°) := native_face_edge_smooth_regular S i r hMap₁ hQ₁ hRank₁
    (Ioo_subset_Icc_self ht)
  have hVel₂ (t : ℝ) (ht : t ∈ J°) := native_face_edge_smooth_regular S j s hMap₂ hQ₂ hRank₂
    (Ioo_subset_Icc_self ht)
  refine integral_signedGeodesicEdgeDensity_cancel_of_disjoint_material_faces S.position r s
    hCa hCb hIa hIb hDis hSame
    (fun t ht ↦ (hVel₁ t ht).1.contDiffWithinAt) (fun t ht ↦ (hVel₂ t ht).1.contDiffWithinAt)
    (fun t ht ↦ (hVel₁ t ht).2) (fun t ht ↦ (hVel₂ t ht).2) ?_ ?_ ?_
  · intro t ht
    have hz := coordinateTriangleEdge_mem r (Ioo_subset_Icc_self ht)
    exact native_face_continuousAt S i (hMap₁ hz) (hQ₁ _ hz).continuousAt
  · intro t ht
    have hz := coordinateTriangleEdge_mem s (Ioo_subset_Icc_self ht)
    exact native_face_continuousAt S j (hMap₂ hz) (hQ₂ _ hz).continuousAt
  · intro u hu v hv hPoint
    have hz := coordinateTriangleEdge_mem r (Ioo_subset_Icc_self hu)
    have hw := coordinateTriangleEdge_mem s (Ioo_subset_Icc_self hv)
    exact native_shared_face_germs S i j (hMap₁ hz) (hMap₂ hw)
      (hQ₁ _ hz) (hQ₂ _ hw) (hRank₁ _ hz) (hRank₂ _ hw) hPoint

private theorem positive_face_rank {q : Plane → Plane} {z : Plane}
    (hPos : 0 < (fderiv ℝ q z).toLinearMap.det) : Injective (fderiv ℝ q z) := by
  let L := fderiv ℝ q z
  let D := L.toContinuousLinearEquivOfDetNeZero hPos.ne'
  have hD : (D : Plane →L[ℝ] Plane) = L := ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  change Injective L
  rw [← hD]
  exact D.injective

private theorem native_referenceConormal_eq_chart_of_positive_face
    (i : ℕ) (j : Fin 3) {q : Plane → Plane}
    (hMap : MapsTo q Δ (S.charts i).target)
    (hQ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q z)
    (hPos : ∀ z ∈ Δ, 0 < (fderiv ℝ q z).toLinearMap.det)
    {t : ℝ} (ht : t ∈ J) :
    planarImmersionPathConormal (S.position ∘ (S.inverse i ∘ q)) (coordinateTriangleEdge j) t =
      planarImmersionPathConormal (S.position ∘ S.inverse i) (q ∘ coordinateTriangleEdge j) t := by
  let z := coordinateTriangleEdge j t
  have hz : z ∈ Δ := coordinateTriangleEdge_mem j ht
  have hF := (S.smooth i).contDiffAt ((S.charts i).open_target.mem_nhds (hMap hz))
  exact planarImmersionPathConormal_comp_positive_face ((hQ z hz).differentiableAt (by decide))
    (hF.differentiableAt (by decide)) (native_chart_immersion S i (hMap hz))
    ((hasDerivAt_coordinateTriangleEdge j t).differentiableAt) (hPos z hz)

/-- Use the canonical frames in each face's native chart. Positively
parametrizing that face means its canonical edge conormal is the actual
inward conormal, and opposite sides of the common physical edge cancel.
The orientation of the chart transition is derived from the actual
disjoint face interiors as needed, with no imposed overlap sign. -/
public theorem native_chartConormal_neg_of_disjoint_faces
    [T2Space M] (i j : ℕ) (r s : Fin 3) {q₁ q₂ : Plane → Plane}
    (hMap₁ : MapsTo q₁ Δ (S.charts i).target) (hMap₂ : MapsTo q₂ Δ (S.charts j).target)
    (hQ₁ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q₁ z) (hQ₂ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q₂ z)
    (hPos₁ : ∀ z ∈ Δ, 0 < (fderiv ℝ q₁ z).toLinearMap.det)
    (hPos₂ : ∀ z ∈ Δ, 0 < (fderiv ℝ q₂ z).toLinearMap.det)
    (hInj₁ : InjOn q₁ Δ) (hInj₂ : InjOn q₂ Δ)
    (hDis : Disjoint ((S.inverse i ∘ q₁) '' interior Δ) ((S.inverse j ∘ q₂) '' interior Δ))
    (hSame : ((S.inverse i ∘ q₁) ∘ coordinateTriangleEdge r) '' J =
      ((S.inverse j ∘ q₂) ∘ coordinateTriangleEdge s) '' J)
    {u v : ℝ} (hu : u ∈ J°) (hv : v ∈ J°)
    (hPoint : S.inverse i (q₁ (coordinateTriangleEdge r u)) =
      S.inverse j (q₂ (coordinateTriangleEdge s v))) :
    planarImmersionPathConormal (S.position ∘ S.inverse i) (q₁ ∘ coordinateTriangleEdge r) u =
      -planarImmersionPathConormal (S.position ∘ S.inverse j) (q₂ ∘ coordinateTriangleEdge s) v := by
  rw [← native_referenceConormal_eq_chart_of_positive_face S i r hMap₁ hQ₁ hPos₁ (Ioo_subset_Icc_self hu),
    ← native_referenceConormal_eq_chart_of_positive_face S j s hMap₂ hQ₂ hPos₂ (Ioo_subset_Icc_self hv)]
  exact S.native_referenceConormal_neg_of_disjoint_faces i j r s hMap₁ hMap₂ hQ₁ hQ₂
    (fun z hz ↦ positive_face_rank (hPos₁ z hz)) (fun z hz ↦ positive_face_rank (hPos₂ z hz))
    hInj₁ hInj₂ hDis hSame hu hv hPoint

/-- The same intrinsic cancellation expressed directly in the canonical
native chart frames of the two positively parametrized faces. -/
public theorem native_chartSignedGeodesicEdgeDensity_cancel_of_disjoint_faces
    [T2Space M] (i j : ℕ) (r s : Fin 3) {q₁ q₂ : Plane → Plane}
    (hMap₁ : MapsTo q₁ Δ (S.charts i).target) (hMap₂ : MapsTo q₂ Δ (S.charts j).target)
    (hQ₁ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q₁ z) (hQ₂ : ∀ z ∈ Δ, ContDiffAt ℝ 2 q₂ z)
    (hPos₁ : ∀ z ∈ Δ, 0 < (fderiv ℝ q₁ z).toLinearMap.det)
    (hPos₂ : ∀ z ∈ Δ, 0 < (fderiv ℝ q₂ z).toLinearMap.det)
    (hInj₁ : InjOn q₁ Δ) (hInj₂ : InjOn q₂ Δ)
    (hDis : Disjoint ((S.inverse i ∘ q₁) '' interior Δ) ((S.inverse j ∘ q₂) '' interior Δ))
    (hSame : ((S.inverse i ∘ q₁) ∘ coordinateTriangleEdge r) '' J =
      ((S.inverse j ∘ q₂) ∘ coordinateTriangleEdge s) '' J) :
    let F := S.position ∘ S.inverse i
    let G := S.position ∘ S.inverse j
    let u := q₁ ∘ coordinateTriangleEdge r
    let v := q₂ ∘ coordinateTriangleEdge s
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (F ∘ u) (planarImmersionPathConormal F u) t) =
      -(∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (G ∘ v) (planarImmersionPathConormal G v) t) := by
  intro F G u v
  have hN₁ := integral_signedGeodesicEdgeDensity_congr (γ₁ := F ∘ u) (γ₂ := F ∘ u) (fun _ _ ↦ rfl)
    (fun t ht ↦ native_referenceConormal_eq_chart_of_positive_face S i r hMap₁ hQ₁ hPos₁ ht)
  have hN₂ := integral_signedGeodesicEdgeDensity_congr (γ₁ := G ∘ v) (γ₂ := G ∘ v) (fun _ _ ↦ rfl)
    (fun t ht ↦ native_referenceConormal_eq_chart_of_positive_face S j s hMap₂ hQ₂ hPos₂ ht)
  have h := S.native_signedGeodesicEdgeDensity_cancel_of_disjoint_faces i j r s hMap₁ hMap₂ hQ₁ hQ₂
    (fun z hz ↦ positive_face_rank (hPos₁ z hz)) (fun z hz ↦ positive_face_rank (hPos₂ z hz))
    hInj₁ hInj₂ hDis hSame
  exact hN₁.symm.trans (h.trans (congrArg Neg.neg hN₂))

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
