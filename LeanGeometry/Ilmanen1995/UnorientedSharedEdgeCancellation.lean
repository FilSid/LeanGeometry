module

public import LeanGeometry.Ilmanen1995.UnorientedChartConormal
public import LeanGeometry.Ilmanen1995.RadialWedgeOrientation
public import LeanGeometry.Ilmanen1995.SharedEdgePhysicalCancellation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Opposite physical sides of an unoriented material seam -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

private theorem mem_interior_triangle_of_strict {z : Plane}
    (hx : 0 < z.1) (hy : 0 < z.2) (hs : z.1 + z.2 < 1) : z ∈ interior Δ := by
  let W : Set Plane := {w | 0 < w.1 ∧ 0 < w.2 ∧ w.1 + w.2 < 1}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hWD : W ⊆ Δ := by
    intro w hw
    change 0 < w.1 ∧ 0 < w.2 ∧ w.1 + w.2 < 1 at hw
    exact ⟨⟨hw.1.le, by linarith [hw.2.1,hw.2.2]⟩, hw.2.1.le, by linarith [hw.2.2]⟩
  exact interior_maximal hWD hW (show z ∈ W from ⟨hx,hy,hs⟩)

private theorem eventually_pos_right_of_hasDerivAt_zero {f : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt f d 0) (hf : f 0 = 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
  have ht' : 0 < t := ht0
  have hp : 0 < t⁻¹ * f t := by simpa only [mem_Ioi, hf, zero_add, sub_zero, smul_eq_mul] using ht
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht')).mp hp

/-- A differentiable path through an open side of the reference triangle
enters the actual interior for every small positive parameter when its
velocity has strictly positive inward component. -/
public theorem eventually_mem_triangle_interior_of_inward_edge_derivative
    (i : Fin 3) {s : ℝ} (hs : s ∈ I°) {γ : ℝ → Plane} {v : Plane}
    (hγ : HasDerivAt γ v 0) (hZero : γ 0 = coordinateTriangleEdge i s)
    (hIn : 0 < planarEdgeCross (coordinateTriangleEdgeVelocity i) v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ interior Δ := by
  have hDx : HasDerivAt (fun t ↦ (γ t).1) v.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hDy : HasDerivAt (fun t ↦ (γ t).2) v.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hX (hp : 0 < (γ 0).1) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (γ t).1 :=
    (hDx.continuousAt.eventually (Ioi_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  have hY (hp : 0 < (γ 0).2) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (γ t).2 :=
    (hDy.continuousAt.eventually (Ioi_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  have hS (hp : (γ 0).1 + (γ 0).2 < 1) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (γ t).1 + (γ t).2 < 1 :=
    ((hDx.add hDy).continuousAt.eventually (Iio_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  fin_cases i
  · have hActive := eventually_pos_right_of_hasDerivAt_zero hDy
      (by rw [hZero]; rfl) (by simpa [coordinateTriangleEdgeVelocity, planarEdgeCross] using hIn)
    filter_upwards [hX (by rw [hZero]; exact hs.1), hActive,
      hS (by rw [hZero]; simpa [coordinateTriangleEdge] using hs.2)] with t ht₁ ht₂ ht₃
    exact mem_interior_triangle_of_strict ht₁ ht₂ ht₃
  · have hActive := eventually_pos_right_of_hasDerivAt_zero ((hDx.add hDy).const_sub 1)
      (by change 1 - ((γ 0).1 + (γ 0).2) = 0; rw [hZero]; simp [coordinateTriangleEdge])
      (by simpa [coordinateTriangleEdgeVelocity,planarEdgeCross,neg_add_rev,sub_eq_add_neg,add_comm]
        using hIn)
    filter_upwards [hX (by rw [hZero]; exact sub_pos.mpr hs.2), hY (by rw [hZero]; exact hs.1),
      hActive] with t ht₁ ht₂ ht₃
    exact mem_interior_triangle_of_strict ht₁ ht₂ (sub_pos.mp ht₃)
  · have hActive := eventually_pos_right_of_hasDerivAt_zero hDx
      (by rw [hZero]; rfl) (by simpa [coordinateTriangleEdgeVelocity,planarEdgeCross] using hIn)
    filter_upwards [hActive, hY (by rw [hZero]; exact sub_pos.mpr hs.2),
      hS (by rw [hZero]; simp [coordinateTriangleEdge,hs.1])] with t ht₁ ht₂ ht₃
    exact mem_interior_triangle_of_strict ht₁ ht₂ ht₃

private theorem planarCross_map (D : Plane ≃L[ℝ] Plane) (u v : Plane) :
    planarEdgeCross (D u) (D v) = D.toLinearEquiv.toLinearMap.det * planarEdgeCross u v := by
  rw [← basis_det_finTwoProd_eq_planarEdgeCross, ← basis_det_finTwoProd_eq_planarEdgeCross]
  have h : (![D u,D v] : Fin 2 → Plane) = D.toLinearEquiv.toLinearMap ∘ ![u,v] := by
    funext j
    fin_cases j <;> rfl
  rw [h,Module.Basis.det_comp]

private theorem planarCross_smul_first (r : ℝ) (u v : Plane) :
    planarEdgeCross (r • u) v = r * planarEdgeCross u v := by
  simp [planarEdgeCross]
  ring

private theorem inward_center_cross (i : Fin 3) (s : ℝ) :
    planarEdgeCross (coordinateTriangleEdgeVelocity i)
      (((1/3,1/3) : Plane) - coordinateTriangleEdge i s) = 1/3 := by
  fin_cases i <;> simp [coordinateTriangleEdgeVelocity,coordinateTriangleEdge,planarEdgeCross]
  ring

/-- Disjoint physical face interiors force the transition determinant and
the common-edge velocity ratio to have opposite signs. The hypotheses
are local at a matched pair of open-edge points. The contradiction uses
an actual first-face interior segment and its true inverse in the second
face, rather than only comparing tangent half-planes. -/
public theorem edge_ratio_mul_transition_det_neg_of_disjoint_face_interiors
    {F G : Plane → Plane} (i j : Fin 3) {s t : ℝ} (hs : s ∈ I°) (ht : t ∈ I°)
    {A B : Plane ≃L[ℝ] Plane}
    (hF : HasFDerivAt F (A : Plane →L[ℝ] Plane) (coordinateTriangleEdge i s))
    (hG : HasStrictFDerivAt G (B : Plane →L[ℝ] Plane) (coordinateTriangleEdge j t))
    (hPoint : F (coordinateTriangleEdge i s) = G (coordinateTriangleEdge j t))
    {r : ℝ} (hr : r ≠ 0)
    (hVel : A (coordinateTriangleEdgeVelocity i) = r • B (coordinateTriangleEdgeVelocity j))
    {U V : Set Plane} (hU : U ∈ 𝓝 (coordinateTriangleEdge i s))
    (hV : V ∈ 𝓝 (coordinateTriangleEdge j t))
    (hDis : Disjoint (F '' (interior Δ ∩ U)) (G '' (interior Δ ∩ V))) :
    (A.trans B.symm).toLinearEquiv.toLinearMap.det * r < 0 := by
  let z := coordinateTriangleEdge i s
  let w := coordinateTriangleEdge j t
  let v := ((1/3,1/3) : Plane) - z
  let D := A.trans B.symm
  let d := D.toLinearEquiv.toLinearMap.det
  change d * r < 0
  have hD : d ≠ 0 := IsUnit.ne_zero D.toLinearEquiv.isUnit_det'
  by_contra! hBad
  have hProd : 0 < d*r := lt_of_le_of_ne hBad (mul_ne_zero hD hr).symm
  have hDiv : 0 < d/r := div_pos_iff.mpr (mul_pos_iff.mp hProd)
  have hVel' : D (coordinateTriangleEdgeVelocity i) = r • coordinateTriangleEdgeVelocity j := by
    change B.symm (A (coordinateTriangleEdgeVelocity i)) = _
    rw [hVel,map_smul,B.symm_apply_apply]
  have hCross : 0 < planarEdgeCross (coordinateTriangleEdgeVelocity j) (D v) := by
    have h := planarCross_map D (coordinateTriangleEdgeVelocity i) v
    rw [hVel',planarCross_smul_first] at h
    have he : planarEdgeCross (coordinateTriangleEdgeVelocity j) (D v) =
        d/r * planarEdgeCross (coordinateTriangleEdgeVelocity i) v := by
      rw [← mul_div_right_comm, eq_div_iff hr, mul_comm]
      exact h
    rw [he]
    exact mul_pos hDiv (by simpa only [v,z,inward_center_cross] using (by norm_num : (0 : ℝ) < 1/3))
  let ray (ε : ℝ) := z + ε • v
  let g := hG.localInverse G B w
  let γ := g ∘ F ∘ ray
  have hRayD : HasDerivAt ray v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)
  have hRay0 : ray 0 = z := by simp [ray]
  have hF' : HasFDerivAt F (A : Plane →L[ℝ] Plane) (ray 0) := by rw [hRay0]; exact hF
  have hFD : HasDerivAt (F ∘ ray) (A v) 0 := hF'.comp_hasDerivAt 0 hRayD
  have hF0 : (F ∘ ray) 0 = G w := by rw [comp_apply,hRay0]; exact hPoint
  have hGD : HasFDerivAt g (B.symm : Plane →L[ℝ] Plane) (G w) := hG.to_localInverse.hasFDerivAt
  have hγ : HasDerivAt γ (D v) 0 := hGD.comp_hasDerivAt_of_eq 0 hFD hF0.symm
  have hγ0 : γ 0 = w := by
    change g ((F ∘ ray) 0) = w
    rw [hF0]
    exact hG.localInverse_apply_image
  have hA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ray ε ∈ interior Δ := by
    have hSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
      (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),hSmall] with ε hε hε'
    have h := coordinateTriangleEdge_toward_center i (Ioo_subset_Icc_self hs) ⟨hε,hε'⟩
    exact mem_interior_triangle_of_strict h.1 h.2.1 h.2.2
  have hB := eventually_mem_triangle_interior_of_inward_edge_derivative j ht hγ hγ0 hCross
  have hAU : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ray ε ∈ U :=
    (hRayD.continuousAt.eventually (hRay0.symm ▸ hU)).filter_mono nhdsWithin_le_nhds
  have hBV : ∀ᶠ ε in 𝓝[>] (0 : ℝ), γ ε ∈ V :=
    (hγ.continuousAt.eventually (hγ0.symm ▸ hV)).filter_mono nhdsWithin_le_nhds
  have hRight : ∀ᶠ ε in 𝓝[>] (0 : ℝ), G (γ ε) = F (ray ε) := by
    have hNear := hFD.continuousAt.eventually (hF0.symm ▸ hG.eventually_right_inverse)
    exact hNear.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,ha,hb,hu,hv,he⟩ := (hA.and (hB.and (hAU.and (hBV.and hRight)))).exists
  exact Set.disjoint_left.mp hDis (show F (ray ε) ∈ F '' (interior Δ ∩ U) from ⟨ray ε,⟨ha,hu⟩,rfl⟩)
    ⟨γ ε,⟨hb,hv⟩,he⟩

/-- Disjoint material triangle interiors force the actual canonical
inward conormals to be opposite at a matched interior point of their
shared side. The only orientation input is the signed ratio of their
actual ambient velocities, which may have either sign. The common
material chart is needed only near that point. -/
public theorem planarImmersionPathConormal_neg_of_disjoint_material_faces
    {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OpenPartialHomeomorph M Plane) (X : M → E) {a b : Plane → M}
    (i j : Fin 3) {s t : ℝ} (hs : s ∈ I°) (ht : t ∈ I°) :
    let z := coordinateTriangleEdge i s
    let w := coordinateTriangleEdge j t
    a z = b w → a z ∈ e.source → ContinuousAt a z → ContinuousAt b w →
    ∀ (A B : Plane ≃L[ℝ] Plane),
      HasFDerivAt (e ∘ a) (A : Plane →L[ℝ] Plane) z →
      HasStrictFDerivAt (e ∘ b) (B : Plane →L[ℝ] Plane) w →
      Disjoint (a '' interior Δ) (b '' interior Δ) →
      DifferentiableAt ℝ (X ∘ e.symm) (e (a z)) →
      Injective (fderiv ℝ (X ∘ e.symm) (e (a z))) →
      ∀ {r : ℝ}, r ≠ 0 →
        deriv (X ∘ a ∘ coordinateTriangleEdge i) s = r • deriv (X ∘ b ∘ coordinateTriangleEdge j) t →
        planarImmersionPathConormal (X ∘ a) (coordinateTriangleEdge i) s =
          -planarImmersionPathConormal (X ∘ b) (coordinateTriangleEdge j) t := by
  intro z w hPoint hSrc hCa hCb A B hA hB hDis hX hImm r hr hVel
  let Y := X ∘ e.symm
  let L := fderiv ℝ Y (e (a z))
  let D := A.trans B.symm
  have hNearA : X ∘ a =ᶠ[𝓝 z] Y ∘ (e ∘ a) := by
    filter_upwards [hCa.eventually (e.open_source.mem_nhds hSrc)] with u hu
    exact congrArg X (e.left_inv hu).symm
  have hNearB : X ∘ b =ᶠ[𝓝 w] Y ∘ (e ∘ b) := by
    filter_upwards [hCb.eventually (e.open_source.mem_nhds (hPoint ▸ hSrc))] with u hu
    exact congrArg X (e.left_inv hu).symm
  have hXa : HasFDerivAt (X ∘ a) (L.comp (A : Plane →L[ℝ] Plane)) z :=
    (hX.hasFDerivAt.comp z hA).congr_of_eventuallyEq hNearA
  have hXB : HasFDerivAt Y L ((e ∘ b) w) := by
    change HasFDerivAt Y L (e (b w))
    rw [← hPoint]
    exact hX.hasFDerivAt
  have hXb : HasFDerivAt (X ∘ b) (L.comp (B : Plane →L[ℝ] Plane)) w :=
    (hXB.comp w hB.hasFDerivAt).congr_of_eventuallyEq hNearB
  have hFactor : fderiv ℝ (X ∘ a) z =
      (fderiv ℝ (X ∘ b) w).comp (D : Plane →L[ℝ] Plane) := by
    rw [hXa.fderiv,hXb.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    change L (A u) = L (B (B.symm (A u)))
    rw [B.apply_symm_apply]
  have hImmB : Injective (fderiv ℝ (X ∘ b) w) := by
    rw [hXb.fderiv]
    exact hImm.comp B.injective
  have hDa := (hXa.comp_hasDerivAt s (hasDerivAt_coordinateTriangleEdge i s)).deriv
  have hDb := (hXb.comp_hasDerivAt t (hasDerivAt_coordinateTriangleEdge j t)).deriv
  have hVel' : A (coordinateTriangleEdgeVelocity i) = r • B (coordinateTriangleEdgeVelocity j) := by
    apply hImm
    rw [map_smul]
    exact hDa.symm.trans (hVel.trans (congrArg (r • ·) hDb))
  have hU : a ⁻¹' e.source ∈ 𝓝 z := hCa.eventually (e.open_source.mem_nhds hSrc)
  have hV : b ⁻¹' e.source ∈ 𝓝 w := hCb.eventually (e.open_source.mem_nhds (hPoint ▸ hSrc))
  have hLocal : Disjoint ((e ∘ a) '' (interior Δ ∩ a ⁻¹' e.source))
      ((e ∘ b) '' (interior Δ ∩ b ⁻¹' e.source)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,⟨hu,huSrc⟩,rfl⟩ ⟨v,⟨hv,hvSrc⟩,he⟩
    have heq : b v = a u := e.injOn hvSrc huSrc he
    exact Set.disjoint_left.mp hDis ⟨u,hu,rfl⟩ ⟨v,hv,heq⟩
  have hSign := edge_ratio_mul_transition_det_neg_of_disjoint_face_interiors i j hs ht hA hB
    (congrArg e hPoint) hr hVel' hU hV hLocal
  have hDb' := (contDiff_coordinateTriangleEdge j).differentiable (by norm_num) t
  rcases mul_neg_iff.mp hSign with ⟨hDPos,hrNeg⟩ | ⟨hDNeg,hrPos⟩
  · simpa only [ite_eq_right hrNeg.not_gt,neg_one_smul] using
      planarImmersionPathConormal_eq_smul_of_positive_chart_change
        (p := coordinateTriangleEdge i) (q := coordinateTriangleEdge j) D hFactor hDPos
        hXb.differentiableAt hImmB hDb' hr hVel
  · exact planarImmersionPathConormal_neg_of_negative_chart_change
      (p := coordinateTriangleEdge i) (q := coordinateTriangleEdge j) D hFactor hDNeg
      hXb.differentiableAt hImmB hDb' hrPos hVel

/-- A positive face-coordinate map identifies its reference-face conormal
with the canonical conormal computed in the original immersion chart. -/
public theorem planarImmersionPathConormal_comp_positive_face
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Plane → E} {Q : Plane → Plane} {η : ℝ → Plane} {s : ℝ}
    (hQ : DifferentiableAt ℝ Q (η s)) (hX : DifferentiableAt ℝ X (Q (η s)))
    (hImm : Injective (fderiv ℝ X (Q (η s)))) (hη : DifferentiableAt ℝ η s)
    (hPos : 0 < (fderiv ℝ Q (η s)).toLinearMap.det) :
    planarImmersionPathConormal (X ∘ Q) η s = planarImmersionPathConormal X (Q ∘ η) s := by
  let L := fderiv ℝ Q (η s)
  let D := L.toContinuousLinearEquivOfDetNeZero hPos.ne'
  have hD : (D : Plane →L[ℝ] Plane) = L := ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have hFac : fderiv ℝ (X ∘ Q) (η s) = (fderiv ℝ X ((Q ∘ η) s)).comp (D : Plane →L[ℝ] Plane) := by
    rw [hD]
    exact (hX.hasFDerivAt.comp (η s) hQ.hasFDerivAt).fderiv
  have hDPos : 0 < D.toLinearEquiv.toLinearMap.det := by
    change 0 < (D : Plane →L[ℝ] Plane).toLinearMap.det
    rw [hD]
    exact hPos
  have hVel : deriv ((X ∘ Q) ∘ η) s = (1 : ℝ) • deriv (X ∘ (Q ∘ η)) s := (one_smul _ _).symm
  simpa only [ite_eq_left (show (0 : ℝ) < 1 from zero_lt_one), one_smul] using
    planarImmersionPathConormal_eq_smul_of_positive_chart_change
      (p := η) (q := Q ∘ η) D hFac hDPos hX hImm (hQ.comp s hη) one_ne_zero hVel

private theorem injective_coordinateTriangleEdge (i : Fin 3) :
    Injective (coordinateTriangleEdge i) := by
  intro s t h
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · exact sub_right_inj.mp (congrArg Prod.snd h)

/-- The actual curvature integrals of two disjoint regular material faces
cancel along their common closed edge, in either endpoint order. At each
matched interior point a single material chart gives two regular face
germs. Neither an orientation of that chart nor a compatibility sign
between face charts is supplied. -/
public theorem integral_signedGeodesicEdgeDensity_cancel_of_disjoint_material_faces
    {M E : Type*} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : M → E) {a b : Plane → M} (i j : Fin 3)
    (hCa : ContinuousOn a Δ) (hCb : ContinuousOn b Δ) (hIa : InjOn a Δ) (hIb : InjOn b Δ)
    (hDis : Disjoint (a '' interior Δ) (b '' interior Δ))
    (hSame : (a ∘ coordinateTriangleEdge i) '' I = (b ∘ coordinateTriangleEdge j) '' I)
    (hSmootha : ContDiffOn ℝ 2 (X ∘ a ∘ coordinateTriangleEdge i) I°)
    (hSmoothb : ContDiffOn ℝ 2 (X ∘ b ∘ coordinateTriangleEdge j) I°)
    (hVela : ∀ t ∈ I°, deriv (X ∘ a ∘ coordinateTriangleEdge i) t ≠ 0)
    (hVelb : ∀ t ∈ I°, deriv (X ∘ b ∘ coordinateTriangleEdge j) t ≠ 0)
    (hCaAt : ∀ s ∈ I°, ContinuousAt a (coordinateTriangleEdge i s))
    (hCbAt : ∀ t ∈ I°, ContinuousAt b (coordinateTriangleEdge j t))
    (hLocal : ∀ s ∈ I°, ∀ t ∈ I°, a (coordinateTriangleEdge i s) = b (coordinateTriangleEdge j t) →
      ∃ e : OpenPartialHomeomorph M Plane,
        let z := coordinateTriangleEdge i s
        let w := coordinateTriangleEdge j t
        a z ∈ e.source ∧ ContDiffAt ℝ 1 (e ∘ a) z ∧ Injective (fderiv ℝ (e ∘ a) z) ∧
          ContDiffAt ℝ 1 (e ∘ b) w ∧ Injective (fderiv ℝ (e ∘ b) w) ∧
          DifferentiableAt ℝ (X ∘ e.symm) (e (a z)) ∧
          Injective (fderiv ℝ (X ∘ e.symm) (e (a z)))) :
    let n₁ := planarImmersionPathConormal (X ∘ a) (coordinateTriangleEdge i)
    let n₂ := planarImmersionPathConormal (X ∘ b) (coordinateTriangleEdge j)
    (∫ s in (0 : ℝ)..1, signedGeodesicEdgeDensity (X ∘ a ∘ coordinateTriangleEdge i) n₁ s) =
      -(∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (X ∘ b ∘ coordinateTriangleEdge j) n₂ t) := by
  intro n₁ n₂
  let p := a ∘ coordinateTriangleEdge i
  let q := b ∘ coordinateTriangleEdge j
  have hp : ContinuousOn p I := hCa.comp (contDiff_coordinateTriangleEdge i).continuous.continuousOn
    (fun _ ht ↦ coordinateTriangleEdge_mem i ht)
  have hq : ContinuousOn q I := hCb.comp (contDiff_coordinateTriangleEdge j).continuous.continuousOn
    (fun _ ht ↦ coordinateTriangleEdge_mem j ht)
  have hpI : InjOn p I := hIa.comp (injective_coordinateTriangleEdge i).injOn
    (fun _ ht ↦ coordinateTriangleEdge_mem i ht)
  have hqI : InjOn q I := hIb.comp (injective_coordinateTriangleEdge j).injOn
    (fun _ ht ↦ coordinateTriangleEdge_mem j ht)
  change (∫ s in (0 : ℝ)..1, signedGeodesicEdgeDensity (X ∘ p) n₁ s) =
    -(∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (X ∘ q) n₂ t)
  refine integral_signedGeodesicEdgeDensity_cancel_of_same_sharedEdge hp hq hpI hqI hSame X
    hSmootha hSmoothb hVela hVelb n₁ n₂ ?_
  intro s hs t ht hPoint
  obtain ⟨e,hSrc,ha,haI,hb,hbI,hX,hImm⟩ := hLocal s hs t ht hPoint
  obtain ⟨r,hr,hVel⟩ := exists_deriv_smul_of_same_sharedEdge hp hq hpI hqI hSame X
    (hSmootha.of_le (by norm_num)) (hSmoothb.of_le (by norm_num)) hVela hVelb hs ht hPoint
  let D₁ := fderiv ℝ (e ∘ a) (coordinateTriangleEdge i s)
  let D₂ := fderiv ℝ (e ∘ b) (coordinateTriangleEdge j t)
  let A := ContinuousLinearEquiv.ofBijective D₁ (LinearMap.ker_eq_bot.mpr haI)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp haI))
  let B := ContinuousLinearEquiv.ofBijective D₂ (LinearMap.ker_eq_bot.mpr hbI)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hbI))
  exact planarImmersionPathConormal_neg_of_disjoint_material_faces e X i j hs ht
    hPoint hSrc (hCaAt s hs) (hCbAt t ht) A B ha.differentiableAt_one.hasFDerivAt
    (hb.hasStrictFDerivAt_fderiv one_ne_zero) hDis hX hImm hr hVel

end LeanGeometry.Ilmanen1995
