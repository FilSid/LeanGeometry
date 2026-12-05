module

public import LeanGeometry.Ilmanen1995.CurvedTriangleCurvature
public import LeanGeometry.Ilmanen1995.FaceGeodesicCurvature
public import LeanGeometry.Ilmanen1995.TriangleTurning
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Gauss–Bonnet for one smoothly parametrized curved triangle -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology
open LeanGeometry.Huisken1990 (surfaceDensity)

local notation "Plane" => ℝ × ℝ
local notation "coords" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local Gauss–Bonnet for a positively oriented, injectively parametrized
curved triangle. Real lifts of its three tangent phases enter only through
their turning index. The geodesic curvature terms use the actual inward
conormals and arclengths, and the corners use the induced metric. -/
public theorem integral_gaussBonnet_curvedTriangle_of_turning
    {F : Plane → E} (hF : ContDiff ℝ 3 F)
    (b : Plane → Module.Basis (Fin 2) ℝ Plane) (P : Fin 2 → Plane → Plane)
    (hP : ∀ i, ContDiff ℝ 2 (P i))
    (p : Plane → Plane) (hp : ContDiff ℝ 2 p) (hpInj : InjOn p standardCoordinateTriangle)
    (hPx : ∀ x ∈ p '' standardCoordinateTriangle, ∀ i, P i x = b x i)
    (hFrame : ∀ x ∈ p '' standardCoordinateTriangle,
      ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ fderiv ℝ F y (P i y)))
    (hOrient : ∀ z ∈ standardCoordinateTriangle,
      0 < (b (p z)).det (fun i ↦ fderiv ℝ p z (coords i)))
    (θ : Fin 3 → ℝ → ℝ) (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (Icc 0 1)) :
    let U (z : Plane) := fderiv ℝ F z (P 0 z)
    let V (z : Plane) := fderiv ℝ F z (P 1 z)
    let σ (i : Fin 3) := p ∘ coordinateTriangleEdge i
    let γ (i : Fin 3) := F ∘ σ i
    (∀ i t, t ∈ Icc 0 1 → NormedSpace.normalize (deriv (γ i) t) =
      frameTangent (U (σ i t)) (V (σ i t)) (θ i t)) →
    (∑ i, (θ i 1 - θ i 0) + ∑ i : Fin 3, (((θ (i+1) 0 - θ i 1 : ℝ) : Real.Angle)).toReal)
      = 2 * Real.pi →
    (∫ z in p '' standardCoordinateTriangle,
      chartCurvatureNumerator (inducedChartMetric F) z (b z) * surfaceDensity F coords z) +
      (∑ i, ∫ t in (0 : ℝ)..1, geodesicCurvature (γ i)
        (orientedEdgeConormal (γ i) (U ∘ σ i) (V ∘ σ i)) t * ‖deriv (γ i) t‖) +
      (∑ i : Fin 3, (Real.pi - InnerProductGeometry.angle (-(deriv (γ i) 1))
        (deriv (γ (i+1)) 0))) = 2 * Real.pi := by
  intro U V σ γ hT hTurn
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by decide)
  have hp₁ : ContDiff ℝ 1 p := hp.of_le (by decide)
  have hFder : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have hU : ContDiff ℝ 1 U := hFder.clm_apply ((hP 0).of_le (by decide))
  have hV : ContDiff ℝ 1 V := hFder.clm_apply ((hP 1).of_le (by decide))
  have hX (z : Plane) (hz : z ∈ standardCoordinateTriangle) : p z ∈ p '' standardCoordinateTriangle :=
    ⟨z,hz,rfl⟩
  have hOrtho (z : Plane) (hz : z ∈ standardCoordinateTriangle) :
      Orthonormal ℝ (fun i ↦ fderiv ℝ F (p z) (b (p z) i)) := by
    simpa only [hPx (p z) (hX z hz)] using (hFrame (p z) (hX z hz)).self_of_nhds
  have hArc (i : Fin 3) :
      (∫ t in (0 : ℝ)..1, geodesicCurvature (γ i)
        (orientedEdgeConormal (γ i) (U ∘ σ i) (V ∘ σ i)) t * ‖deriv (γ i) t‖) =
      θ i 1 - θ i 0 + ∫ t in (0 : ℝ)..1, chartConnectionForm U V (σ i t) ![deriv (σ i) t] := by
    have h := integral_geodesicCurvature_orientedEdgeConormal_eq
      zero_lt_one hU hV (hp₁.comp (contDiff_coordinateTriangleEdge i)) (hθ i)
      (F := F) (σ := σ i)
      (fun t ht ↦ (orientedEdgeConormal_curvedTriangle_inward b i
        (hp₁.differentiable one_ne_zero _) (hF₁.differentiable one_ne_zero _)
        (hOrtho _ (coordinateTriangleEdge_mem i ht)) (hOrient _ (coordinateTriangleEdge_mem i ht))).1)
      (fun t ht ↦ by
        have hO := (hFrame (σ i t) (hX _ (coordinateTriangleEdge_mem i ht))).self_of_nhds
        exact ⟨hO.norm_eq_one 0,hO.norm_eq_one 1,hO.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)⟩)
      (hT i)
    have hOne (t : ℝ) : (fun _ : Fin 1 ↦ deriv (σ i) t) = ![deriv (σ i) t] := by
      funext j
      fin_cases j
      rfl
    simpa only [hOne] using h
  have hSumArc :
      (∑ i, ∫ t in (0 : ℝ)..1, geodesicCurvature (γ i)
        (orientedEdgeConormal (γ i) (U ∘ σ i) (V ∘ σ i)) t * ‖deriv (γ i) t‖) =
      (∑ i, (θ i 1 - θ i 0)) +
        ∑ i, ∫ t in (0 : ℝ)..1, chartConnectionForm U V (σ i t) ![deriv (σ i) t] := by
    simp only [hArc, Finset.sum_add_distrib]
  have hCorner (i : Fin 3) : (((θ (i+1) 0 - θ i 1 : ℝ) : Real.Angle)).toReal =
      Real.pi - InnerProductGeometry.angle (-(deriv (γ i) 1)) (deriv (γ (i+1)) 0) := by
    have hZ := coordinateTriangleEdge_mem i (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    have hIn := hT i 1 (right_mem_Icc.mpr zero_le_one)
    have hOut := hT (i+1) 0 (left_mem_Icc.mpr zero_le_one)
    have hCoord : σ (i+1) 0 = σ i 1 := congrArg p (coordinateTriangleEdge_next_start i)
    rw [hCoord] at hOut
    have hUeq : U (σ i 1) = fderiv ℝ F (σ i 1) (b (σ i 1) 0) := by
      exact congrArg (fderiv ℝ F (σ i 1)) (hPx _ (hX _ hZ) 0)
    have hVeq : V (σ i 1) = fderiv ℝ F (σ i 1) (b (σ i 1) 1) := by
      exact congrArg (fderiv ℝ F (σ i 1)) (hPx _ (hX _ hZ) 1)
    rw [hUeq,hVeq] at hIn hOut
    exact curvedTriangle_principal_phase_eq_exterior_angle p b i _ _
      (hp₁.differentiable one_ne_zero _) (hF₁.differentiable one_ne_zero _)
      (hOrtho _ hZ) (hOrient _ hZ) hIn hOut
  have hStokes' := integral_curvature_mul_surfaceDensity_eq_curvedTriangle_image_connection
    hF b P hP p hp hpInj hPx hFrame (fun z hz ↦ (hOrient z hz).le)
  have hStokes :
      (∫ z in p '' standardCoordinateTriangle,
        chartCurvatureNumerator (inducedChartMetric F) z (b z) * surfaceDensity F coords z) =
      -(∑ i, ∫ t in (0 : ℝ)..1, chartConnectionForm U V (σ i t) ![deriv (σ i) t]) := by
    rw [Fin.sum_univ_three]
    exact hStokes'
  rw [hStokes,hSumArc]
  simp_rw [← hCorner]
  linarith only [hTurn]

private theorem convex_standardCoordinateTriangle : Convex ℝ standardCoordinateTriangle := by
  intro x hx y hy a c ha hc hs
  rcases hx with ⟨⟨hx₀,hx₁⟩,⟨hx₂,hx₃⟩⟩
  rcases hy with ⟨⟨hy₀,hy₁⟩,⟨hy₂,hy₃⟩⟩
  change (a*x.1 + c*y.1) ∈ Icc 0 1 ∧ (a*x.2+c*y.2) ∈ Icc 0 (1-(a*x.1+c*y.1))
  refine ⟨⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hc hy₀),?_⟩,
    ⟨add_nonneg (mul_nonneg ha hx₂) (mul_nonneg hc hy₂),?_⟩⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hy₁ hc, hs]
  · nlinarith only [mul_le_mul_of_nonneg_left hx₃ ha, mul_le_mul_of_nonneg_left hy₃ hc, hs]

set_option maxHeartbeats 700000 in
omit [FiniteDimensional ℝ E] in
private theorem exists_curvedTriangle_tangent_lifts
    {F : Plane → E} (hF : ContDiff ℝ 3 F)
    (b : Plane → Module.Basis (Fin 2) ℝ Plane) (P : Fin 2 → Plane → Plane)
    (hP : ∀ i, ContDiff ℝ 2 (P i))
    (p : Plane → Plane) (hp : ContDiff ℝ 2 p)
    (hPx : ∀ x ∈ standardCoordinateTriangle, ∀ i, P i (p x) = b (p x) i)
    (hFrame : ∀ x ∈ standardCoordinateTriangle, Orthonormal ℝ
      (fun i ↦ fderiv ℝ F (p x) (P i (p x))))
    (hOrient : ∀ x ∈ standardCoordinateTriangle,
      0 < (b (p x)).det (fun i ↦ fderiv ℝ p x (coords i))) :
    let U (z : Plane) := fderiv ℝ F z (P 0 z)
    let V (z : Plane) := fderiv ℝ F z (P 1 z)
    let σ (i : Fin 3) := p ∘ coordinateTriangleEdge i
    let γ (i : Fin 3) := F ∘ σ i
    ∃ θ : Fin 3 → ℝ → ℝ,
      (∀ i, ContDiffOn ℝ 1 (θ i) (Icc 0 1)) ∧
      (∀ i t, t ∈ Icc 0 1 → NormedSpace.normalize (deriv (γ i) t) =
        frameTangent (U (σ i t)) (V (σ i t)) (θ i t)) ∧
      (∑ i, (θ i 1 - θ i 0) + ∑ i : Fin 3, (((θ (i+1) 0 - θ i 1 : ℝ) : Real.Angle)).toReal)
        = 2 * Real.pi := by
  classical
  intro U V σ γ
  let H := EuclideanSpace ℝ (Fin 2)
  let B : OrthonormalBasis (Fin 2) ℝ H := EuclideanSpace.basisFun _ _
  let o : Orientation ℝ H (Fin 2) := B.toBasis.orientation
  let : Fact (Module.finrank ℝ H = 2) := ⟨by simp [H]⟩
  let B₀ := Module.Basis.finTwoProd ℝ
  let R : Plane ≃L[ℝ] H := (B₀.equiv B.toBasis (Equiv.refl _)).toContinuousLinearEquiv
  have hb₀ : ⇑B₀ = coords := by funext i; fin_cases i <;> simp [B₀]
  have hRB (i : Fin 2) : R (coords i) = B i := by
    rw [← hb₀]
    exact B₀.equiv_apply i _ _
  let K : Set H := R.symm ⁻¹' standardCoordinateTriangle
  have hK : Convex ℝ K := convex_standardCoordinateTriangle.linear_preimage R.symm.toLinearEquiv.toLinearMap
  let vert : Fin 3 → K := fun i ↦ ⟨R (coordinateTriangleEdge i 0), by
    change R.symm (R (coordinateTriangleEdge i 0)) ∈ standardCoordinateTriangle
    rw [R.symm_apply_apply]
    exact coordinateTriangleEdge_mem i (left_mem_Icc.mpr zero_le_one)⟩
  have hEdge (i : Fin 3) (t : ℝ) : triangleEdgePoint vert i t = R (coordinateTriangleEdge i t) := by
    fin_cases i <;> simp [triangleEdgePoint, vert, coordinateTriangleEdge, finRotate_apply, ← map_smul,
      ← map_add]
  have hVel (i : Fin 3) : triangleEdgeDirection vert i = R (coordinateTriangleEdgeVelocity i) := by
    fin_cases i <;> simp [triangleEdgeDirection, vert, coordinateTriangleEdgeVelocity,
      coordinateTriangleEdge, finRotate_apply, ← map_sub]
  let Vframe (x : Plane) (i : Fin 2) := fderiv ℝ F (p x) (P i (p x))
  let gather (x : Plane) : E →ₗ[ℝ] H := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv.toLinearMap
    ∘ₗ LinearMap.pi (fun i ↦ (innerSL ℝ (Vframe x i)).toLinearMap)
  let dF (x : Plane) := (fderiv ℝ F (p x)).toLinearMap
  let dp (x : Plane) := (fderiv ℝ p x).toLinearMap
  let A (z : H) : H →ₗ[ℝ] H := (gather (R.symm z)) ∘ₗ dF (R.symm z) ∘ₗ
    dp (R.symm z) ∘ₗ R.symm.toLinearEquiv.toLinearMap
  have hA (v : H) : ContDiffOn ℝ 1 (fun z ↦ A z v) K := by
    apply ContDiff.contDiffOn
    apply contDiff_euclidean.mpr
    intro j
    have hpd : ContDiff ℝ 1 (fun z : H ↦ p (R.symm z)) :=
      (hp.of_le (by decide)).comp R.symm.contDiff
    have hA₁ : ContDiff ℝ 1 (fun z : H ↦ fderiv ℝ p (R.symm z) (R.symm v)) :=
      ((hp.fderiv_right (by decide)).comp R.symm.contDiff).clm_apply contDiff_const
    have hFD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by decide)
    have hA₂ : ContDiff ℝ 1 (fun z : H ↦
        fderiv ℝ F (p (R.symm z)) (fderiv ℝ p (R.symm z) (R.symm v))) :=
      (hFD.comp hpd).clm_apply hA₁
    have hVf : ContDiff ℝ 1 (fun z : H ↦ Vframe (R.symm z) j) :=
      (hFD.comp hpd).clm_apply (((hP j).of_le (by decide)).comp hpd)
    exact hVf.inner ℝ hA₂
  let Q (x : Plane) : Plane ≃ₗ[ℝ] H := (b (p x)).equiv B.toBasis (Equiv.refl _)
  have hQ (x : Plane) (hx : x ∈ standardCoordinateTriangle) :
      (gather x) ∘ₗ dF x = (Q x).toLinearMap := by
    apply (b (p x)).ext
    intro j
    ext i
    have hBij : Q x (b (p x) j) = B j := (b (p x)).equiv_apply j _ _
    change ⟪Vframe x i, dF x (b (p x) j)⟫_ℝ = (Q x (b (p x) j)) i
    rw [hBij, ← hPx x hx j]
    have hBi : (B j) i = ⟪B i, B j⟫_ℝ := (EuclideanSpace.basisFun_inner (Fin 2) ℝ (B j) i).symm
    rw [hBi, orthonormal_iff_ite.mp B.orthonormal i j]
    exact orthonormal_iff_ite.mp (hFrame x hx) i j
  have hAeq (x : Plane) (hx : x ∈ standardCoordinateTriangle) (v : Plane) :
      A (R x) (R v) = Q x (dp x v) := by
    change gather (R.symm (R x)) (dF (R.symm (R x)) (dp (R.symm (R x)) (R.symm (R v)))) = _
    rw [R.symm_apply_apply, R.symm_apply_apply]
    exact DFunLike.congr_fun (hQ x hx) _
  have hdet (z : H) (hz : z ∈ K) : 0 < LinearMap.det (A z) := by
    let x := R.symm z
    have hx : x ∈ standardCoordinateTriangle := hz
    have heq : A z ∘ B.toBasis = (Q x) ∘ (dp x ∘ coords) := by
      funext j
      change A z (B j) = Q x (dp x (coords j))
      rw [← hRB]
      have hr : R x = z := R.apply_symm_apply z
      rw [← hr]
      exact hAeq x hx _
    have hm : (b (p x)).map (Q x) = B.toBasis := by
      simp [Q]
    have h : LinearMap.det (A z) = (b (p x)).det (dp x ∘ coords) := by
      calc
        _ = B.toBasis.det (A z ∘ B.toBasis) := by
          rw [B.toBasis.det_comp, Module.Basis.det_self, mul_one]
        _ = _ := by
          rw [heq, ← hm, Module.Basis.det_map]
          apply congrArg (b (p x)).det
          funext j
          exact (Q x).symm_apply_apply _
    rw [h]
    exact hOrient x hx
  have harea : o.areaForm (B 0) (B 1) = 1 := by
    rw [o.areaForm_to_volumeForm, o.volumeForm_robust B rfl]
    have heq : (![(B 0), (B 1)] : Fin 2 → H) = B.toBasis := by funext i; fin_cases i <;> rfl
    rw [heq, Module.Basis.det_self]
  have hJ : o.rightAngleRotation (B 0) = B 1 := by
    have hinner := o.inner_rightAngleRotation_left (B 0) (B 1)
    rw [harea] at hinner
    have hzero : ‖o.rightAngleRotation (B 0) - B 1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hinner, LinearIsometryEquiv.norm_map, B.orthonormal.norm_eq_one,
        B.orthonormal.norm_eq_one]
      norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  have hOri : 0 < o.areaForm (triangleEdgeDirection vert 0) (triangleEdgeDirection vert 1) := by
    rw [hVel, hVel]
    change 0 < o.areaForm (R (1,0)) (R (-1,1))
    have hVec : ((-1,1) : Plane) = (0,1) - (1,0) := by norm_num [Prod.ext_iff]
    rw [hVec, map_sub, show R (1,0) = B 0 from hRB 0, show R (0,1) = B 1 from hRB 1,
      map_sub, harea, o.areaForm_apply_self, sub_zero]
    exact zero_lt_one
  obtain ⟨θ,hSmooth,hTang,_,hSum⟩ := exists_triangle_frameTangent_lifts o hK vert (B 0)
    (B.orthonormal.norm_eq_one 0) A hA hdet hOri
  refine ⟨θ,hSmooth,?_,?_⟩
  · intro i t ht
    let x := coordinateTriangleEdge i t
    have hx : x ∈ standardCoordinateTriangle := coordinateTriangleEdge_mem i ht
    have h := hTang i t ht
    rw [hEdge, hVel, hAeq x hx, hJ] at h
    let L₀ := dF x ∘ₗ (Q x).symm.toLinearMap
    have hL₀ (j : Fin 2) : L₀ (B j) = Vframe x j := by
      have hQj : Q x (b (p x) j) = B j := (b (p x)).equiv_apply j _ _
      change dF x ((Q x).symm (B j)) = Vframe x j
      rw [← hQj, LinearEquiv.symm_apply_apply]
      exact congrArg (dF x) (hPx x hx j).symm
    have hFrameL : Orthonormal ℝ (L₀ ∘ B.toBasis) := by
      rw [show L₀ ∘ B.toBasis = Vframe x from funext hL₀]
      exact hFrame x hx
    let L := L₀.isometryOfOrthonormal (v := B.toBasis) B.orthonormal hFrameL
    have hL (j : Fin 2) : L (B j) = Vframe x j := hL₀ j
    have hNorm (v : H) : L (NormedSpace.normalize v) = NormedSpace.normalize (L v) := by
      simp only [NormedSpace.normalize, map_smul, L.norm_map]
    have hMapped := congrArg L h
    rw [hNorm, frameTangent, map_add, map_smul, map_smul, hL, hL] at hMapped
    have hLD : L (Q x (dp x (coordinateTriangleEdgeVelocity i))) =
        dF x (dp x (coordinateTriangleEdgeVelocity i)) :=
      congrArg (dF x) ((Q x).symm_apply_apply _)
    rw [hLD] at hMapped
    rw [deriv_composed_coordinateTriangleEdge i (hp.differentiable (by decide) _)
      (hF.differentiable (by decide) _)]
    exact hMapped
  · simpa only [Finset.sum_add_distrib, finRotate_apply] using hSum


/-- Gauss–Bonnet on one positively oriented smoothly parametrized
triangular face, with signed boundary geodesic curvature and the actual
exterior angles. The turning index is derived from the moving frame. -/
public theorem integral_gaussBonnet_curvedTriangle
    {F : Plane → E} (hF : ContDiff ℝ 3 F)
    (b : Plane → Module.Basis (Fin 2) ℝ Plane) (P : Fin 2 → Plane → Plane)
    (hP : ∀ i, ContDiff ℝ 2 (P i))
    (p : Plane → Plane) (hp : ContDiff ℝ 2 p) (hpInj : InjOn p standardCoordinateTriangle)
    (hPx : ∀ x ∈ p '' standardCoordinateTriangle, ∀ i, P i x = b x i)
    (hFrame : ∀ x ∈ p '' standardCoordinateTriangle,
      ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ fderiv ℝ F y (P i y)))
    (hOrient : ∀ z ∈ standardCoordinateTriangle,
      0 < (b (p z)).det (fun i ↦ fderiv ℝ p z (coords i))) :
    let U (z : Plane) := fderiv ℝ F z (P 0 z)
    let V (z : Plane) := fderiv ℝ F z (P 1 z)
    let σ (i : Fin 3) := p ∘ coordinateTriangleEdge i
    let γ (i : Fin 3) := F ∘ σ i
    (∫ z in p '' standardCoordinateTriangle,
      chartCurvatureNumerator (inducedChartMetric F) z (b z) * surfaceDensity F coords z) +
      (∑ i, ∫ t in (0 : ℝ)..1, geodesicCurvature (γ i)
        (orientedEdgeConormal (γ i) (U ∘ σ i) (V ∘ σ i)) t * ‖deriv (γ i) t‖) +
      (∑ i : Fin 3, (Real.pi - InnerProductGeometry.angle (-(deriv (γ i) 1))
        (deriv (γ (i+1)) 0))) = 2 * Real.pi := by
  have hX (z : Plane) (hz : z ∈ standardCoordinateTriangle) : p z ∈ p '' standardCoordinateTriangle :=
    ⟨z,hz,rfl⟩
  obtain ⟨θ,hSmooth,hT,hTurn⟩ := exists_curvedTriangle_tangent_lifts hF b P hP p hp
    (fun z hz ↦ hPx (p z) (hX z hz)) (fun z hz ↦ (hFrame (p z) (hX z hz)).self_of_nhds) hOrient
  exact integral_gaussBonnet_curvedTriangle_of_turning hF b P hP p hp hpInj hPx hFrame hOrient
    θ hSmooth hT hTurn

end LeanGeometry.Ilmanen1995
