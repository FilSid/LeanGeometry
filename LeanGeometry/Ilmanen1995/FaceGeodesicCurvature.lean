module

public import LeanGeometry.Ilmanen1995.BoundaryConnection
public import LeanGeometry.Ilmanen1995.TriangleStokes
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Intrinsic boundary curvature of a parametrized triangular face

The oriented quarter-turn of an actual edge tangent gives its inward
conormal. At a positive corner the principal phase difference is the
supplement of the interior angle measured in the induced metric.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "coords" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rotation through a positive right angle in the oriented frame plane,
applied to the frame components of a vector. -/
@[expose] public noncomputable def frameLeftTurn (U V u : E) : E :=
  (-⟪u, V⟫_ℝ) • U + ⟪u, U⟫_ℝ • V

private theorem frameTangent_inner_left {U V : E} (hU : ‖U‖ = 1)
    (hUV : ⟪U,V⟫_ℝ = 0) (θ : ℝ) :
    ⟪frameTangent U V θ, U⟫_ℝ = Real.cos θ := by
  have hVU : ⟪V,U⟫_ℝ = 0 := by rwa [real_inner_comm]
  simp [frameTangent, inner_add_left, real_inner_smul_left, hU, hVU]

private theorem frameTangent_inner_right {U V : E} (hV : ‖V‖ = 1)
    (hUV : ⟪U,V⟫_ℝ = 0) (θ : ℝ) :
    ⟪frameTangent U V θ, V⟫_ℝ = Real.sin θ := by
  simp [frameTangent, inner_add_left, real_inner_smul_left, hV, hUV]

/-- The quarter-turn of a tangent represented by a phase is its oriented
unit conormal, with the same phase. -/
public theorem frameLeftTurn_frameTangent {U V : E}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hUV : ⟪U,V⟫_ℝ = 0) (θ : ℝ) :
    frameLeftTurn U V (frameTangent U V θ) = frameConormal U V θ := by
  rw [frameLeftTurn, frameTangent_inner_left hU hUV, frameTangent_inner_right hV hUV]
  rfl

/-- The conormal of an actual regular edge is defined by its tangent and
frame, independently of the chosen real lift of the tangent angle. -/
@[expose] public noncomputable def orientedEdgeConormal (γ U V : ℝ → E) (t : ℝ) : E :=
  frameLeftTurn (U t) (V t) (NormedSpace.normalize (deriv γ t))

/-- The signed geodesic curvature of the actual arc, integrated with its
actual arclength density, is its turning plus the chart connection integral. -/
public theorem integral_geodesicCurvature_orientedEdgeConormal_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F U V : X → E} {σ : ℝ → X} {θ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hσ : ContDiff ℝ 1 σ)
    (hθ : ContDiffOn ℝ 1 θ (Icc a b)) (hγ : ∀ t ∈ Icc a b, deriv (F ∘ σ) t ≠ 0)
    (hFrame : ∀ t ∈ Icc a b, ‖U (σ t)‖ = 1 ∧ ‖V (σ t)‖ = 1 ∧ ⟪U (σ t), V (σ t)⟫_ℝ = 0)
    (hT : ∀ t ∈ Icc a b, NormedSpace.normalize (deriv (F ∘ σ) t) =
      frameTangent (U (σ t)) (V (σ t)) (θ t)) :
    (∫ t in a..b, geodesicCurvature (F ∘ σ)
      (orientedEdgeConormal (F ∘ σ) (U ∘ σ) (V ∘ σ)) t * ‖deriv (F ∘ σ) t‖) =
      θ b - θ a + (∫ t in a..b, chartConnectionForm U V (σ t) (fun _ ↦ deriv σ t)) := by
  let D := derivWithin θ (Icc a b)
  let conn (t : ℝ) := chartConnectionForm U V (σ t) (fun _ ↦ deriv σ t)
  have hD : IntervalIntegrable D volume a b :=
    (hθ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).intervalIntegrable_of_Icc hab.le
  have hConn (t : ℝ) : conn t = ⟪deriv (U ∘ σ) t, V (σ t)⟫_ℝ :=
    chartConnectionForm_along_curve_eq (hU.differentiable one_ne_zero (σ t))
      (hσ.differentiable one_ne_zero t)
  have hconn : IntervalIntegrable conn volume a b := by
    rw [show conn = _ from funext hConn]
    exact ((hU.comp hσ).continuous_deriv_one.inner (hV.comp hσ).continuous).intervalIntegrable a b
  have hDer (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt θ (D t) t :=
    (((hθ.differentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  calc
    _ = ∫ t in a..b, D t + conn t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab.le
      intro t ht
      obtain ⟨hU',hV',hUV⟩ := hFrame t (Ioo_subset_Icc_self ht)
      have hn : orientedEdgeConormal (F ∘ σ) (U ∘ σ) (V ∘ σ) t =
          frameConormal (U (σ t)) (V (σ t)) (θ t) := by
        change frameLeftTurn (U (σ t)) (V (σ t)) (NormedSpace.normalize (deriv (F ∘ σ) t)) = _
        rw [hT t (Ioo_subset_Icc_self ht), frameLeftTurn_frameTangent hU' hV' hUV]
      have htN := Ioo_mem_nhds ht.1 ht.2
      have hG := geodesicCurvature_mul_speed_eq (hγ t (Ioo_subset_Icc_self ht))
        (((hU.comp hσ).differentiable one_ne_zero t).hasDerivAt)
        (((hV.comp hσ).differentiable one_ne_zero t).hasDerivAt) (hDer t ht)
        (Filter.mem_of_superset htN fun r hr ↦ hFrame r (Ioo_subset_Icc_self hr))
        (Filter.mem_of_superset htN fun r hr ↦ hT r (Ioo_subset_Icc_self hr))
      simpa only [geodesicCurvature, hn, hConn, Function.comp_apply] using hG
    _ = _ := by
      rw [intervalIntegral.integral_add hD hconn,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hθ.continuousOn hDer hD]

/-- At a positive corner, the real principal phase change is the exterior
angle of the actual edge directions in the ambient induced metric. -/
public theorem principal_phase_eq_exterior_angle {U V u v : E} {α β : ℝ}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hUV : ⟪U,V⟫_ℝ = 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hIn : NormedSpace.normalize u = frameTangent U V α)
    (hOut : NormedSpace.normalize v = frameTangent U V β)
    (hPos : 0 < ⟪frameLeftTurn U V u, v⟫_ℝ) :
    (((β - α : ℝ) : Real.Angle)).toReal =
      Real.pi - InnerProductGeometry.angle (-u) v := by
  let θ : Real.Angle := ((β - α : ℝ) : Real.Angle)
  have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv₀ : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨hcos, hsin⟩ := frameCorner_cos_sin hU hV hUV α β
  have hs : 0 < Real.sin (β - α) := by
    rw [hsin, ← frameLeftTurn_frameTangent hU hV hUV, ← hIn, ← hOut]
    have hCalc : ⟪frameLeftTurn U V (NormedSpace.normalize u), NormedSpace.normalize v⟫_ℝ =
        ‖u‖⁻¹ * ‖v‖⁻¹ * ⟪frameLeftTurn U V u, v⟫_ℝ := by
      simp only [NormedSpace.normalize, frameLeftTurn, real_inner_smul_left,
        real_inner_smul_right, inner_add_left]
      ring
    rw [hCalc]
    exact mul_pos (mul_pos (inv_pos.mpr hu₀) (inv_pos.mpr hv₀)) hPos
  have hθ : θ.toReal ∈ Ioo (0 : ℝ) Real.pi := by
    apply Real.Angle.toReal_mem_Ioo_iff_sign_pos.mpr
    rw [Real.Angle.sign, sign_eq_one_iff]
    simpa only [θ, Real.Angle.sin_coe] using hs
  have hAngle : InnerProductGeometry.angle (NormedSpace.normalize u) (NormedSpace.normalize v) =
      InnerProductGeometry.angle u v := by
    simp only [NormedSpace.normalize,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hu₀),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hv₀)]
  have hcosEq : Real.cos θ.toReal = Real.cos (InnerProductGeometry.angle u v) := by
    rw [Real.Angle.cos_toReal, show Real.Angle.cos θ = Real.cos (β - α) from Real.Angle.cos_coe _,
      hcos, ← hIn, ← hOut, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        (NormedSpace.norm_normalize hu) (NormedSpace.norm_normalize hv), hAngle]
  have hEq : θ.toReal = InnerProductGeometry.angle u v :=
    Real.injOn_cos (Ioo_subset_Icc_self hθ)
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hcosEq
  rw [InnerProductGeometry.angle_neg_left]
  linarith only [hEq]

private theorem inner_map_frame_eq_repr {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin 2) ℝ X) (L : X →ₗ[ℝ] E)
    (h : Orthonormal ℝ (fun i ↦ L (b i))) (u : X) (i : Fin 2) :
    ⟪L u, L (b i)⟫_ℝ = b.repr u i := by
  have hmap : L u = ∑ j, b.repr u j • L (b j) := by
    calc
      L u = L (∑ j, b.repr u j • b j) := congrArg L (b.sum_repr u).symm
      _ = _ := by simp only [map_sum, map_smul]
  conv_lhs => arg 2; rw [hmap]
  simp only [sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp h, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The sign detecting the inward side or a positive turn is exactly the
oriented determinant of the material tangent directions. -/
public theorem inner_frameLeftTurn_map_eq_basis_det
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin 2) ℝ X) (L : X →ₗ[ℝ] E)
    (h : Orthonormal ℝ (fun i ↦ L (b i))) (u v : X) :
    ⟪frameLeftTurn (L (b 0)) (L (b 1)) (L u), L v⟫_ℝ = b.det ![u,v] := by
  have hv (i : Fin 2) : ⟪L (b i), L v⟫_ℝ = b.repr v i := by
    rw [real_inner_comm, inner_map_frame_eq_repr b L h]
  rw [b.det_apply, Matrix.det_fin_two]
  simp only [frameLeftTurn, inner_add_left, real_inner_smul_left, hv, inner_map_frame_eq_repr b L h,
    Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The standard triangle edges in positive boundary order. -/
@[expose] public def coordinateTriangleEdge (i : Fin 3) : ℝ → Plane :=
  ![fun t ↦ (t,0), fun t ↦ (1-t,t), fun t ↦ (0,1-t)] i

/-- The oriented velocities of the three standard triangle edges. -/
@[expose] public def coordinateTriangleEdgeVelocity (i : Fin 3) : Plane :=
  ![(1,0),(-1,1),(0,-1)] i

/-- The three affine material paths have the corresponding constant velocities. -/
public theorem hasDerivAt_coordinateTriangleEdge (i : Fin 3) (t : ℝ) :
    HasDerivAt (coordinateTriangleEdge i) (coordinateTriangleEdgeVelocity i) t := by
  fin_cases i
  · simpa [coordinateTriangleEdge, coordinateTriangleEdgeVelocity] using
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
  · simpa [coordinateTriangleEdge, coordinateTriangleEdgeVelocity] using
      ((hasDerivAt_id t).const_sub (1 : ℝ)).prodMk (hasDerivAt_id t)
  · simpa [coordinateTriangleEdge, coordinateTriangleEdgeVelocity] using
      (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_id t).const_sub (1 : ℝ))

/-- Each coordinate edge is smooth as a path in the material plane. -/
public theorem contDiff_coordinateTriangleEdge (i : Fin 3) : ContDiff ℝ 1 (coordinateTriangleEdge i) := by
  fin_cases i
  · change ContDiff ℝ 1 (fun t : ℝ ↦ (t, (0 : ℝ)))
    fun_prop
  · change ContDiff ℝ 1 (fun t : ℝ ↦ ((1 : ℝ) - t, t))
    fun_prop
  · change ContDiff ℝ 1 (fun t : ℝ ↦ ((0 : ℝ), 1 - t))
    fun_prop

/-- The closed parameter interval traces an edge of the standard coordinate triangle. -/
public theorem coordinateTriangleEdge_mem (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 1) :
    coordinateTriangleEdge i t ∈ standardCoordinateTriangle := by
  obtain ⟨h₀,h₁⟩ := ht
  fin_cases i
  · change t ∈ Icc 0 1 ∧ (0 : ℝ) ∈ Icc 0 (1 - t)
    exact ⟨⟨h₀,h₁⟩,⟨le_rfl,sub_nonneg.mpr h₁⟩⟩
  · change (1 - t) ∈ Icc 0 1 ∧ t ∈ Icc 0 (1 - (1 - t))
    exact ⟨⟨by linarith,by linarith⟩,⟨h₀,by linarith⟩⟩
  · change (0 : ℝ) ∈ Icc 0 1 ∧ (1 - t) ∈ Icc 0 (1 - 0)
    exact ⟨⟨le_rfl,zero_le_one⟩,⟨by linarith,by linarith⟩⟩

/-- Successive positively oriented material edges agree at their common endpoint. -/
public theorem coordinateTriangleEdge_next_start (i : Fin 3) :
    coordinateTriangleEdge (i + 1) 0 = coordinateTriangleEdge i 1 := by
  fin_cases i <;> norm_num [coordinateTriangleEdge]

private theorem coordinateTriangleCenter_det (i : Fin 3) (t : ℝ) :
    (Module.Basis.finTwoProd ℝ).det
      ![coordinateTriangleEdgeVelocity i, ((1/3,1/3) : Plane) - coordinateTriangleEdge i t] = 1/3 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  fin_cases i <;> norm_num [coordinateTriangleEdgeVelocity, coordinateTriangleEdge,
    Module.Basis.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]
  ring

private theorem coordinateTriangleCorner_det (i : Fin 3) :
    (Module.Basis.finTwoProd ℝ).det
      ![coordinateTriangleEdgeVelocity i, coordinateTriangleEdgeVelocity (i + 1)] = 1 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  fin_cases i <;> norm_num [coordinateTriangleEdgeVelocity, Module.Basis.toMatrix_apply,
    Module.Basis.coe_finTwoProd_repr]

private theorem basis_finTwoProd_eq_coords : ⇑(Module.Basis.finTwoProd ℝ) = coords := by
  funext i
  fin_cases i <;> simp

private theorem basis_det_map_two (b : Module.Basis (Fin 2) ℝ Plane)
    (L : Plane →ₗ[ℝ] Plane) (u v : Plane) :
    b.det ![L u, L v] = b.det (L ∘ coords) * (Module.Basis.finTwoProd ℝ).det ![u,v] := by
  have hVec : (![L u, L v] : Fin 2 → Plane) = L ∘ ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have hDet : b.det ![u,v] = b.det coords * (Module.Basis.finTwoProd ℝ).det ![u,v] := by
    have h := DFunLike.congr_fun ((b.det).eq_smul_basis_det (Module.Basis.finTwoProd ℝ)) ![u,v]
    simpa only [smul_apply, smul_eq_mul, basis_finTwoProd_eq_coords] using h
  rw [hVec, b.det_comp, b.det_comp, hDet, mul_assoc]

/-- The ambient edge velocity is the material velocity pushed through both chart differentials. -/
public theorem deriv_composed_coordinateTriangleEdge {p : Plane → Plane} {F : Plane → E}
    (i : Fin 3) {t : ℝ} (hp : DifferentiableAt ℝ p (coordinateTriangleEdge i t))
    (hF : DifferentiableAt ℝ F (p (coordinateTriangleEdge i t))) :
    deriv (F ∘ p ∘ coordinateTriangleEdge i) t =
      fderiv ℝ F (p (coordinateTriangleEdge i t))
        (fderiv ℝ p (coordinateTriangleEdge i t) (coordinateTriangleEdgeVelocity i)) := by
  exact (hF.hasFDerivAt.comp_hasDerivAt t
    (hp.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coordinateTriangleEdge i t))).deriv

/-- The standard inward displacement points toward the interior even at an
edge endpoint. Any point strictly between the edge and the barycenter has
strictly positive triangle coordinates and sum less than one. -/
public theorem coordinateTriangleEdge_toward_center (i : Fin 3) {t s : ℝ}
    (ht : t ∈ Icc 0 1) (hs : s ∈ Ioo 0 1) :
    let w := coordinateTriangleEdge i t + s • (((1/3,1/3) : Plane) - coordinateTriangleEdge i t)
    0 < w.1 ∧ 0 < w.2 ∧ w.1 + w.2 < 1 := by
  have h := coordinateTriangleEdge_mem i ht
  rcases h with ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
  have hst : 0 < 1 - s := sub_pos.mpr hs.2
  let z := coordinateTriangleEdge i t
  have h₁ : 0 ≤ (1-s) * z.1 := mul_nonneg hst.le hx
  have h₂ : 0 ≤ (1-s) * z.2 := mul_nonneg hst.le hy
  have h₃ : (1-s) * (z.1 + z.2) ≤ 1-s :=
    (mul_le_mul_of_nonneg_left (show z.1 + z.2 ≤ 1 by dsimp [z]; linarith) hst.le).trans_eq (mul_one _)
  change 0 < z.1 + s * (1/3 - z.1) ∧ 0 < z.2 + s * (1/3 - z.2) ∧
    z.1 + s * (1/3 - z.1) + (z.2 + s * (1/3 - z.2)) < 1
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [hs.1,h₁,h₂,h₃]

/-- Along a positively parametrized curved triangle edge the quarter-turn
of the unit tangent points into the face. Positivity is tested against the
pushforward of the displacement toward the barycenter. -/
public theorem orientedEdgeConormal_curvedTriangle_inward {F : Plane → E}
    {p : Plane → Plane} (b : Plane → Module.Basis (Fin 2) ℝ Plane)
    (i : Fin 3) {t : ℝ}
    (hp : DifferentiableAt ℝ p (coordinateTriangleEdge i t))
    (hF : DifferentiableAt ℝ F (p (coordinateTriangleEdge i t)))
    (hFrame : Orthonormal ℝ (fun j ↦ fderiv ℝ F (p (coordinateTriangleEdge i t))
      (b (p (coordinateTriangleEdge i t)) j)))
    (hOrient : 0 < (b (p (coordinateTriangleEdge i t))).det
      (fun j ↦ fderiv ℝ p (coordinateTriangleEdge i t) (coords j))) :
    let σ := p ∘ coordinateTriangleEdge i
    let U (z : Plane) := fderiv ℝ F z (b z 0)
    let V (z : Plane) := fderiv ℝ F z (b z 1)
    let n := orientedEdgeConormal (F ∘ σ) (U ∘ σ) (V ∘ σ)
    let inward := fderiv ℝ F (σ t) (fderiv ℝ p (coordinateTriangleEdge i t)
      (((1/3,1/3) : Plane) - coordinateTriangleEdge i t))
    deriv (F ∘ σ) t ≠ 0 ∧ 0 < ⟪n t, inward⟫_ℝ := by
  intro σ U V n inward
  let P := (fderiv ℝ p (coordinateTriangleEdge i t)).toLinearMap
  let L := (fderiv ℝ F (σ t)).toLinearMap
  let d := coordinateTriangleEdgeVelocity i
  let v := ((1/3,1/3) : Plane) - coordinateTriangleEdge i t
  have hDer : deriv (F ∘ σ) t = L (P d) := deriv_composed_coordinateTriangleEdge i hp hF
  have hPair : ⟪frameLeftTurn (U (σ t)) (V (σ t)) (deriv (F ∘ σ) t), inward⟫_ℝ =
      (b (σ t)).det (P ∘ coords) * (1/3 : ℝ) := by
    rw [hDer]
    change ⟪frameLeftTurn (L (b (σ t) 0)) (L (b (σ t) 1)) (L (P d)), L (P v)⟫_ℝ = _
    rw [inner_frameLeftTurn_map_eq_basis_det (b (σ t)) L hFrame,
      basis_det_map_two, coordinateTriangleCenter_det]
  have hPositive : 0 < ⟪frameLeftTurn (U (σ t)) (V (σ t)) (deriv (F ∘ σ) t), inward⟫_ℝ := by
    rw [hPair]
    exact mul_pos hOrient (by norm_num)
  have hNe : deriv (F ∘ σ) t ≠ 0 := by
    intro h
    simp [h, frameLeftTurn] at hPositive
  refine ⟨hNe,?_⟩
  have hNorm : 0 < ‖deriv (F ∘ σ) t‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hNe)
  have hScale :
      ⟪n t,inward⟫_ℝ = ‖deriv (F ∘ σ) t‖⁻¹ *
        ⟪frameLeftTurn (U (σ t)) (V (σ t)) (deriv (F ∘ σ) t), inward⟫_ℝ := by
    simp only [n, orientedEdgeConormal, comp_apply, NormedSpace.normalize, frameLeftTurn,
      inner_add_left, real_inner_smul_left]
    ring
  rw [hScale]
  exact mul_pos hNorm hPositive

/-- The three corner turns of a positively oriented curved face are the
actual exterior angles of the incoming and outgoing tangent vectors.
Both derivatives at a vertex use the same differential of the face map. -/
public theorem curvedTriangle_principal_phase_eq_exterior_angle
    {F : Plane → E} (p : Plane → Plane) (b : Plane → Module.Basis (Fin 2) ℝ Plane)
    (i : Fin 3) (α β : ℝ)
    (hp : DifferentiableAt ℝ p (coordinateTriangleEdge i 1))
    (hF : DifferentiableAt ℝ F (p (coordinateTriangleEdge i 1)))
    (hFrame : Orthonormal ℝ (fun j ↦ fderiv ℝ F (p (coordinateTriangleEdge i 1))
      (b (p (coordinateTriangleEdge i 1)) j)))
    (hOrient : 0 < (b (p (coordinateTriangleEdge i 1))).det
      (fun j ↦ fderiv ℝ p (coordinateTriangleEdge i 1) (coords j)))
    (hIn : NormedSpace.normalize (deriv (F ∘ p ∘ coordinateTriangleEdge i) 1) =
      frameTangent (fderiv ℝ F (p (coordinateTriangleEdge i 1)) (b (p (coordinateTriangleEdge i 1)) 0))
        (fderiv ℝ F (p (coordinateTriangleEdge i 1)) (b (p (coordinateTriangleEdge i 1)) 1)) α)
    (hOut : NormedSpace.normalize (deriv (F ∘ p ∘ coordinateTriangleEdge (i+1)) 0) =
      frameTangent (fderiv ℝ F (p (coordinateTriangleEdge i 1)) (b (p (coordinateTriangleEdge i 1)) 0))
        (fderiv ℝ F (p (coordinateTriangleEdge i 1)) (b (p (coordinateTriangleEdge i 1)) 1)) β) :
    (((β - α : ℝ) : Real.Angle)).toReal = Real.pi -
      InnerProductGeometry.angle (-(deriv (F ∘ p ∘ coordinateTriangleEdge i) 1))
        (deriv (F ∘ p ∘ coordinateTriangleEdge (i+1)) 0) := by
  let x := coordinateTriangleEdge i 1
  let P := (fderiv ℝ p x).toLinearMap
  let L := (fderiv ℝ F (p x)).toLinearMap
  let U := L (b (p x) 0)
  let V := L (b (p x) 1)
  let u := deriv (F ∘ p ∘ coordinateTriangleEdge i) 1
  let v := deriv (F ∘ p ∘ coordinateTriangleEdge (i+1)) 0
  have hu : u = L (P (coordinateTriangleEdgeVelocity i)) :=
    deriv_composed_coordinateTriangleEdge i hp hF
  have hv : v = L (P (coordinateTriangleEdgeVelocity (i+1))) := by
    have hp' : DifferentiableAt ℝ p (coordinateTriangleEdge (i+1) 0) := by
      rwa [coordinateTriangleEdge_next_start]
    have hF' : DifferentiableAt ℝ F (p (coordinateTriangleEdge (i+1) 0)) := by
      rwa [coordinateTriangleEdge_next_start]
    have h := deriv_composed_coordinateTriangleEdge (i+1) hp' hF'
    rwa [coordinateTriangleEdge_next_start] at h
  have hPos : 0 < ⟪frameLeftTurn U V u, v⟫_ℝ := by
    rw [hu,hv]
    change 0 < ⟪frameLeftTurn (L (b (p x) 0)) (L (b (p x) 1))
      (L (P (coordinateTriangleEdgeVelocity i))), L (P (coordinateTriangleEdgeVelocity (i+1)))⟫_ℝ
    rw [inner_frameLeftTurn_map_eq_basis_det (b (p x)) L hFrame,
      basis_det_map_two, coordinateTriangleCorner_det, mul_one]
    exact hOrient
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h, frameLeftTurn] at hPos
  have hv₀ : v ≠ 0 := by
    intro h
    simp [h] at hPos
  exact principal_phase_eq_exterior_angle (hFrame.norm_eq_one 0) (hFrame.norm_eq_one 1)
    (hFrame.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)) hu₀ hv₀ hIn hOut hPos

/-- Integrating signed geodesic curvature along the three actual curved
edges yields their total phase change plus the positive boundary connection
integral. Every term uses its own ambient speed and inward conormal. -/
public theorem sum_integral_geodesicCurvature_curvedTriangle_eq
    {F : Plane → E} (hF : ContDiff ℝ 1 F)
    {p : Plane → Plane} (hp : ContDiff ℝ 1 p)
    (b : Plane → Module.Basis (Fin 2) ℝ Plane)
    (hFrame : ∀ x ∈ standardCoordinateTriangle, Orthonormal ℝ
      (fun j ↦ fderiv ℝ F (p x) (b (p x) j)))
    (hOrient : ∀ x ∈ standardCoordinateTriangle,
      0 < (b (p x)).det (fun j ↦ fderiv ℝ p x (coords j)))
    (θ : Fin 3 → ℝ → ℝ) (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (Icc 0 1)) :
    let U (z : Plane) := fderiv ℝ F z (b z 0)
    let V (z : Plane) := fderiv ℝ F z (b z 1)
    let σ (i : Fin 3) := p ∘ coordinateTriangleEdge i
    ContDiff ℝ 1 U → ContDiff ℝ 1 V →
    (∀ i t, t ∈ Icc 0 1 → NormedSpace.normalize (deriv (F ∘ σ i) t) =
      frameTangent (U (σ i t)) (V (σ i t)) (θ i t)) →
    (∑ i, ∫ t in (0 : ℝ)..1, geodesicCurvature (F ∘ σ i)
      (orientedEdgeConormal (F ∘ σ i) (U ∘ σ i) (V ∘ σ i)) t * ‖deriv (F ∘ σ i) t‖) =
      (∑ i, (θ i 1 - θ i 0)) +
      ∑ i, ∫ t in (0 : ℝ)..1, chartConnectionForm U V (σ i t) (fun _ ↦ deriv (σ i) t) := by
  intro U V σ hU hV hT
  have hEdge (i : Fin 3) :
      (∫ t in (0 : ℝ)..1, geodesicCurvature (F ∘ σ i)
        (orientedEdgeConormal (F ∘ σ i) (U ∘ σ i) (V ∘ σ i)) t * ‖deriv (F ∘ σ i) t‖) =
      θ i 1 - θ i 0 +
        ∫ t in (0 : ℝ)..1, chartConnectionForm U V (σ i t) (fun _ ↦ deriv (σ i) t) := by
    apply integral_geodesicCurvature_orientedEdgeConormal_eq zero_lt_one hU hV
      (hp.comp (contDiff_coordinateTriangleEdge i)) (hθ i) ?_ ?_ (hT i)
    · intro t ht
      have hX := coordinateTriangleEdge_mem i ht
      exact (orientedEdgeConormal_curvedTriangle_inward b i (hp.differentiable one_ne_zero _)
        (hF.differentiable one_ne_zero _) (hFrame _ hX) (hOrient _ hX)).1
    · intro t ht
      have h := hFrame _ (coordinateTriangleEdge_mem i ht)
      exact ⟨h.norm_eq_one 0,h.norm_eq_one 1,h.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)⟩
  simp only [hEdge, Finset.sum_add_distrib]

end LeanGeometry.Ilmanen1995
