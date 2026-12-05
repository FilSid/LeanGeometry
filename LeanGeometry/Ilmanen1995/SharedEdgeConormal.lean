module

public import LeanGeometry.Ilmanen1995.FaceGeodesicCurvature
public import LeanGeometry.Ilmanen1995.SharedEdgeReparametrization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module

/-! # Canonical inward conormals on reversed material edges -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

variable {X E : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive quarter-turn of a vector in a two-dimensional immersed
plane is unchanged by a positively oriented orthonormal change of frame. -/
public theorem frameLeftTurn_eq_of_positive_basis_change
    (L : X →ₗ[ℝ] E) (hL : Injective L) (b c : Module.Basis (Fin 2) ℝ X)
    (hb : Orthonormal ℝ (fun j ↦ L (b j))) (hc : Orthonormal ℝ (fun j ↦ L (c j)))
    (hPos : 0 < b.det c) (u : X) :
    frameLeftTurn (L (b 0)) (L (b 1)) (L u) =
      frameLeftTurn (L (c 0)) (L (c 1)) (L u) := by
  let A := LinearEquiv.ofInjective L hL
  let B := b.map A
  let C := c.map A
  have hB : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp hb
  have hC : Orthonormal ℝ C := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp hc
  have hDet := (B.toOrthonormalBasis hB).det_to_matrix_orthonormalBasis_real
    (C.toOrthonormalBasis hC)
  rw [Module.Basis.toBasis_toOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis] at hDet
  have hTrans (f : Fin 2 → X) : B.det (A ∘ f) = b.det f := by
    simp [B, Module.Basis.det_apply, Function.comp_def]
  rw [show (C : Fin 2 → LinearMap.range L) = A ∘ c by rfl, hTrans] at hDet
  have hDetOne : b.det c = 1 := hDet.resolve_right (by linarith)
  have hSameDet (v : X) : b.det ![u,v] = c.det ![u,v] := by
    have h := DFunLike.congr_fun (b.det.eq_smul_basis_det c) ![u,v]
    simpa only [smul_apply, smul_eq_mul, hDetOne, one_mul] using h
  let U (b' : Module.Basis (Fin 2) ℝ X) :=
    (-⟪L u, L (b' 1)⟫_ℝ) • b' 0 + ⟪L u, L (b' 0)⟫_ℝ • b' 1
  have hU (b' : Module.Basis (Fin 2) ℝ X) :
      L (U b') = frameLeftTurn (L (b' 0)) (L (b' 1)) (L u) := by
    simp only [U, map_add, map_smul, frameLeftTurn]
  have hZero : L (U b - U c) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      ⟪L (U b - U c), L (U b - U c)⟫_ℝ =
          ⟪L (U b), L (U b - U c)⟫_ℝ - ⟪L (U c), L (U b - U c)⟫_ℝ := by
          rw [map_sub L (U b) (U c), inner_sub_left]
      _ = 0 := by
        rw [hU b, hU c, inner_frameLeftTurn_map_eq_basis_det b L hb,
          inner_frameLeftTurn_map_eq_basis_det c L hc, hSameDet, sub_self]
  exact (hU b).symm.trans ((sub_eq_zero.mp (by simpa only [map_sub] using hZero)).trans (hU c))

/-- Two coordinate frames that are both positive in the same material
coordinates induce the same positive quarter-turn in their common image. -/
public theorem frameLeftTurn_eq_of_positive_material_frames
    (L : X →ₗ[ℝ] E) (hL : Injective L) (a b c : Module.Basis (Fin 2) ℝ X)
    (hb : Orthonormal ℝ (fun j ↦ L (b j))) (hc : Orthonormal ℝ (fun j ↦ L (c j)))
    (hbPos : 0 < a.det b) (hcPos : 0 < a.det c) (u : X) :
    frameLeftTurn (L (b 0)) (L (b 1)) (L u) =
      frameLeftTurn (L (c 0)) (L (c 1)) (L u) := by
  have hbc : 0 < b.det c := by
    have hMul : 0 < a.det b * b.det c := (a.det_mul_det b c).symm ▸ hcPos
    exact pos_of_mul_pos_right hMul hbPos.le
  exact frameLeftTurn_eq_of_positive_basis_change L hL b c hb hc hbc u

/-- Traversing an embedded material edge in the opposite endpoint order
reverses its actual normalized ambient tangent at every matched interior
point, regardless of the speeds of the two traversals. -/
public theorem normalize_deriv_eq_neg_of_reverse_sharedEdge
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {p q : ℝ → M} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc c d))
    (hpInj : InjOn p (Icc a b)) (hqInj : InjOn q (Icc c d))
    (hSame : p '' Icc a b = q '' Icc c d) (hEnds : p a = q d ∧ p b = q c)
    (F : M → E)
    (hpF : ContDiffOn ℝ 1 (F ∘ p) (Ioo a b)) (hqF : ContDiffOn ℝ 1 (F ∘ q) (Ioo c d))
    (hpVel : ∀ t ∈ Ioo a b, deriv (F ∘ p) t ≠ 0)
    (hqVel : ∀ t ∈ Ioo c d, deriv (F ∘ q) t ≠ 0)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo c d) (hPoint : p s = q t) :
    NormedSpace.normalize (deriv (F ∘ p) s) =
      -NormedSpace.normalize (deriv (F ∘ q) t) := by
  obtain ⟨φ,_,_,_,_,_,hImage,hCurve,hDiff,hNeg⟩ :=
    exists_smooth_reverse_sharedEdge_reparam one_ne_zero hab hcd hp hq hpInj hqInj
      hSame hEnds F hpF hqF hpVel hqVel
  have hφs : φ s ∈ Ioo c d := hImage ▸ mem_image_of_mem φ hs
  have hMatch : φ s = t := hqInj (Ioo_subset_Icc_self hφs) (Ioo_subset_Icc_self ht)
    ((hCurve (Ioo_subset_Icc_self hs)).symm.trans hPoint)
  have hComp : F ∘ p =ᶠ[𝓝 s] (F ∘ q) ∘ φ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact congrArg F (hCurve (Ioo_subset_Icc_self hx))
  have hDq := ((hqF (φ s) hφs).contDiffAt (Ioo_mem_nhds hφs.1 hφs.2)).differentiableAt_one
  have hDφ := ((hDiff s hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt_one
  have hDer := hDq.hasDerivAt.scomp s hDφ.hasDerivAt
  rw [hComp.deriv_eq, hDer.deriv, NormedSpace.normalize_smul_of_neg (hNeg s hs), hMatch]

/-- At a matched interior point of a reversed seam, positively oriented
orthonormal frames from a common immersion give opposite conormals. The
ambient paths can be their own smooth extensions off the seam. -/
public theorem frameLeftTurn_normalize_deriv_eq_neg_of_common_material_coordinates
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Z → E} {q : ℝ → Z} {γ₁ γ₂ : ℝ → E} {s t : ℝ}
    (hγ₂ : γ₂ =ᶠ[𝓝 t] F ∘ q) (hF : DifferentiableAt ℝ F (q t))
    (hq : DifferentiableAt ℝ q t) (hImm : Injective (fderiv ℝ F (q t)))
    (a b c : Module.Basis (Fin 2) ℝ Z)
    (hb : Orthonormal ℝ (fun j ↦ fderiv ℝ F (q t) (b j)))
    (hc : Orthonormal ℝ (fun j ↦ fderiv ℝ F (q t) (c j)))
    (hbPos : 0 < b.det a) (hcPos : 0 < c.det a)
    (hReverse : NormedSpace.normalize (deriv γ₁ s) = -NormedSpace.normalize (deriv γ₂ t)) :
    let L := fderiv ℝ F (q t)
    frameLeftTurn (L (b 0)) (L (b 1)) (NormedSpace.normalize (deriv γ₁ s)) =
      -frameLeftTurn (L (c 0)) (L (c 1)) (NormedSpace.normalize (deriv γ₂ t)) := by
  intro L
  let u := ‖deriv γ₂ t‖⁻¹ • deriv q t
  have hu : NormedSpace.normalize (deriv γ₂ t) = L u := by
    rw [NormedSpace.normalize, map_smul, hγ₂.deriv_eq, (hF.hasFDerivAt.comp_hasDerivAt t
      hq.hasDerivAt).deriv]
  have hPos (d : Module.Basis (Fin 2) ℝ Z) (hd : 0 < d.det a) : 0 < a.det d := by
    apply pos_of_mul_pos_right _ hd.le
    rw [d.det_mul_det, d.det_self]
    exact zero_lt_one
  have hTurn := frameLeftTurn_eq_of_positive_material_frames L.toLinearMap hImm a b c hb hc
    (hPos b hbPos) (hPos c hcPos) u
  rw [hReverse, hu, show frameLeftTurn (L (b 0)) (L (b 1)) (-L u) =
      -frameLeftTurn (L (b 0)) (L (b 1)) (L u) by
    simp only [frameLeftTurn, inner_neg_left]; module]
  exact congrArg Neg.neg hTurn

/-- Matched points on opposite traversals of one material seam have
opposite actual conormals when both face frames are positive in the same
immersion coordinates. This applies to independently extended ambient
edge paths, since only their derivatives on the open seam are used. -/
public theorem frameLeftTurn_normalize_deriv_eq_neg_of_reverse_sharedEdge
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {p q : ℝ → Z} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc c d))
    (hpInj : InjOn p (Icc a b)) (hqInj : InjOn q (Icc c d))
    (hSame : p '' Icc a b = q '' Icc c d) (hEnds : p a = q d ∧ p b = q c)
    (F : Z → E)
    (hpF : ContDiffOn ℝ 1 (F ∘ p) (Ioo a b)) (hqF : ContDiffOn ℝ 1 (F ∘ q) (Ioo c d))
    (hpVel : ∀ t ∈ Ioo a b, deriv (F ∘ p) t ≠ 0)
    (hqVel : ∀ t ∈ Ioo c d, deriv (F ∘ q) t ≠ 0)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo c d) (hPoint : p s = q t)
    {γ₁ γ₂ : ℝ → E} (hγ₁ : γ₁ =ᶠ[𝓝 s] F ∘ p) (hγ₂ : γ₂ =ᶠ[𝓝 t] F ∘ q)
    (hF : DifferentiableAt ℝ F (q t)) (hqAt : DifferentiableAt ℝ q t)
    (hImm : Injective (fderiv ℝ F (q t)))
    (std b₁ b₂ : Module.Basis (Fin 2) ℝ Z)
    (hb₁ : Orthonormal ℝ (fun j ↦ fderiv ℝ F (q t) (b₁ j)))
    (hb₂ : Orthonormal ℝ (fun j ↦ fderiv ℝ F (q t) (b₂ j)))
    (hb₁Pos : 0 < b₁.det std) (hb₂Pos : 0 < b₂.det std) :
    let L := fderiv ℝ F (q t)
    frameLeftTurn (L (b₁ 0)) (L (b₁ 1)) (NormedSpace.normalize (deriv γ₁ s)) =
      -frameLeftTurn (L (b₂ 0)) (L (b₂ 1)) (NormedSpace.normalize (deriv γ₂ t)) := by
  apply frameLeftTurn_normalize_deriv_eq_neg_of_common_material_coordinates hγ₂ hF hqAt hImm
    std b₁ b₂ hb₁ hb₂ hb₁Pos hb₂Pos
  rw [hγ₁.deriv_eq, hγ₂.deriv_eq]
  exact normalize_deriv_eq_neg_of_reverse_sharedEdge hab hcd hp hq hpInj hqInj hSame hEnds
    F hpF hqF hpVel hqVel hs ht hPoint

end LeanGeometry.Ilmanen1995
