module

public import LeanGeometry.Ilmanen1995.PlanarImmersedGaussBonnet
public import LeanGeometry.Ilmanen1995.InwardConormal
import all LeanGeometry.Ilmanen1995.FaceGeodesicCurvature
import all LeanGeometry.Ilmanen1995.CurvedTriangleGaussBonnet
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Module

/-! # The reference-face conormal of a regular level edge is intrinsically inward -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "Δ" => standardCoordinateTriangle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_combination_of_orthonormal_pair
    {u v : E} (hU : ‖u‖ = 1) (hV : ‖v‖ = 1) (hUV : ⟪u,v⟫_ℝ = 0) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a^2 + b^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hUV,
    norm_smul,norm_smul,hU,hV,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
  ring

/-- For a regular level crossing the oriented reference edge of an
immersed triangle contained in the closed sublevel, the actual conormal
in Gauss–Bonnet is the negative normalized material gradient of the
level function. -/
public theorem planarImmersionPathConormal_eq_inward_chartGradient
    {X : Plane → E} {ρ : Plane → ℝ} (j : Fin 3) {t h : ℝ} (ht : t ∈ Ioo 0 1)
    (hX : DifferentiableAt ℝ X (coordinateTriangleEdge j t))
    (hImm : Injective (fderiv ℝ X (coordinateTriangleEdge j t)))
    (hρ : DifferentiableAt ℝ ρ (coordinateTriangleEdge j t))
    (hReg : fderiv ℝ ρ (coordinateTriangleEdge j t) ≠ 0)
    (hSide : ∀ s ∈ Ioo 0 1, ρ (coordinateTriangleEdge j s) = h)
    (hSub : ∀ z ∈ Δ, ρ z ≤ h) :
    let g := Huisken1990.chartGradient X std ρ (coordinateTriangleEdge j t)
    planarImmersionPathConormal X (coordinateTriangleEdge j) t = - ‖g‖⁻¹ • g := by
  let z := coordinateTriangleEdge j t
  let L := (fderiv ℝ X z).toLinearMap
  let D := (fderiv ℝ ρ z).toLinearMap
  let d := coordinateTriangleEdgeVelocity j
  let w := ((1/3,1/3) : Plane) - z
  let g := Huisken1990.chartGradient X std ρ z
  let n := planarImmersionPathConormal X (coordinateTriangleEdge j) t
  change n = -‖g‖⁻¹ • g
  have hConst : ρ ∘ coordinateTriangleEdge j =ᶠ[𝓝 t] fun _ ↦ h :=
    by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hSide s hs
  have hd0 : D d = 0 :=
    ((hρ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coordinateTriangleEdge j t)).deriv.symm.trans
      ((hasDerivAt_const t h).congr_of_eventuallyEq hConst).deriv)
  have hDet : (std).det ![d,w] = (1/3 : ℝ) := coordinateTriangleCenter_det j t
  have hLI : LinearIndependent ℝ ![d,w] :=
    ((Module.Basis.is_basis_iff_det std).mpr (by rw [hDet]; norm_num)).1
  have hCard : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by
    simp [Module.finrank_prod]
  let c : Module.Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank hLI hCard
  have hc : (c : Fin 2 → Plane) = ![d,w] := coe_basisOfLinearIndependentOfCardEqFinrank hLI hCard
  have hWle : D w ≤ 0 := by
    have hz : z ∈ Δ := coordinateTriangleEdge_mem j (Ioo_subset_Icc_self ht)
    have hm : ((1/3,1/3) : Plane) ∈ Δ := by
      change (1/3 : ℝ) ∈ Icc 0 1 ∧ (1/3 : ℝ) ∈ Icc 0 (1-1/3)
      norm_num
    have hmCone : w ∈ posTangentConeAt Δ z :=
      sub_mem_posTangentConeAt_of_segment_subset (convex_standardCoordinateTriangle.segment_subset hz hm)
    have hMax : IsMaxOn ρ Δ z := fun u hu ↦ (hSide t ht).symm ▸ hSub u hu
    exact hMax.isLocalMaxOn.hasFDerivWithinAt_nonpos hρ.hasFDerivAt.hasFDerivWithinAt hmCone
  have hW : D w < 0 := by
    apply lt_of_le_of_ne hWle
    intro hw0
    apply hReg
    apply ContinuousLinearMap.ext
    intro x
    change D x = 0
    rw [← c.sum_repr x,map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, congrFun hc i]
    fin_cases i <;> simp [hd0,hw0]
  let B (i : Fin 2) := chartGramSchmidtFrame X i z
  have hBOrtho : Orthonormal ℝ (fun i ↦ L (B i)) := orthonormal_chartGramSchmidtFrame hImm
  have hBLI : LinearIndependent ℝ B := hBOrtho.linearIndependent.of_comp L
  let b : Module.Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank hBLI hCard
  have hb : (b : Fin 2 → Plane) = B := coe_basisOfLinearIndependentOfCardEqFinrank hBLI hCard
  have hOrtho : Orthonormal ℝ (fun i ↦ L (b i)) := hb.symm ▸ hBOrtho
  have hPos : 0 < (std).det b := by
    rw [hb]
    exact det_chartGramSchmidtFrame_pos hImm
  have hDet' : 0 < b.det ![d,w] := by
    have hm := (std).det_mul_det b c
    rw [hc,hDet] at hm
    exact pos_of_mul_pos_right (hm.symm ▸ (by norm_num : 0 < (1/3 : ℝ))) hPos.le
  let U := L (b 0)
  let V := L (b 1)
  have hU : ‖U‖ = 1 := hOrtho.norm_eq_one 0
  have hV : ‖V‖ = 1 := hOrtho.norm_eq_one 1
  have hUV : ⟪U,V⟫_ℝ = 0 := hOrtho.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hVU : ⟪V,U⟫_ℝ = 0 := (real_inner_comm _ _).trans hUV
  have hVelocity : deriv (X ∘ coordinateTriangleEdge j) t = L d :=
    (hX.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coordinateTriangleEdge j t)).deriv
  have hd : L d ≠ 0 := by
    intro he
    have hd := hImm (he.trans (map_zero _).symm)
    fin_cases j <;> simp [d,coordinateTriangleEdgeVelocity] at hd
  let u := ‖L d‖⁻¹ • d
  let a := b.repr u 0
  let q := b.repr u 1
  have hLD (x : Plane) : L x = b.repr x 0 • U + b.repr x 1 • V := by
    conv_lhs => rw [← b.sum_repr x, map_sum, Fin.sum_univ_two]
    simp only [map_smul,U,V]
  have hLu : L u = a • U + q • V := hLD u
  have hNormLu : ‖L u‖ = 1 := by
    have hT : L u = NormedSpace.normalize (L d) := by rw [show u = ‖L d‖⁻¹ • d from rfl,map_smul]; rfl
    rw [hT]
    exact NormedSpace.norm_normalize hd
  have hAq : a^2+q^2 = 1 := by
    rw [← norm_sq_combination_of_orthonormal_pair hU hV hUV,← hLu,hNormLu,one_pow]
  have hN : n = frameLeftTurn U V (L u) := by
    unfold n
    change frameLeftTurn (L (B 0)) (L (B 1)) (NormedSpace.normalize
      (deriv (X ∘ coordinateTriangleEdge j) t)) =
        frameLeftTurn (L (b 0)) (L (b 1)) (L u)
    rw [← congrFun hb 0,← congrFun hb 1,hVelocity]
    congr 1
    change ‖L d‖⁻¹ • L d = L (‖L d‖⁻¹ • d)
    rw [map_smul]
  have hNC : n = (-q) • U + a • V := by
    rw [hN,frameLeftTurn, inner_map_frame_eq_repr b L hOrtho,inner_map_frame_eq_repr b L hOrtho]
  have hnUnit : ‖n‖ = 1 := by
    have he : ‖n‖ ^ 2 = 1 := by
      rw [hNC,norm_sq_combination_of_orthonormal_pair hU hV hUV]
      linarith
    nlinarith [norm_nonneg n]
  have hnW : 0 < ⟪n,L w⟫_ℝ := by
    rw [hN,inner_frameLeftTurn_map_eq_basis_det b L hOrtho]
    have he : b.det ![u,w] = ‖L d‖⁻¹ * b.det ![d,w] := by
      simp only [Module.Basis.det_apply,Matrix.det_fin_two,Module.Basis.toMatrix_apply,
        Matrix.cons_val_zero,Matrix.cons_val_one,u,map_smul,Finsupp.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hd)) hDet'
  obtain ⟨hgRange,hgDot⟩ := Huisken1990.chartGradient_spec_basis std X ρ z hImm
  obtain ⟨x,hx⟩ : ∃ x, L x = g := hgRange
  let p := b.repr x 0
  let s := b.repr x 1
  have hG : g = p • U + s • V := hx ▸ hLD x
  have hGu : ⟪g,L u⟫_ℝ = 0 := by
    have he : ⟪g,L u⟫_ℝ = D u := hgDot u
    rw [he]
    change D (‖L d‖⁻¹ • d) = 0
    rw [map_smul,hd0,smul_zero]
  have hpq : p*a + s*q = 0 := by
    rw [hG,hLu] at hGu
    simpa [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hUV,hVU,real_inner_self_eq_norm_sq,hU,hV,mul_comm] using hGu
  let scale := -q*p + a*s
  have hP : p = scale * (-q) := by
    calc
      p = p * (a^2+q^2) := by rw [hAq,mul_one]
      _ = scale * (-q) + a * (p*a+s*q) := by dsimp only [scale]; ring
      _ = _ := by rw [hpq,mul_zero,add_zero]
  have hS : s = scale * a := by
    calc
      s = s * (a^2+q^2) := by rw [hAq,mul_one]
      _ = scale * a + q * (p*a+s*q) := by dsimp only [scale]; ring
      _ = _ := by rw [hpq,mul_zero,add_zero]
  have hg : g = scale • n := by
    rw [hG,hNC,smul_add,smul_smul,smul_smul,← hP,← hS]
  have hneg : scale < 0 := by
    have h := hgDot w
    change ⟪g,L w⟫_ℝ = D w at h
    rw [hg,real_inner_smul_left] at h
    exact neg_of_mul_neg_left (h ▸ hW) hnW.le
  have hnG : ‖g‖ = -scale := by rw [hg,norm_smul,hnUnit,mul_one,Real.norm_eq_abs,abs_of_neg hneg]
  rw [hnG, hg, smul_smul]
  suffices e : -( -scale)⁻¹ * scale = 1 by rw [e,one_smul]
  field_simp [hneg.ne]

end LeanGeometry.Ilmanen1995
