module

public import LeanGeometry.Ilmanen1995.ComplexAngleArc
public import LeanGeometry.Ilmanen1995.PositiveMovingFrame
public import LeanGeometry.Ilmanen1995.PlanarSectorTiling
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Induced angles of a planar tangent fan -/

namespace LeanGeometry.Ilmanen1995

open Complex Function Set
open scoped BigOperators ComplexConjugate InnerProductSpace Real

local notation "Plane" => ℝ × ℝ

/-- In the positive Gram–Schmidt frame of an immersion, complex
coordinates factor the real derivative through an isometric embedding
of the tangent plane into the ambient inner-product space. A positive
factor converts the coordinate cross product to the oriented complex
area form on the same plane. -/
public theorem exists_positive_induced_complex_coordinates
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Plane → E) (x : Plane) (hImm : Injective (fderiv ℝ X x)) :
    ∃ (C : Plane ≃ₗ[ℝ] ℂ) (J : ℂ →ₗᵢ[ℝ] E) (m : ℝ), 0 < m ∧
      (∀ u, J (C u) = fderiv ℝ X x u) ∧
      ∀ u v, planarEdgeCross u v = m * (conj (C u)*C v).im := by
  classical
  let d := (fderiv ℝ X x).toLinearMap
  let p (i : Fin 2) := chartGramSchmidtFrame X i x
  have hO : Orthonormal ℝ (d ∘ p) := orthonormal_chartGramSchmidtFrame hImm
  have hD : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by simp [Module.finrank_prod]
  let b := basisOfLinearIndependentOfCardEqFinrank (hO.linearIndependent.of_comp d) hD
  let c := Complex.basisOneI
  let C : Plane ≃ₗ[ℝ] ℂ := b.equivFun.trans c.equivFun.symm
  let A := d.comp C.symm.toLinearMap
  have hb : (b : Fin 2 → Plane) = p := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hOB : Orthonormal ℝ (d ∘ b) := hb.symm ▸ hO
  have hC (z : ℂ) : C.symm z = b.equivFun.symm (c.equivFun z) := rfl
  have hrepr (z : ℂ) : c.equivFun z = ![z.re,z.im] := by
    rw [Module.Basis.equivFun_apply]
    exact Complex.coe_basisOneI_repr z
  have hA (z : ℂ) : A z = ∑ i, c.equivFun z i • (d ∘ b) i := by
    change d (C.symm z) = _
    rw [hC,Module.Basis.equivFun_symm_apply,map_sum]
    simp only [map_smul,Function.comp_apply]
  have hInner (z w : ℂ) : ⟪A z,A w⟫_ℝ = ⟪z,w⟫_ℝ := by
    rw [hA,hA,hOB.inner_sum]
    simp [hrepr,Fin.sum_univ_two,Complex.inner,Complex.mul_re]
    ring
  let J : ℂ →ₗᵢ[ℝ] E := A.isometryOfInner hInner
  let std := Module.Basis.finTwoProd ℝ
  let m := std.det b
  have hm : 0 < m := by
    change 0 < std.det (b : Fin 2 → Plane)
    rw [hb]
    exact det_chartGramSchmidtFrame_pos hImm
  have hB (u : Plane) : b.equivFun u = ![(C u).re,(C u).im] :=
    (c.equivFun.apply_symm_apply (b.equivFun u)).symm.trans (hrepr (C u))
  refine ⟨C,J,m,hm,?_,?_⟩
  · intro u
    change d (C.symm (C u)) = d u
    rw [C.symm_apply_apply]
  · intro u v
    have hCross : b.det ![u,v] = (conj (C u)*C v).im := by
      rw [Module.Basis.det_apply,Matrix.det_fin_two]
      have hU := congrFun (hB u) (0 : Fin 2)
      have hV := congrFun (hB v) (0 : Fin 2)
      have hU' := congrFun (hB u) (1 : Fin 2)
      have hV' := congrFun (hB v) (1 : Fin 2)
      simp [Module.Basis.toMatrix_apply,← Module.Basis.equivFun_apply,
        hU,hV,hU',hV',Complex.mul_im]
      ring
    rw [← hCross,← basis_det_finTwoProd_eq_planarEdgeCross]
    have hAlt := congrFun (congrArg DFunLike.coe (std.det.eq_smul_basis_det b)) ![u,v]
    exact hAlt

/-- The angle sum in the actual metric induced by the chart
derivative. The zero defining form describes an interior vertex,
and a nonzero defining form describes a boundary vertex. The
hypotheses are exact closed-sector coverage and disjointness of the
strict sectors in the material coordinates. -/
public theorem sum_induced_angles_of_planarRaySector_tiling
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : Plane → E) (x : Plane) (hImm : Injective (fderiv ℝ X x))
    (a b : ι → Plane) (ell : Plane →L[ℝ] ℝ)
    (hPos : ∀ i, 0 < planarEdgeCross (a i) (b i))
    (hCover : (⋃ i, planarClosedRaySector (a i) (b i)) = {u | 0 ≤ ell u})
    (hDis : Pairwise (fun i j ↦ Disjoint (planarOpenRaySector (a i) (b i))
      (planarOpenRaySector (a j) (b j)))) :
    letI : Decidable (ell = 0) := Classical.propDecidable _
    (∑ i, InnerProductGeometry.angle (fderiv ℝ X x (a i)) (fderiv ℝ X x (b i))) =
      if ell = 0 then 2*π else π := by
  classical
  obtain ⟨C,J,m,hm,hMap,hCross⟩ := exists_positive_induced_complex_coordinates X x hImm
  let A (i : ι) := C (a i)
  let B (i : ι) := C (b i)
  let closed (i : ι) : Set ℂ := {z | 0 ≤ (conj (A i)*z).im ∧ 0 ≤ (conj z*B i).im}
  let strict (i : ι) : Set ℂ := {z | 0 < (conj (A i)*z).im ∧ 0 < (conj z*B i).im}
  have hPC (i : ι) : 0 < (conj (A i)*B i).im :=
    (mul_pos_iff_of_pos_left hm).mp (hCross (a i) (b i) ▸ hPos i)
  have hCC (i : ι) (z : ℂ) :
      z ∈ closed i ↔ C.symm z ∈ planarClosedRaySector (a i) (b i) := by
    have h₁ : planarEdgeCross (a i) (C.symm z) = m * (conj (A i)*z).im := by
      simpa only [C.apply_symm_apply] using hCross (a i) (C.symm z)
    have h₂ : planarEdgeCross (C.symm z) (b i) = m * (conj z*B i).im := by
      simpa only [C.apply_symm_apply] using hCross (C.symm z) (b i)
    change _ ↔ (0 ≤ planarEdgeCross (a i) (C.symm z) ∧ 0 ≤ planarEdgeCross (C.symm z) (b i))
    rw [h₁,h₂,mul_nonneg_iff_of_pos_left hm,mul_nonneg_iff_of_pos_left hm]
    rfl
  have hSC (i : ι) (z : ℂ) :
      z ∈ strict i ↔ C.symm z ∈ planarOpenRaySector (a i) (b i) := by
    have h₁ : planarEdgeCross (a i) (C.symm z) = m * (conj (A i)*z).im := by
      simpa only [C.apply_symm_apply] using hCross (a i) (C.symm z)
    have h₂ : planarEdgeCross (C.symm z) (b i) = m * (conj z*B i).im := by
      simpa only [C.apply_symm_apply] using hCross (C.symm z) (b i)
    change _ ↔ (0 < planarEdgeCross (a i) (C.symm z) ∧ 0 < planarEdgeCross (C.symm z) (b i))
    rw [h₁,h₂,mul_pos_iff_of_pos_left hm,mul_pos_iff_of_pos_left hm]
    rfl
  have hUC : (⋃ i, closed i) = {z : ℂ | 0 ≤ ell (C.symm z)} := by
    ext z
    have h : C.symm z ∈ (⋃ i, planarClosedRaySector (a i) (b i)) ↔ 0 ≤ ell (C.symm z) := by
      rw [hCover]
      rfl
    simpa only [mem_iUnion,hCC,mem_ofPred_eq] using h
  have hDS : Pairwise (fun i j ↦ Disjoint (strict i) (strict j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj ↦
      Set.disjoint_left.mp (hDis hij) ((hSC i z).mp hi) ((hSC j z).mp hj)
  have hSum : (∑ i, InnerProductGeometry.angle (fderiv ℝ X x (a i)) (fderiv ℝ X x (b i))) =
      ∑ i, arg (conj (A i)*B i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hMap,← hMap,J.angle_map]
    exact complex_angle_eq_positive_sector_argument (hPC i)
  rw [hSum]
  by_cases hzero : ell = 0
  · rw [ite_eq_left hzero]
    have hFull : (⋃ i, closed i) = univ := by simp [hUC,hzero]
    exact sum_arg_eq_two_pi_of_raySector_plane_tiling A B hPC hFull hDS
  · rw [ite_eq_right hzero]
    let L : ℂ →ₗ[ℝ] ℝ := ell.toLinearMap.comp C.symm.toLinearMap
    let n : ℂ := ⟨L Complex.I,-L 1⟩
    have hℓ (z : ℂ) : ell (C.symm z) = (conj n*z).im := by
      have hZ : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        apply Complex.ext <;> simp
      change L z = _
      calc
        _ = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L hZ
        _ = z.re * L 1 + z.im * L Complex.I := by
          rw [map_add,map_smul,map_smul]
          rfl
        _ = _ := by simp [n,Complex.mul_im]; ring
    have hN : n ≠ 0 := by
      intro hn
      apply hzero
      apply ContinuousLinearMap.ext
      intro u
      have h := hℓ (C u)
      simpa [hn,C.symm_apply_apply] using h
    have hHalf : (⋃ i, closed i) = {z | 0 ≤ (conj n*z).im} := by
      rw [hUC]
      exact Set.ext (fun z ↦ by simp only [mem_ofPred_eq,hℓ])
    exact sum_arg_eq_pi_of_raySector_halfPlane_tiling A B n hN hPC hHalf hDS

/-- A derivative tangent fan computes the sum of the induced
angles of its actual reference corners, with no choice of cyclic
ordering. Each reference corner uses the outgoing forward edge and
the inward reversal of its preceding edge. -/
public theorem sum_induced_corner_angles_of_derivative_tiling
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : Plane → E) (x : Plane) (hImm : Injective (fderiv ℝ X x))
    (k : ι → Fin 3) (L : ι → Plane ≃L[ℝ] Plane) (ell : Plane →L[ℝ] ℝ)
    (hPos : ∀ i, 0 < (L i).toLinearEquiv.toLinearMap.det)
    (hCover : (⋃ i, (L i).symm ⁻¹' referenceTriangleCornerCone (k i)) = {u | 0 ≤ ell u})
    (hDis : Pairwise (fun i j ↦ Disjoint ((L i).symm ⁻¹' referenceTriangleCornerSector (k i))
      ((L j).symm ⁻¹' referenceTriangleCornerSector (k j)))) :
    let a (i : ι) := L i (referenceTriangleCorner (finRotate 3 (k i))-referenceTriangleCorner (k i))
    let b (i : ι) := L i (referenceTriangleCorner (finRotate 3 (finRotate 3 (k i)))-
      referenceTriangleCorner (k i))
    letI : Decidable (ell = 0) := Classical.propDecidable _
    (∑ i, InnerProductGeometry.angle (fderiv ℝ X x (a i)) (fderiv ℝ X x (b i))) =
      if ell = 0 then 2*π else π := by
  classical
  intro a b
  have hRay (i : ι) : 0 < planarEdgeCross (a i) (b i) ∧
      (L i).symm ⁻¹' referenceTriangleCornerCone (k i) = planarClosedRaySector (a i) (b i) ∧
      (L i).symm ⁻¹' referenceTriangleCornerSector (k i) = planarOpenRaySector (a i) (b i) :=
    derivativeTriangleCorner_sectors_eq_rays (k i) (L i) (hPos i)
  refine sum_induced_angles_of_planarRaySector_tiling X x hImm a b ell
    (fun i ↦ (hRay i).1) ?_ ?_
  · exact (iUnion_congr fun i ↦ (hRay i).2.1.symm).trans hCover
  · intro i j hij
    rw [← (hRay i).2.2,← (hRay j).2.2]
    exact hDis hij

end LeanGeometry.Ilmanen1995
