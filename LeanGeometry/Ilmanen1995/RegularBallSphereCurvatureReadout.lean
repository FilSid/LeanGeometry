module

public import LeanGeometry.Ilmanen1995.RegularBallSphereEdgeCurvatureIntegral
import all LeanGeometry.Ilmanen1995.PositiveMovingFrame
import all LeanGeometry.Ilmanen1995.UnorientedSharedEdgeCancellation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Intrinsic signed curvature as a measurable material function -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace unitInterval

local notation "Plane" => ℝ × ℝ
local notation "J" => Icc (0 : ℝ) 1
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem measurable_planar_geodesicCurvature (X : Plane → E) (j : Fin 3) :
    Measurable (geodesicCurvature (X ∘ coordinateTriangleEdge j)
      (planarImmersionPathConormal X (coordinateTriangleEdge j))) := by
  borelize E
  let p := coordinateTriangleEdge j
  let v := deriv (X ∘ p)
  have hp : Measurable p := (contDiff_coordinateTriangleEdge j).continuous.measurable
  have hv : Measurable v := measurable_deriv _
  have hn : Measurable (fun t ↦ NormedSpace.normalize (v t)) := hv.norm.inv.smul hv
  have hAccel : Measurable (curveCurvatureVector (X ∘ p)) :=
    hv.norm.inv.smul (measurable_deriv _)
  have hDA := measurable_fderiv_apply_const ℝ X ((1,0) : Plane)
  have hDB := measurable_fderiv_apply_const ℝ X ((0,1) : Plane)
  have hCoeff : Measurable (chartFrameProjectionCoeff X) :=
    (hDA.inner hDB).div (hDA.norm.pow_const 2)
  have hQ : Measurable (chartFrameComplement X) := measurable_const.sub (hCoeff.smul measurable_const)
  have hDQ : Measurable (fun z ↦ fderiv ℝ X z (chartFrameComplement X z)) := by
    have hc : Continuous (fun z : (Plane →L[ℝ] E) × Plane ↦ z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp ((measurable_fderiv ℝ X).prodMk hQ)
  have hBasis (i : Fin 2) :
      Measurable (fun z ↦ fderiv ℝ X z (chartGramSchmidtFrame X i z)) := by
    fin_cases i
    · change Measurable (fun z ↦ fderiv ℝ X z (‖(fderiv ℝ X z) (1,0)‖⁻¹ • ((1,0) : Plane)))
      simp only [map_smul]
      exact hDA.norm.inv.smul hDA
    · change Measurable (fun z ↦ fderiv ℝ X z
        (‖(fderiv ℝ X z) (chartFrameComplement X z)‖⁻¹ • chartFrameComplement X z))
      simp only [map_smul]
      exact hDQ.norm.inv.smul hDQ
  have hU := (hBasis 0).comp hp
  have hV := (hBasis 1).comp hp
  exact hAccel.inner (((hn.inner hV).neg.smul hU).add ((hn.inner hU).smul hV))

namespace ProperImmersedSurfaceSlice

variable {M A : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

set_option maxHeartbeats 600000 in
/-- The exact Gauss–Bonnet geodesic curvature on the actual open
material edges defines a measurable function with zero values off
their union. The embedding transfers each geometric density to its
own physical arc and disjointness makes the prescription unique there. -/
public theorem IndexedRegularBallCut.exists_measurable_unpairedEdge_curvature
    {EB : Type*} [Fintype EB] (side : EB → C.Triangle × Fin 3)
    (hDisj : Pairwise (Disjoint on fun i ↦ C.materialEdge (side i) '' J°)) :
    ∃ kg : M → ℝ, Measurable kg ∧
      (∀ e t, t ∈ J° → kg (C.materialEdge (side e) t) =
        geodesicCurvature (S.position ∘ C.materialEdge (side e))
          (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
            (coordinateTriangleEdge (side e).2)) t) ∧
      ∀ x, x ∉ ⋃ e, C.materialEdge (side e) '' J° → kg x = 0 := by
  classical
  let c e := C.materialEdge (side e)
  let g e := geodesicCurvature (S.position ∘ c e)
    (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
      (coordinateTriangleEdge (side e).2))
  let p (e : EB) (v : J°) := c e v.val
  have hEmb (e : EB) : MeasurableEmbedding (p e) := by
    let a := side e
    let q := C.coordinates a.1 ∘ coordinateTriangleEdge a.2
    let j := C.idx a.1.1
    have hq : Continuous q := ((C.pieces a.1.1).smooth a.1.2).continuous.comp
      (contDiff_coordinateTriangleEdge a.2).continuous
    have hT : MapsTo q J (S.charts j).target :=
      fun _ ht ↦ C.in_target a.1.1 a.1.2 (coordinateTriangleEdge_mem _ ht)
    have he : EqOn (c e) ((S.charts j).symm ∘ q) J :=
      fun _ ht ↦ S.inverse_eq _ (hT ht)
    have hC : ContinuousOn (c e) J :=
      ((S.charts j).continuousOn_symm.comp hq.continuousOn hT).congr he
    have hInj : InjOn (c e) J := by
      intro u hu v hv hUV
      have hqeq := (S.charts j).symm.injOn (hT hu) (hT hv)
        ((he hu).symm.trans (hUV.trans (he hv)))
      exact injective_coordinateTriangleEdge a.2 ((C.pieces a.1.1).injOn a.1.2
        (coordinateTriangleEdge_mem _ hu) (coordinateTriangleEdge_mem _ hv) hqeq)
    exact ContinuousOn.measurableEmbedding measurableSet_Ioo (hC.mono Ioo_subset_Icc_self)
      (hInj.mono Ioo_subset_Icc_self)
  let piece (e : EB) : M → ℝ := extend (p e) (fun t ↦ g e t.val) 0
  have hPiece (e : EB) : Measurable (piece e) := by
    have hM : Measurable (g e) := measurable_planar_geodesicCurvature
      (S.position ∘ C.materialFace (side e).1) (side e).2
    exact (hEmb e).measurable_extend (hM.comp measurable_subtype_coe) measurable_const
  let kg (x : M) := ∑ e, piece e x
  have hZero (e : EB) {x : M} (hx : x ∉ c e '' J°) : piece e x = 0 := by
    apply extend_apply'
    exact fun ⟨t,ht⟩ ↦ hx ⟨t.val,t.property,ht⟩
  refine ⟨kg,Finset.measurable_sum _ (fun e _ ↦ hPiece e),?_,?_⟩
  · intro e t ht
    change (∑ i, piece i (c e t)) = g e t
    rw [Finset.sum_eq_single e]
    · exact (hEmb e).injective.extend_apply _ _ ⟨t,ht⟩
    · intro i _ hne
      exact hZero i (fun h ↦ disjoint_left.mp (hDisj hne) h ⟨t,ht,rfl⟩)
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · intro x hx
    exact Finset.sum_eq_zero fun e _ ↦ hZero e (fun h ↦ hx (mem_iUnion.mpr ⟨e,h⟩))

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
