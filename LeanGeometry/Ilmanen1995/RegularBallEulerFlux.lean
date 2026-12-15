module

public import LeanGeometry.Ilmanen1995.RegularBallComponentEuler
public import LeanGeometry.Ilmanen1995.NativeSphereFenchelMajorant
public import LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
public import LeanGeometry.Ilmanen1995.RegularBallExteriorCurvatureIdentity
public import LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents
import all LeanGeometry.Ilmanen1995.CompactOpenCurvatureEnergy
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import Mathlib.Tactic.Linarith

/-! # Euler lower bound from the coarea gradient and the signed boundary term -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
  [T2Space M] [SecondCountableTopology M] [BorelSpace M] [Nonempty M] {r : ℝ}

local notation "cut" => S.position ⁻¹' Metric.closedBall y r
local notation "sph" => S.position ⁻¹' Metric.sphere y r

set_option maxHeartbeats 760000 in
private theorem lower_euler_by_gradient (hr : 1 < r)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hErr : Integrable (radialError K) (K.exteriorSlice r)) :
    (∫ x, ‖K.gradient x‖ ∂K.exteriorSlice r) / r ≤
      2 * Real.pi * (materialEulerCharacteristic ↥(cut) : ℝ) +
      (∫ x in (cut), S.secondFundamentalSq x ∂S.area) / 2 +
      ∫ x, radialError K x ∂K.exteriorSlice r := by
  obtain ⟨D,F,A,k,path,d,C,EI,EB,mesh,kg,hkg,hInt,hCover,hRead,hEq⟩ :=
    S.exists_regularBall_curvatureIdentity y (zero_lt_one.trans hr) hReg hSmooth
  let _ := mesh.finiteBoundarySide C
  let side : EB → C.Triangle × Fin 3 := fun e ↦ mesh.sides.symm (.inr e)
  have hEdge (e : EB) : MapsTo (C.materialEdge (side e)) J° (sph) := by
    intro t ht
    have ht' : C.materialEdge (side e) t ∈ ⋃ e : EB, C.materialEdge (side e) '' J° :=
      mem_iUnion.mpr ⟨e,mem_image_of_mem (C.materialEdge (side e)) ht⟩
    exact (hCover ▸ ht').1
  have hRead' (e : EB) (t : ℝ) (ht : t ∈ J°) :
      let x := C.materialEdge (side e) t
      let g := K.gradient x
      kg x = ⟪curveCurvatureVector (S.position ∘ C.materialEdge (side e)) t,-‖g‖⁻¹ • g⟫_ℝ := by
    let a := side e
    let j := C.idx a.1.1
    let z := C.coordinates a.1 (coordinateTriangleEdge a.2 t)
    let x := C.materialEdge a t
    have hz : z ∈ (S.charts j).target :=
      C.in_target _ _ (coordinateTriangleEdge_mem _ (Ioo_subset_Icc_self ht))
    have hxEq : x = (S.charts j).symm z := S.inverse_eq j hz
    have hx : x ∈ (S.charts j).source := hxEq.symm ▸ (S.charts j).map_target hz
    have hAt : S.charts j x = z := by rw [hxEq,(S.charts j).right_inv hz]
    have hRad : ‖S.position x-y‖ = r :=
      (dist_eq_norm _ _).symm.trans (Metric.mem_sphere.mp (hEdge e ht))
    have hg := exterior_gradient_chart K hx (hRad.symm ▸ hr)
    dsimp only at hg
    rw [hAt] at hg
    change kg x = ⟪_, -‖K.gradient x‖⁻¹ • K.gradient x⟫_ℝ
    rw [hg]
    exact hRead e t ht
  have hDom := signed_edge_lower_ae K C hr side hEdge kg hkg hRead'
  have hArc := C.nativeBoundaryArclength_eq_exteriorSlice_of_open_cover K hr hFull mesh hCover
  change C.nativeBoundaryArclength side = K.exteriorSlice r at hArc
  rw [hArc] at hDom hInt hEq
  simp only [setIntegral_congr_set C.openBall_ae_eq_closedBall] at hEq
  have hi : Integrable (fun x ↦ ‖K.gradient x‖ / r) (K.exteriorSlice r) := by
    apply (hInt.add hErr).mono'
      (K.continuous_gradient.norm.measurable.div_const r).aestronglyMeasurable
    filter_upwards [hDom] with x hx
    rwa [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (zero_lt_one.trans hr).le)]
  have hh := integral_mono_ae hi (hInt.add hErr) hDom
  rw [integral_div, integral_add' hInt hErr] at hh
  have hp : 0 ≤ ∫ x in (cut), ‖S.meanCurvature x‖^2 ∂S.area :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith only [hh,hEq,hp]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
