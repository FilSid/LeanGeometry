module

public import LeanGeometry.Ilmanen1995.RegularBallSphereEdgeCurvatureIntegral
public import LeanGeometry.Ilmanen1995.RegularBallRadialEdgeConormal
import all LeanGeometry.Ilmanen1995.NativeMaterialSeamCancellation

/-! # The actual outer triangle conormal is the inward radial conormal -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1
local notation "std" => Module.Basis.finTwoProd ℝ

variable {M E A : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

/-- On a genuine spherical side the Gauss–Bonnet conormal is the
negative normalized radial gradient from the original material atlas.
The proof uses regularity of the actual sphere score and the fact that
the entire closed triangle lies on the ball side. -/
public theorem IndexedRegularBallCut.sphereEdge_conormal_eq_inward_radial
    (hr : 0 < r) (a : C.Triangle × Fin 3)
    (hEdge : MapsTo (C.materialEdge a) J° (S.position ⁻¹' Metric.sphere y r))
    {t : ℝ} (ht : t ∈ J°) :
    let i := a.1
    let q := C.coordinates i
    let j := C.idx i.1
    let z := q (coordinateTriangleEdge a.2 t)
    let X := S.position ∘ S.inverse j
    let ρ := fun w ↦ ‖X w-y‖
    let g := Huisken1990.chartGradient X std ρ z
    planarImmersionPathConormal (S.position ∘ C.materialFace i) (coordinateTriangleEdge a.2) t =
      -‖g‖⁻¹ • g := by
  intro i q j z X ρ g
  let w := coordinateTriangleEdge a.2 t
  have hw : w ∈ standardCoordinateTriangle := coordinateTriangleEdge_mem a.2 (Ioo_subset_Icc_self ht)
  have hz : z ∈ (S.charts j).target := C.in_target i.1 i.2 hw
  have hSphere : dist (X z) y = r := Metric.mem_sphere.mp (hEdge ht)
  have hρz : ρ z = r := (dist_eq_norm _ _).symm.trans hSphere
  have hX : DifferentiableAt ℝ X z :=
    ((S.smooth j).differentiableOn (by decide)).differentiableAt ((S.charts j).open_target.mem_nhds hz)
  have hρ : DifferentiableAt ℝ ρ z := by
    have hPos : 0 < ‖X z-y‖ := by change 0 < ρ z; rwa [hρz]
    have hNonzero : X z-y ≠ 0 := norm_pos_iff.mp hPos
    exact (hX.sub_const y).norm ℝ hNonzero
  have hDρ : fderiv ℝ ρ z ≠ 0 := by
    let x := S.inverse j z
    have hXeq : x = (S.charts j).symm z := S.inverse_eq j hz
    have hx : x ∈ (S.charts j).source := hXeq.symm ▸ (S.charts j).map_target hz
    have hxz : (S.charts j) x = z := by rw [hXeq,(S.charts j).right_inv hz]
    have hScore : D.score none x = 0 := by
      rw [D.boundary_score]
      change ρ z ^ 2-r^2 = 0
      rw [hρz,sub_self]
    have hReg := D.regular j x hx none hScore
    rw [hxz] at hReg
    have hFn : D.score none ∘ S.inverse j = fun w ↦ ρ w ^ 2-r^2 := by
      funext w'
      exact D.boundary_score (S.inverse j w')
    intro hZero
    apply hReg
    rw [hFn,fderiv_sub_const,fderiv_fun_pow 2 hρ,hZero,smul_zero]
  have hQ : DifferentiableAt ℝ q w := ((C.pieces i.1).smooth i.2).differentiable (by decide) w
  have hQBij : Bijective (fderiv ℝ q w) :=
    ⟨(C.pieces i.1).rank i.2 w hw,
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ q w).toLinearMap)).mp
        ((C.pieces i.1).rank i.2 w hw)⟩
  have hImm : Injective (fderiv ℝ X z) := native_chart_immersion S j hz
  have hImmComp : Injective (fderiv ℝ (X ∘ q) w) := by
    rw [fderiv_comp (g := X) (f := q) w hX hQ]
    exact hImm.comp hQBij.1
  have hRegComp : fderiv ℝ (ρ ∘ q) w ≠ 0 := by
    rw [fderiv_comp (g := ρ) (f := q) w hρ hQ]
    intro he
    apply hDρ
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,hu⟩ := hQBij.2 v
    rw [← hu]
    exact DFunLike.congr_fun he u
  have hEdgeLevel (s : ℝ) (hs : s ∈ J°) : (ρ ∘ q) (coordinateTriangleEdge a.2 s) = r := by
    have h := Metric.mem_sphere.mp (hEdge hs)
    rw [dist_eq_norm] at h
    exact h
  have hCut (v : Plane) (hv : v ∈ standardCoordinateTriangle) : (ρ ∘ q) v ≤ r := by
    have hm : C.materialFace i v ∈ S.position ⁻¹' Metric.closedBall y r :=
      C.iUnion_materialFace ▸ mem_iUnion.mpr ⟨i,mem_image_of_mem _ hv⟩
    have hd := Metric.mem_closedBall.mp hm
    rw [dist_eq_norm] at hd
    exact hd
  have he := planarImmersionPathConormal_eq_inward_chartGradient a.2 ht
    (hX.comp w hQ) hImmComp (hρ.comp w hQ) hRegComp hEdgeLevel hCut
  have hGrad : Huisken1990.chartGradient (X ∘ q) std (ρ ∘ q) w = g :=
    Huisken1990.chartGradient_comp_basis std std hQ hX hρ hImm hQBij
  change planarImmersionPathConormal (X ∘ q) (coordinateTriangleEdge a.2) t =
    -‖Huisken1990.chartGradient (X ∘ q) std (ρ ∘ q) w‖⁻¹ •
      Huisken1990.chartGradient (X ∘ q) std (ρ ∘ q) w at he
  rw [hGrad] at he
  exact he

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
