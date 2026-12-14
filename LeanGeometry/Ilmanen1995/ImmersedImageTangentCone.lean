module

public import LeanGeometry.Ilmanen1995.C1TangentGraphMetric
public import LeanGeometry.Ilmanen1995.ProperImmersionLocalSheets
public import LeanGeometry.Ilmanen1995.MaterialLipschitzImageCover
import Mathlib.Tactic.Abel

/-! # A tangent cone trapping the image of a proper immersed slice -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff NNReal Topology

/-- The image of a regular C¹ chart near the base point lies in every
prescribed cone about its actual derivative range. The estimate uses the
exact projected coordinate and the small Lipschitz norm of the normal
graph, so it also applies at the vertex. -/
public theorem exists_c1_range_projection_cone_near
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : X → E} {x : X} (hF : ContDiffAt ℝ 1 F x) (hImm : Injective (fderiv ℝ F x))
    {U : Set X} (hU : U ∈ 𝓝 x) {ε : ℝ} (hε : 0 < ε) :
    let T := LinearMap.range (fderiv ℝ F x).toLinearMap
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ z ∈ W, ‖F z - F x - T.starProjection (F z - F x)‖ ≤ ε * ‖F z - F x‖ := by
  dsimp only
  let T := LinearMap.range (fderiv ℝ F x).toLinearMap
  let η : ℝ≥0 := ⟨ε, hε.le⟩
  obtain ⟨_, e, N, _, hxe, hsub, _, hcenter, _, _, hE, hN0, _, _, hNlip, hGraph, _, _, _, _⟩ :=
    exists_c1_tangent_graph_metric hF hImm hU (ε := η) hε
  refine ⟨e.source, e.open_source, hxe, hsub, ?_⟩
  intro z hz
  have hzTarget := e.map_source hz
  have h0Target : (0 : T) ∈ e.target := hcenter ▸ e.map_source hxe
  have hV : (e z : E) = T.starProjection (F z - F x) := congrArg Subtype.val (hE hz)
  have hGraphZ : F z = F x + (e z : E) + (N (e z) : E) := by
    have hh := hGraph (e z) hzTarget
    rwa [e.left_inv hz] at hh
  have hNormal : F z - F x - T.starProjection (F z - F x) = (N (e z) : E) := by
    rw [← hV, hGraphZ]
    abel
  have hL := lipschitzOnWith_iff_norm_sub_le.mp hNlip hzTarget h0Target
  rw [hN0, sub_zero, sub_zero] at hL
  rw [hNormal]
  exact hL.trans (mul_le_mul_of_nonneg_left (by
    change ‖(e z : E)‖ ≤ ‖F z - F x‖
    rw [hV]
    exact T.norm_starProjection_apply_le _) hε.le)

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In every covering material chart the native tangent plane is the
star projection onto the range of the chart-position differential. -/
public theorem tangentPlane_val_eq_chart_range_starProjection (S : ProperImmersedSurfaceSlice M E)
    {i : ℕ} {x : M} (hx : x ∈ (S.charts i).source) :
    (S.tangentPlane x).val =
      (LinearMap.range (fderiv ℝ (S.position ∘ S.inverse i) (S.charts i x)).toLinearMap).starProjection := by
  have hPlane := congrArg Subtype.val
    (materialSurfacePlane_eq_chart S.charts S.inverse S.cover S.position S.frameIndependent
      S.inverse_eq (fun j k ↦ (S.transitions j k).of_le (by norm_num)) S.smooth hx)
  let D := (fderiv ℝ (S.position ∘ S.inverse i) (S.charts i x)).toLinearMap
  change (S.tangentPlane x).val = (Submodule.span ℝ (range (D ∘ frame))).starProjection at hPlane
  have hBasis : (frame : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j
    fin_cases j <;> simp
  have hSpan : Submodule.span ℝ (range (D ∘ frame)) = LinearMap.range D := by
    rw [range_comp, ← Submodule.map_span, hBasis, (Module.Basis.finTwoProd ℝ).span_eq,
      LinearMap.range_eq_map]
  rw [hSpan] at hPlane
  exact hPlane

/-- At a material point the entire image of an open material neighborhood
obeys the cone inequality for the native tangent plane at the point. -/
public theorem exists_local_native_tangent_cone (S : ProperImmersedSurfaceSlice M E)
    (x : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      ∀ z ∈ W, ‖surfaceVarifoldNormalPosition (S.position z - S.position x, S.tangentPlane x)‖
        ≤ ε * ‖S.position z - S.position x‖ := by
  obtain ⟨i, hx⟩ := S.cover x
  let a := S.charts i
  let F := S.position ∘ S.inverse i
  have hT : a.target ∈ 𝓝 (a x) := a.open_target.mem_nhds (a.map_source hx)
  have hC : ContDiffAt ℝ 1 F (a x) := ((S.smooth i).contDiffAt hT).of_le (by norm_num)
  let D := fderiv ℝ F (a x)
  have hBasis : (frame : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j
    fin_cases j <;> simp
  have hImm : Injective D :=
    LinearMap.injective_of_linearIndependent (f := D.toLinearMap)
      (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent i _ (a.map_source hx))
  obtain ⟨V, hV, hxV, hVT, hCone⟩ := exists_c1_range_projection_cone_near hC hImm hT hε
  let W := a.source ∩ a ⁻¹' V
  refine ⟨W, a.isOpen_inter_preimage hV, ⟨hx, hxV⟩, ?_⟩
  intro z hz
  have hxEq : F (a x) = S.position x :=
    congrArg S.position ((S.inverse_eq i (a.map_source hx)).trans (a.left_inv hx))
  have hzEq : F (a z) = S.position z :=
    congrArg S.position ((S.inverse_eq i (hVT hz.2)).trans (a.left_inv hz.1))
  have hh := hCone (a z) hz.2
  rw [hxEq, hzEq] at hh
  change ‖S.position z - S.position x -
    (S.tangentPlane x).val (S.position z - S.position x)‖ ≤ ε * ‖S.position z - S.position x‖
  rw [S.tangentPlane_val_eq_chart_range_starProjection hx]
  exact hh

omit [FiniteDimensional ℝ E] in
/-- If an open material set contains the full fiber of a proper slice,
the preimage of some closed ambient ball is contained in that same set. -/
public theorem exists_preimage_closedBall_subset_open_fiber_cover (S : ProperImmersedSurfaceSlice M E)
    (y : E) {W : Set M} (hW : IsOpen W) (hFiber : S.position ⁻¹' {y} ⊆ W) :
    ∃ r : ℝ, 0 < r ∧ S.position ⁻¹' Metric.closedBall y r ⊆ W := by
  have hy : y ∉ S.position '' Wᶜ := by
    rintro ⟨x, hx, hxy⟩
    exact hx (hFiber (mem_singleton_iff.mpr hxy))
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    ((S.proper.isClosedMap _ hW.isClosed_compl).isOpen_compl.mem_nhds hy)
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro x hx
  by_contra hn
  exact hBall (Metric.closedBall_subset_ball (half_lt_self hr) hx) ⟨x, hn, rfl⟩

/-- If all points of an ambient fiber have the same native tangent plane,
the whole immersed image in a sufficiently small closed ambient ball
lies in any prescribed cone about that plane. -/
public theorem exists_image_tangent_cone_of_fiber_tangentPlane (S : ProperImmersedSurfaceSlice M E)
    (y : E) (P : SurfacePlane E) (hGood : ∀ x, S.position x = y → S.tangentPlane x = P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ range S.position ∩ Metric.closedBall y r,
      ‖surfaceVarifoldNormalPosition (z - y, P)‖ ≤ ε * ‖z - y‖ := by
  classical
  let I := S.position ⁻¹' {y}
  choose U hU hxU hCone using fun x : I ↦ S.exists_local_native_tangent_cone x.val hε
  let W := ⋃ x : I, U x
  have hW : IsOpen W := isOpen_iUnion hU
  have hFiber : I ⊆ W := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU _⟩
  obtain ⟨r, hr, hrW⟩ := S.exists_preimage_closedBall_subset_open_fiber_cover y hW hFiber
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨⟨z, rfl⟩, hz⟩
  obtain ⟨x, hzx⟩ := mem_iUnion.mp (hrW hz)
  have hxy : S.position x = y := mem_singleton_iff.mp x.property
  simpa only [hxy, hGood x hxy] using hCone x z hzx

/-- For a measure restricted to the actual immersed image, points
outside a cone with a compatible fiber plane have zero measure in all
sufficiently small positive ambient balls. -/
public theorem eventually_cone_excess_measure_zero_of_fiber_tangentPlane
    [MeasurableSpace E] [BorelSpace E] (S : ProperImmersedSurfaceSlice M E)
    (μ : Measure E) (y : E) (P : SurfacePlane E)
    (hGood : ∀ x, S.position x = y → S.tangentPlane x = P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (μ.restrict (range S.position))
      {z ∈ Metric.ball y r | ε * ‖z - y‖ < ‖surfaceVarifoldNormalPosition (z - y, P)‖} = 0 := by
  obtain ⟨R, hR, hCone⟩ := S.exists_image_tangent_cone_of_fiber_tangentPlane y P hGood hε
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  let A := {z ∈ Metric.ball y r | ε * ‖z - y‖ < ‖surfaceVarifoldNormalPosition (z - y, P)‖}
  have hOpen : IsOpen A := by
    change IsOpen (Metric.ball y r ∩ {z | ε * ‖z - y‖ < ‖(z - y) - P.val (z - y)‖})
    exact Metric.isOpen_ball.inter (isOpen_lt
      (continuous_const.mul (continuous_id.sub continuous_const).norm)
      (((continuous_id.sub continuous_const).sub
        (P.val.continuous.comp (continuous_id.sub continuous_const))).norm))
  have hEmpty : A ∩ range S.position = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hImage⟩
    exact (not_lt_of_ge (hCone z ⟨hImage, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball hr.2.le hz.1)⟩)) hz.2
  change (μ.restrict (range S.position)) A = 0
  rw [Measure.restrict_apply hOpen.measurableSet, hEmpty, measure_empty]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
