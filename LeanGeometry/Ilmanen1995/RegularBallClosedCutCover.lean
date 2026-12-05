module

public import LeanGeometry.Ilmanen1995.RegularBallComponentBoundary
import LeanGeometry.Ilmanen1995.RegularBallCutOpenFace
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # The physical closure of the actual regular cut -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Filter Function Set SignType Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

omit [T2Space M] in
/-- At a regular cutting level every sphere point is a limit of material
points strictly inside the ball. The statement also allows an empty level. -/
public theorem closure_materialBall_eq_materialClosedBall (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) :
    closure (S.position ⁻¹' Metric.ball y r) = S.position ⁻¹' Metric.closedBall y r := by
  refine (closure_minimal (preimage_mono Metric.ball_subset_closedBall)
    (Metric.isClosed_closedBall.preimage S.proper.continuous)).antisymm ?_
  intro x hx
  change dist (S.position x) y ≤ r at hx
  by_cases hlt : dist (S.position x) y < r
  · exact subset_closure hlt
  have heq : dist (S.position x) y = r := hx.antisymm (le_of_not_gt hlt)
  have hs : D.score none x = 0 := by rw [D.boundary_score, ← dist_eq_norm, heq, sub_self]
  obtain ⟨j,hjx⟩ := S.cover x
  let a := S.charts j
  let u := a x
  let g := D.score none ∘ S.inverse j
  let L := fderiv ℝ g u
  have hu : u ∈ a.target := a.map_source hjx
  have hL : L ≠ 0 := D.regular j x hjx none hs
  have hne : ∃ v : Plane, L v ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  obtain ⟨w,hw⟩ := hne
  have hneg : ∃ v : Plane, L v < 0 := by
    rcases lt_or_gt_of_ne hw with hw | hw
    · exact ⟨w,hw⟩
    · exact ⟨-w,by simpa using hw⟩
  obtain ⟨v,hv⟩ := hneg
  let line (t : ℝ) := u + t • v
  have hline0 : line 0 = u := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hDg : HasFDerivAt g L u := ((D.smooth_score none j).contDiffAt
    (a.open_target.mem_nhds hu)).differentiableAt_one.hasFDerivAt
  have hDiff : HasDerivAt (g ∘ line) (L v) 0 := (hline0.symm ▸ hDg).comp_hasDerivAt 0 hline
  have hzero : (g ∘ line) 0 = 0 := by
    change D.score none (S.inverse j (line 0)) = 0
    rw [hline0,S.inverse_eq j hu,a.left_inv hjx,hs]
  have hExp : ∀ᶠ t in 𝓝[>] (0 : ℝ), (g ∘ line) t < 0 := by
    have hd : deriv (g ∘ line) 0 < 0 := hDiff.deriv.symm ▸ hv
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg hd hzero).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0), self_mem_nhdsWithin] with t ht htPos
    rw [zero_sub,sign_neg (neg_neg_of_pos (show 0 < t from htPos))] at ht
    exact sign_eq_neg_one_iff.mp ht
  have hlineU : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ a.target :=
    hline.continuousAt.eventually_mem (hline0.symm ▸ a.open_target.mem_nhds hu)
  rw [mem_closure_iff]
  intro V hV hxV
  have hm : ContinuousAt (a.symm ∘ line) (0 : ℝ) :=
    ((a.symm.continuousOn.continuousAt (a.open_target.mem_nhds hu)).comp_of_eq
      (hline.continuousAt) hline0)
  have hV' : ∀ᶠ t in 𝓝 (0 : ℝ), (a.symm ∘ line) t ∈ V := by
    apply hm.eventually_mem
    rw [show (a.symm ∘ line) 0 = x by rw [Function.comp_apply,hline0,a.left_inv hjx]]
    exact hV.mem_nhds hxV
  obtain ⟨t,ht,htV,htU⟩ := (hExp.and ((hV'.filter_mono nhdsWithin_le_nhds).and
    (hlineU.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨a.symm (line t),htV,?_⟩
  change D.score none (S.inverse j (line t)) < 0 at ht
  rw [S.inverse_eq j htU,D.boundary_score,← dist_eq_norm,sub_lt_zero] at ht
  change dist (S.position (a.symm (line t))) y < r
  exact (sq_lt_sq₀ dist_nonneg hr).mp ht

omit [T2Space M] in
/-- The closures of the actual final slit faces cover exactly the
physical closed cut. No material component is discarded. -/
public theorem iUnion_closure_finalFace_eq_materialClosedBall [FiniteDimensional ℝ E]
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r) (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)) :
    (⋃ f, closure (F.finalFace f)) = S.position ⁻¹' Metric.closedBall y r := by
  let U := S.position ⁻¹' Metric.ball y r \ D.graph
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  rw [← closure_iUnion_of_finite,F.iUnion_finalFace,F.closure_finalRegion hU,
    D.closure_open_materialFaceRegion_eq_closure_ball,D.closure_materialBall_eq_materialClosedBall hr]

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
