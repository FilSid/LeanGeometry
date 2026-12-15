module

public import LeanGeometry.Ilmanen1995.ProjectionJacobianLower
public import LeanGeometry.Ilmanen1995.MaterialGaussTilt
public import LeanGeometry.Ilmanen1995.NativeLocalProjectionChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Curvature control of the marked inverse branch -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]

private theorem norm_le_two_mul_projection_of_close (S : ProperImmersedSurfaceSlice M E)
    (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) {m : M}
    (h : ‖(S.tangentPlane m).val - P.starProjection‖ ≤ 1/2)
    {i : ℕ} (hm : m ∈ (S.charts i).source) (w : Plane) :
    let v := fderiv ℝ (S.position ∘ S.inverse i) (S.charts i m) w
    ‖v‖ ≤ 2 * ‖e (P.orthogonalProjectionOnto v)‖ := by
  intro v
  rw [e.norm_map]
  rw [S.tangentPlane_val_eq_chart_range_starProjection hm] at h
  have h' := le_norm_projection_of_close (a := 1/2)
    (h.trans (by norm_num : (1:ℝ)/2 ≤ 1-1/2)) v ⟨w,rfl⟩
  linarith only [h']

private theorem chart_control_projection_branch
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x)) {z : Plane} (hz : z ∈ U)
    (π : E →L[ℝ] ℂ) (hL : ∀ w, ‖fderiv ℝ F z w‖ ≤ 2 * ‖π (fderiv ℝ F z w)‖)
    {a : ℂ → Plane} {y : ℂ} (ha : ContDiffAt ℝ 2 a y) (hz' : a y = z)
    (hinv : (π ∘ F ∘ a) =ᶠ[𝓝 y] id) :
    let L := fun v ↦ (F (a v),chartRangeProjection F (a v))
    ContDiffAt ℝ 1 L y ∧ ∀ w : ℂ, ‖(fderiv ℝ L y w).1‖ ≤ 2 * ‖w‖ ∧
      ‖(fderiv ℝ L y w).2‖ ≤
        16 * Real.sqrt (chartSecondFundamentalSq F (Module.Basis.finTwoProd ℝ) z) * ‖w‖ := by
  subst z
  intro L
  have hfc : ContDiffAt ℝ 1 F (a y) := (hF.contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)
  have hac : ContDiffAt ℝ 1 a y := ha.of_le (by norm_num)
  have hpc : ContDiffAt ℝ 1 (chartRangeProjection F) (a y) :=
    ((contDiffOn_chartRangeProjection hU hF hImm).contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)
  have hfa := (hfc.differentiableAt one_ne_zero).hasFDerivAt.comp y
    (hac.differentiableAt one_ne_zero).hasFDerivAt
  have hpa := (hpc.differentiableAt one_ne_zero).hasFDerivAt.comp y
    (hac.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨(hfc.comp y hac).prodMk (hpc.comp y hac),?_⟩
  have hpi := (π.hasFDerivAt.comp y hfa).fderiv.symm.trans
    ((hinv.fderiv_eq (𝕜 := ℝ)).trans fderiv_id)
  rw [show fderiv ℝ L y = _ from (hfa.prodMk hpa).fderiv]
  intro w
  let u := fderiv ℝ a y w
  have he : π (fderiv ℝ F (a y) u) = w := DFunLike.congr_fun hpi w
  have hv := hL u
  rw [he] at hv
  refine ⟨hv,?_⟩
  change ‖fderiv ℝ (chartRangeProjection F) (a y) u‖ ≤ _
  refine (norm_fderiv_chartRangeProjection_apply_le hU hF hImm hz u).trans ?_
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  linarith only [norm_nonneg w]

/-- The lifted position and tangent projector on a regular projection
branch have a derivative controlled by the actual second fundamental
form. The chart and the inverse are constructed on the material manifold. -/
public theorem exists_projection_branch_with_curvature_control
    (S : ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) {m : M}
    (h : ‖(S.tangentPlane m).val - P.starProjection‖ ≤ 1/2) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    ∃ b : OpenPartialHomeomorph M ℂ, m ∈ b.source ∧ EqOn b p b.source ∧
      let L (v : ℂ) := (S.position (b.symm v),(S.tangentPlane (b.symm v)).val)
      ContDiffAt ℝ 1 L (p m) ∧
        ∀ w : ℂ, ‖(fderiv ℝ L (p m) w).1‖ ≤ 2 * ‖w‖ ∧
          ‖(fderiv ℝ L (p m) w).2‖ ≤ 16 * Real.sqrt (S.secondFundamentalSq m) * ‖w‖ := by
  intro p
  let π : E →L[ℝ] ℂ := e.toContinuousLinearEquiv.toContinuousLinearMap.comp P.orthogonalProjectionOnto
  obtain ⟨i,hm⟩ := S.cover m
  let F := S.position ∘ S.inverse i
  let z := S.charts i m
  let y := p m
  have hz := (S.charts i).map_source hm
  have hL (w : Plane) : ‖fderiv ℝ F z w‖ ≤ 2 * ‖π (fderiv ℝ F z w)‖ :=
    S.norm_le_two_mul_projection_of_close P e h hm w
  have hI : Injective (fderiv ℝ (π ∘ F) z) := by
    have hf : DifferentiableAt ℝ F z :=
      ((S.smooth i).contDiffAt ((S.charts i).open_target.mem_nhds hz)).differentiableAt (by norm_num)
    rw [(π.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
    intro u v huv
    change π (fderiv ℝ F z u) = π (fderiv ℝ F z v) at huv
    have hv := hL (u-v)
    rw [map_sub,map_sub,huv,sub_self,norm_zero,mul_zero] at hv
    exact S.injective_position_fderiv i hz (sub_eq_zero.mp
      (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))))
  obtain ⟨b,hb,hsrc,_,he,ha,_⟩ := S.exists_local_C2_projection_chart π Complex.finrank_real_complex
    isOpen_univ isOpen_univ (mem_univ m) (mem_univ _) hm hI
  refine ⟨b,hb,he,?_⟩
  intro L
  let a := S.charts i ∘ b.symm
  have hby : b m = y := he hb
  have hyt : y ∈ b.target := hby ▸ b.map_source hb
  have hyz : a y = z := by simp only [a,comp_apply,← hby,b.left_inv hb,z]
  have ha' : ContDiffAt ℝ 2 a y := ha.contDiffAt (b.open_target.mem_nhds hyt)
  have hw (v : ℂ) (hv : v ∈ b.target) : S.inverse i (a v) = b.symm v := by
    have hvi := (hsrc (b.map_target hv)).2
    exact (S.inverse_eq i ((S.charts i).map_source hvi)).trans ((S.charts i).left_inv hvi)
  have hinv : (π ∘ F ∘ a) =ᶠ[𝓝 y] id := by
    filter_upwards [b.open_target.eventually_mem hyt] with v hv
    change π (S.position (S.inverse i (a v))) = v
    rw [hw v hv]
    exact (he (b.map_target hv)).symm.trans (b.right_inv hv)
  have hl : L =ᶠ[𝓝 y] fun v ↦ (F (a v),chartRangeProjection F (a v)) := by
    filter_upwards [b.open_target.eventually_mem hyt] with v hv
    apply Prod.ext
    · exact congrArg S.position (hw v hv).symm
    · exact S.tangentPlane_val_eq_chart_range_starProjection (hsrc (b.map_target hv)).2
  obtain ⟨hr,hbnd⟩ := chart_control_projection_branch (S.charts i).open_target (h3 i)
    (fun _ hu ↦ S.injective_position_fderiv i hu) hz π hL ha' hyz hinv
  refine ⟨hr.congr_of_eventuallyEq hl,?_⟩
  rw [hl.fderiv_eq,S.secondFundamentalSq_eq_chart hm]
  exact hbnd

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
