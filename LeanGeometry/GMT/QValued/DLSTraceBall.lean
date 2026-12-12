module

public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Euclidean balls have Lipschitz boundary

A reflection sends the negative first coordinate to the radial direction
at a prescribed point of the sphere. In that frame the local graph is
the negative square root of the remaining squared radius.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace Metric Set Filter Topology Module
open scoped NNReal RealInnerProductSpace

variable {n : ℕ}
local notation "H" => WithLp 2 (ℝ × Source n)
local notation "X" => Source (n+1)

private theorem ball_frame {r : ℝ} (hr : 0 < r) {u : X} (hu : ‖u‖ = r) :
    ∃ A : H ≃ₗᵢ[ℝ] X, A.symm u = WithLp.toLp 2 (-r,0) := by
  have hdim : finrank ℝ H = n+1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Source n)).finrank_eq,finrank_prod,
      finrank_self,finrank_euclideanSpace_fin,add_comm]
  let A : H ≃ₗᵢ[ℝ] X :=
    ((stdOrthonormalBasis ℝ H).reindex (finCongr hdim)).repr
  let v : H := WithLp.toLp 2 (-r,0)
  have h : ‖A v‖ = ‖u‖ := by
    rw [A.norm_map,hu]
    simp only [v,WithLp.norm_toLp_fst,norm_neg,Real.norm_eq_abs,abs_of_pos hr]
  let R := (ℝ ∙ (A v - u))ᗮ.reflection
  refine ⟨A.trans R,?_⟩
  apply (A.trans R).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (Submodule.reflection_sub h).symm

private theorem ball_graph {r : ℝ} (hr : 0 < r) (z : H) (hz : z.fst < 0) :
    ‖z‖ < r ↔ -Real.sqrt (r^2 - ‖z.snd‖^2) < z.fst := by
  rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,
    sq_abs,neg_lt,Real.lt_sqrt (neg_nonneg.mpr hz.le),neg_sq,lt_sub_iff_add_lt]

/-- Every Euclidean open ball in positive dimension satisfies the
local graph condition, also for nonpositive radii when the ball is empty. -/
theorem IsDLSLipschitzDomain.ball (a : X) (r : ℝ) :
    IsDLSLipschitzDomain (⟨Metric.ball a r,Metric.isOpen_ball⟩ : Opens X) := by
  intro y hy
  change y ∈ frontier (Metric.ball a r) at hy
  by_cases hr : 0 < r
  · rw [frontier_ball a hr.ne', mem_sphere,dist_eq_norm] at hy
    obtain ⟨A,hA⟩ := ball_frame hr hy
    let φ (z : Source n) := -Real.sqrt (r^2 - ‖z‖^2)
    have hφ : ContDiffAt ℝ 1 φ 0 := by
      have hs : ContDiffAt ℝ 1 (fun z : Source n => r^2 - ‖z‖^2) 0 :=
        contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
      exact (hs.sqrt (by simp [hr.ne'])).neg
    obtain ⟨K,t,ht,hlip⟩ := hφ.exists_lipschitzOnWith
    let f (x : X) := A.symm (x - a)
    have hf : Continuous f := A.symm.continuous.comp (continuous_id.sub continuous_const)
    let s := {x | (f x).fst < 0} ∩ (fun x => (f x).snd) ⁻¹' interior t
    refine ⟨s,a,A,φ,K,?_,?_,?_,?_⟩
    · exact (isOpen_lt ((WithLp.continuous_fst 2 ℝ (Source n)).comp hf) continuous_const).inter
        (isOpen_interior.preimage ((WithLp.continuous_snd 2 ℝ (Source n)).comp hf))
    · change (A.symm (y-a)).fst < 0 ∧ (A.symm (y-a)).snd ∈ interior t
      rw [hA]
      exact ⟨neg_lt_zero.mpr hr, mem_interior_iff_mem_nhds.mpr ht⟩
    · apply hlip.mono
      rintro _ ⟨x,hx,rfl⟩
      exact interior_subset hx.2
    · intro x hx
      change dist x a < r ↔ -Real.sqrt (r^2 - ‖(f x).snd‖^2) < (f x).fst
      rw [dist_eq_norm,← ball_graph hr (f x) hx.1,A.symm.norm_map]
  · rw [Metric.ball_eq_empty.mpr (le_of_not_gt hr),frontier_empty] at hy
    exact hy.elim

end LeanGeometry.QValued
