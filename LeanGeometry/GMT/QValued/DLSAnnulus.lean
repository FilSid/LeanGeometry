module

public import LeanGeometry.GMT.QValued.DLSTraceBall
public import LeanGeometry.GMT.QValued.DLSRadialLebesgue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The annular Lipschitz domain for DLS Lemmas 2.15 and 4.12 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace Metric Set Filter Topology Module
open scoped NNReal RealInnerProductSpace

variable {n : ℕ}
local notation "H" => WithLp 2 (ℝ × Source n)
local notation "X" => Source (n+1)

private theorem exterior_frame {r : ℝ} (hr : 0 < r) {u : X} (hu : ‖u‖ = r) :
    ∃ A : H ≃ₗᵢ[ℝ] X, A.symm u = WithLp.toLp 2 (r,0) := by
  have hdim : finrank ℝ H = n+1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Source n)).finrank_eq,finrank_prod,
      finrank_self,finrank_euclideanSpace_fin,add_comm]
  let A : H ≃ₗᵢ[ℝ] X :=
    ((stdOrthonormalBasis ℝ H).reindex (finCongr hdim)).repr
  let v : H := WithLp.toLp 2 (r,0)
  have h : ‖A v‖ = ‖u‖ := by
    rw [A.norm_map,hu]
    simp only [v,WithLp.norm_toLp_fst,Real.norm_eq_abs,abs_of_pos hr]
  let R := (ℝ ∙ (A v - u))ᗮ.reflection
  refine ⟨A.trans R,?_⟩
  apply (A.trans R).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (Submodule.reflection_sub h).symm

private theorem exterior_graph {r : ℝ} (hr : 0 < r) (z : H) (hz : 0 < z.fst) :
    r < ‖z‖ ↔ Real.sqrt (r^2 - ‖z.snd‖^2) < z.fst := by
  rw [← sq_lt_sq₀ hr.le (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,
    sq_abs,Real.sqrt_lt' hz,sub_lt_iff_lt_add]

variable {a R : ℝ}

private theorem exterior_lipschitz (c : X) (ha : 0 < a) :
    IsDLSLipschitzDomain (⟨(closedBall c a)ᶜ,isClosed_closedBall.isOpen_compl⟩ : Opens X) := by
  intro y hy
  change y ∈ frontier (closedBall c a)ᶜ at hy
  rw [frontier_compl,frontier_closedBall c ha.ne',mem_sphere,dist_eq_norm] at hy
  obtain ⟨A,hA⟩ := exterior_frame ha hy
  let φ (z : Source n) := Real.sqrt (a^2 - ‖z‖^2)
  have hφ : ContDiffAt ℝ 1 φ 0 := by
    have hs : ContDiffAt ℝ 1 (fun z : Source n => a^2 - ‖z‖^2) 0 :=
      contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
    exact hs.sqrt (by simp [ha.ne'])
  obtain ⟨K,t,ht,hlip⟩ := hφ.exists_lipschitzOnWith
  let f (x : X) := A.symm (x - c)
  have hf : Continuous f := A.symm.continuous.comp (continuous_id.sub continuous_const)
  let s := {x | 0 < (f x).fst} ∩ (fun x => (f x).snd) ⁻¹' interior t
  refine ⟨s,c,A,φ,K,?_,?_,?_,?_⟩
  · exact (isOpen_lt continuous_const ((WithLp.continuous_fst 2 ℝ (Source n)).comp hf)).inter
      (isOpen_interior.preimage ((WithLp.continuous_snd 2 ℝ (Source n)).comp hf))
  · change 0 < (A.symm (y-c)).fst ∧ (A.symm (y-c)).snd ∈ interior t
    rw [hA]
    exact ⟨ha, mem_interior_iff_mem_nhds.mpr ht⟩
  · apply hlip.mono
    rintro _ ⟨x,hx,rfl⟩
    exact interior_subset hx.2
  · intro x hx
    change ¬dist x c ≤ a ↔ Real.sqrt (a^2 - ‖(f x).snd‖^2) < (f x).fst
    rw [not_le,dist_eq_norm,← exterior_graph ha (f x) hx.1,A.symm.norm_map]

/-- The open annulus of radii a and R about c. -/
@[expose] def dlsAnnulus (c : X) (a R : ℝ) : Opens X :=
  ⟨ball c R \ closedBall c a,isOpen_ball.sdiff isClosed_closedBall⟩

theorem dls_annulus_frontier_subset (c : X) (ha : 0 < a) (hR : a < R) :
    frontier (dlsAnnulus c a R : Set X) ⊆ sphere c R ∪ sphere c a := by
  intro y hy
  have he := frontier_inter_subset (ball c R) (closedBall c a)ᶜ hy
  rw [frontier_compl,frontier_closedBall c ha.ne',frontier_ball c (ha.trans hR).ne'] at he
  exact he.imp (fun h => h.1) (fun h => h.2)

theorem dls_annulus_lipschitz (c : X) (ha : 0 < a) (hR : a < R) :
    IsDLSLipschitzDomain (dlsAnnulus c a R) := by
  intro y hy
  rcases dls_annulus_frontier_subset c ha hR hy with h|h
  · have hb : y ∈ frontier (ball c R) := by rwa [frontier_ball c (ha.trans hR).ne']
    obtain ⟨s,z,A,φ,K,hs,hy',hφ,hb'⟩ := IsDLSLipschitzDomain.ball (n:=n) c R y hb
    have hmem : y ∉ closedBall c a := by rw [mem_closedBall,mem_sphere.mp h]; exact not_le.mpr hR
    refine ⟨s ∩ (closedBall c a)ᶜ,z,A,φ,K,hs.sdiff isClosed_closedBall,⟨hy',hmem⟩,
      hφ.mono (image_mono inter_subset_left),fun x hx => ?_⟩
    exact (and_iff_left hx.2).trans (hb' x hx.1)
  · have hb : y ∈ frontier (closedBall c a)ᶜ := by rwa [frontier_compl,frontier_closedBall c ha.ne']
    obtain ⟨s,z,A,φ,K,hs,hy',hφ,hb'⟩ := exterior_lipschitz c ha y hb
    refine ⟨s ∩ ball c R,z,A,φ,K,hs.inter isOpen_ball,
      ⟨hy',mem_ball.mpr ((mem_sphere.mp h).trans_lt hR)⟩,
      hφ.mono (image_mono inter_subset_left),fun x hx => ?_⟩
    exact (and_iff_right hx.2).trans (hb' x hx.1)

theorem dls_annulus_connected (hn : 2 ≤ n+1) (c : X) (ha : 0 < a) (hR : a < R) :
    IsConnected (dlsAnnulus c a R : Set X) := by
  let f : ℝ × X → X := fun z => c + z.1 • z.2
  have he : f '' (Ioo a R ×ˢ sphere (0:X) 1) = (dlsAnnulus c a R : Set X) := by
    ext y
    constructor
    · rintro ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩
      exact ((IsDLSShell.annulus c ha.le hR).polar (ha.trans ht.1) ⟨v,hv⟩).mpr ht
    intro hy
    exact ⟨(dist y c,(dlsDirection c y).val),
      ⟨⟨not_le.mp (mt mem_closedBall.mpr hy.2),mem_ball.mp hy.1⟩,(dlsDirection c y).2⟩,
      dls_center_add_direction c y⟩
  rw [← he]
  have hf : Continuous f := by unfold f; fun_prop
  have hdim : 1 < finrank ℝ X := by simp only [Source,finrank_euclideanSpace_fin]; omega
  exact ((isConnected_Ioo hR).prod
    (isConnected_sphere (one_lt_rank_of_one_lt_finrank hdim) 0 zero_le_one)).image f hf.continuousOn

end LeanGeometry.QValued
