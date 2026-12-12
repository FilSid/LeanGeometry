module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Poincaré estimates modulo a one-dimensional kernel

The compact part of a graph norm gives strong convergence on any normalized
sequence with gradients tending to zero. Remove the kernel by a bounded
linear functional, without any reflexivity hypothesis at the endpoint p = 1.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Filter Metric Set
open scoped Topology

variable {H F G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem graph_norm_coercive (A : H →L[ℝ] F) (L : H →L[ℝ] G) (g : H →L[ℝ] ℝ)
    (hc : IsCompactOperator A) (hn : ∀ w, ‖w‖ ≤ ‖A w‖ + ‖L w‖)
    (hk : ∀ w, g w = 0 → L w = 0 → w = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, g w = 0 → ‖w‖ ≤ C * ‖L w‖ := by
  by_contra! h
  have hseq (k : ℕ) : ∃ u : H, g u = 0 ∧ ‖u‖ = 1 ∧ ‖L u‖ < 1 / ((k : ℝ) + 1) := by
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    obtain ⟨v,hv,he⟩ := h _ hpos.le
    have hv' : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) he
    refine ⟨‖v‖⁻¹ • v,by rw [map_smul,hv,smul_zero],?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv'.ne']
    · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,
        div_lt_div_iff₀ hv' hpos,mul_comm,one_mul]
      exact he
  choose u hgu hu hLu using hseq
  obtain ⟨v,_,φ,hφ,hv⟩ := (hc.isCompact_closure_image_closedBall 1).tendsto_subseq
    (x := fun k => A (u k)) (fun k => subset_closure ⟨u k,
      mem_closedBall_zero_iff.mpr (hu k).le,rfl⟩)
  have hL : Tendsto (fun k => L (u k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (hLu k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := hL.comp hφ.tendsto_atTop
  have hcu : CauchySeq (u ∘ φ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨a,ha⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq (ε/2) (half_pos hε)
    obtain ⟨b,hb⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε/2) (half_pos hε)
    refine ⟨max a b,fun i hi j hj => ?_⟩
    have hi' := hn (u (φ i) - u (φ j))
    rw [map_sub,map_sub,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm] at hi'
    refine hi'.trans_lt ?_
    exact (add_lt_add (ha i (le_of_max_le_left hi) j (le_of_max_le_left hj))
      (hb i (le_of_max_le_right hi) j (le_of_max_le_right hj))).trans_eq (add_halves _)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hcu
  have hgw : g w = 0 := tendsto_nhds_unique ((g.continuous.tendsto _).comp hw)
    (by simpa only [Function.comp_def,hgu] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have hw' := hk w hgw (tendsto_nhds_unique ((L.continuous.tendsto _).comp hw) hl)
  have h1 : ‖w‖ = 1 := tendsto_nhds_unique hw.norm
    (by simpa only [Function.comp_def,hu] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  simp [hw'] at h1

/-- A compact embedding and a one-dimensional gradient kernel yield a uniform
estimate for the whole graph norm of a suitable translate. -/
theorem dls_poincare_modulo_line (A : H →L[ℝ] F) (L : H →L[ℝ] G) (e : H)
    (hc : IsCompactOperator A) (hn : ∀ w, ‖w‖ ≤ ‖A w‖ + ‖L w‖) (he : L e = 0)
    (hk : ∀ w, L w = 0 → ∃ c : ℝ, w = c • e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ∃ c : ℝ, ‖w - c • e‖ ≤ C * ‖L w‖ := by
  by_cases hz : e = 0
  · subst e
    obtain ⟨C,hC,h⟩ := graph_norm_coercive A L 0 hc hn (by
      intro w _ hL
      obtain ⟨c,rfl⟩ := hk w hL
      rw [smul_zero])
    exact ⟨C,hC,fun w => ⟨0,by simpa using h w rfl⟩⟩
  obtain ⟨g,_,hg⟩ := exists_dual_vector'' ℝ e
  have hge : g e = ‖e‖ := by simpa using hg
  have hker : ∀ w, g w = 0 → L w = 0 → w = 0 := by
    intro w hw hL
    obtain ⟨c,rfl⟩ := hk w hL
    rw [map_smul,hge,smul_eq_mul] at hw
    rcases mul_eq_zero.mp hw with h | h
    · rw [h,zero_smul]
    · rw [norm_eq_zero.mp h,smul_zero]
  obtain ⟨C,hC,h⟩ := graph_norm_coercive A L g hc hn hker
  refine ⟨C,hC,fun w => ?_⟩
  have hz' : g e ≠ 0 := hge.symm ▸ norm_ne_zero_iff.mpr hz
  refine ⟨g w / g e,?_⟩
  have h' := h (w - (g w / g e) • e)
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hz',sub_self])
  rwa [map_sub,map_smul,he,smul_zero,sub_zero] at h'

end LeanGeometry.QValued
