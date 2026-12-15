module

public import LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local Hölder estimates used for chart coefficients -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} {f : X → F} {g : X → G} {p : X}

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem LocalHolder.continuousAt (hf : LocalHolder f p a) (ha : 0 < a) :
    ContinuousAt f p := by
  obtain ⟨C,U,hU,h⟩ := hf
  exact (h.continuousOn (Real.toNNReal_pos.mpr ha)).continuousAt hU

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem LocalHolder.congr (hf : LocalHolder f p a) {g : X → F}
    (he : g =ᶠ[𝓝 p] f) : LocalHolder g p a := by
  obtain ⟨C,U,hU,h⟩ := hf
  refine ⟨C,_,inter_mem hU he,?_⟩
  intro x hx y hy
  rw [show g x = f x from hx.2,show g y = f y from hy.2]
  exact h x hx.1 y hy.1

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem LocalHolder.decrease (hf : LocalHolder f p a) (hb : 0 < b) (hba : b ≤ a) :
    LocalHolder f p b := by
  obtain ⟨C,hC,h⟩ := (localHolder_iff (hb.le.trans hba)).mp hf
  refine (localHolder_iff hb.le).mpr ⟨C,hC,?_⟩
  have hn : ∀ᶠ z : X × X in 𝓝 (p,p), ‖z.1-z.2‖ ≤ 1 :=
    (continuous_fst.sub continuous_snd).norm.continuousAt.eventually
      (ge_mem_nhds (by simp))
  filter_upwards [h,hn] with z hz hz'
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rcases (norm_nonneg (z.1-z.2)).eq_or_lt with he|hp
  · rw [← he,Real.zero_rpow hb.ne',Real.zero_rpow (hb.trans_le hba).ne']
  exact Real.rpow_le_rpow_of_exponent_ge hp hz' hba

private theorem localHolder_of_c1 (hf : ContDiffAt ℝ 1 f p) (ha : 0 < a) (ha' : a ≤ 1) :
    LocalHolder f p a := by
  obtain ⟨C,U,hU,h⟩ := hf.exists_lipschitzOnWith
  refine LocalHolder.decrease (a := 1) ⟨C,U,hU,?_⟩ ha ha'
  simpa using (holderOnWith_one.mpr h)

omit [NormedSpace ℝ X] in
private theorem LocalHolder.comp (hf : LocalHolder f p a) (ha : 0 < a)
    {Φ : F → G} (hg : ContDiffAt ℝ 1 Φ (f p)) : LocalHolder (Φ ∘ f) p a := by
  obtain ⟨C,hC,h⟩ := (localHolder_iff ha.le).mp hf
  obtain ⟨D,U,hU,hD⟩ := hg.exists_lipschitzOnWith
  have hu := (hf.continuousAt ha).preimage_mem_nhds hU
  refine (localHolder_iff ha.le).mpr ⟨(D:ℝ)*C+1,by positivity,?_⟩
  rw [nhds_prod_eq] at h ⊢
  filter_upwards [h,prod_mem_prod hu hu] with z hz hz'
  have hh := hD.dist_le_mul _ hz'.1 _ hz'.2
  rw [dist_eq_norm,dist_eq_norm] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left hz D.coe_nonneg)).trans (by
    rw [← mul_assoc]; gcongr; linarith)

omit [NormedSpace ℝ X] [NormedSpace ℝ F] [NormedSpace ℝ G] in
private theorem LocalHolder.pair (hf : LocalHolder f p a) (hg : LocalHolder g p a)
    (ha : 0 < a) : LocalHolder (fun x ↦ (f x,g x)) p a := by
  obtain ⟨C,hC,h⟩ := (localHolder_iff ha.le).mp hf
  obtain ⟨D,hD,h'⟩ := (localHolder_iff ha.le).mp hg
  refine (localHolder_iff ha.le).mpr ⟨max C D,by positivity,?_⟩
  filter_upwards [h,h'] with z hz hz'
  rw [Prod.norm_def]
  exact max_le (hz.trans (by gcongr; exact le_max_left _ _))
    (hz'.trans (by gcongr; exact le_max_right _ _))

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem LocalHolder.balls (hf : LocalHolder f p a) (ha : 0 < a) :
    ∃ C > 0, ∃ R > (0:ℝ), ∀ᶠ x in 𝓝 p, ∀ r ∈ Ioc (0:ℝ) R,
      ∀ z ∈ Metric.closedBall x r, ‖f z-f x‖ ≤ C*r^a := by
  obtain ⟨C,hC,h⟩ := (localHolder_iff ha.le).mp hf
  obtain ⟨s,hs,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨C,hC,s/2,by positivity,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p (half_pos hs)] with x hx
  intro r hr z hz
  have hh : (z,x) ∈ Metric.closedBall (p,p) s := by
    rw [Metric.mem_closedBall] at hx hz ⊢
    rw [Prod.dist_eq]
    exact max_le (by dsimp; linarith [dist_triangle z x p,hr.2]) (by dsimp; linarith)
  refine (hb hh).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ ha.le) hC.le)
  exact (dist_eq_norm z x) ▸ Metric.mem_closedBall.mp hz

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem LocalHolder.pointwise {U : Set X} (hf : ∀ x ∈ U, LocalHolder f x a)
    (ha : 0 < a) : ContinuousOn f U :=
  fun x hx ↦ ((hf x hx).continuousAt ha).continuousWithinAt

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
