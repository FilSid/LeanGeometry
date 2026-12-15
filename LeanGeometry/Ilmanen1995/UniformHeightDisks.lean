module

public import LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.ScalarHeightIteration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A common neighborhood for all the scalar height estimates -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

namespace SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
  {θ : E → ℝ} {x : E}

omit [IsFiniteMeasureOnCompacts W] in
private theorem central_density
    (hθ : HasIntegralPlaneTangents W θ) (hx : x ∈ (surfaceVarifoldMass W).support) :
    Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball x s)/s^2)
      (𝓝[>] 0) (𝓝 (Real.pi*θ x)) := by
  apply ((hθ x hx).2.1.const_mul Real.pi).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  field_simp

private theorem uniform_disks
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ c H R : ℝ, 0 < H ∧ 0 < R ∧
      ∀ y ∈ (surfaceVarifoldMass W).support, y ∈ Metric.ball x R → Disk W c δ H y R := by
  let μ := surfaceVarifoldMass W
  obtain ⟨n,hn,he⟩ := (hθ x hx).1
  have ht : 0 < θ x := he.symm ▸ Nat.cast_pos.mpr hn
  let c := Real.pi*θ x/3
  have hc : 0 < c := by unfold c; positivity
  have h1 : θ x < (3+δ)*c / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    unfold c
    linarith only [mul_pos hd (mul_pos Real.pi_pos ht)]
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp (h.eventually_ratio_lt (hθ x hx).2.1 h1)
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hmin)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hV
  let R := min a (min 1 (b/2))
  have hr : 0 < R := lt_min ha (lt_min zero_lt_one (half_pos hb))
  have hr' : R ≤ a := min_le_left ..
  have hr1 : R ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hrb : R < b := ((min_le_right ..).trans (min_le_right ..)).trans_lt (half_lt_self hb)
  refine ⟨c,‖x‖+2,R,by positivity,hr,?_⟩
  intro y hy hy'
  obtain ⟨hu,hm⟩ := ha' (Metric.ball_subset_ball hr' hy')
  have hm' : θ x ≤ θ y := hm hy
  refine ⟨hy,hr,hc,⟨hd.le,hd'⟩,?_,⟨_,?_,central_density hθ hy⟩,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm] at hy'
    linarith [norm_sub_norm_le y x]
  · unfold c
    linarith only [mul_le_mul_of_nonneg_left hm' Real.pi_pos.le]
  · intro s hs
    have hh : μ.real (Metric.ball y s)/(Real.pi*s^2) < (3+δ)*c/Real.pi :=
      hUV (a := (y,s)) ⟨hu,hb' ⟨hs.1,hs.2.trans_lt hrb⟩⟩
    have hp := hs.1
    field_simp at hh
    exact hh.le.trans_eq (by ring)

end SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
  {θ : E → ℝ} {x : E}

/-- At a relative minimum the integer density is locally constant on
the support, with no regularity hypothesis on its off-support values. -/
public theorem IsWeakStaticSurfaceShrinker.eventually_constant_of_local_min
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y) :
    ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ y = θ x := by
  obtain ⟨n,_,hn⟩ := (hθ x hx).1
  have hb : θ x < θ x + 1/2 := by linarith
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp (h.eventually_ratio_lt (hθ x hx).2.1 hb)
  filter_upwards [hU,hmin] with y hy hy'
  intro hys
  refine le_antisymm ?_ (hy' hys)
  have hle : θ y ≤ θ x+1/2 := by
    refine le_of_tendsto (hθ y hys).2.1 ?_
    filter_upwards [hV] with s hs
    exact (hUV (a := (y,s)) ⟨hy,hs⟩).le
  obtain ⟨m,_,hm⟩ := (hθ y hys).1
  rw [hm,hn] at hle ⊢
  exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast (show (m:ℝ)<n+1 from by linarith))

end LeanGeometry.Ilmanen1995
