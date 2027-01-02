module

public import LeanGeometry.Ilmanen1995.RegionDensity
public import LeanGeometry.Ilmanen1995.UniformAnnularMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Winding as the geometric density of a material end

Ilmanen (1995), Lemma 12. At each smaller radius a priori the integer
could change. Continuity of the area ratio keeps it in the same interval
between consecutive half-integers. The estimates with arbitrarily small
error then identify the density with the common absolute winding.
-/

namespace LeanGeometry.Ilmanen1995

open Set MeasureTheory Metric Filter Topology

private theorem unique_nearby_integer {R : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioc 0 R))
    (hnear : ∀ s ∈ Ioc 0 R, ∃ n : ℕ, |f s - n| < 1/2)
    {x y : ℝ} (hx : x ∈ Ioc 0 R) (hy : y ∈ Ioc 0 R)
    {m n : ℕ} (hm : |f x - m| < 1/2) (hn : |f y - n| < 1/2) : m = n := by
  have hle {a b : ℝ} (ha : a ∈ Ioc 0 R) (hb : b ∈ Ioc 0 R)
      {i j : ℕ} (hi : |f a - i| < 1/2) (hj : |f b - j| < 1/2) : j ≤ i := by
    by_contra! ht
    have hlt : (i : ℝ) + 1 ≤ j := by exact_mod_cast ht
    have hmid : (i : ℝ) + 1/2 ∈ Icc (f a) (f b) :=
      ⟨by linarith only [(abs_lt.mp hi).2],by linarith only [hlt,(abs_lt.mp hj).1]⟩
    obtain ⟨z,hz,he⟩ := isPreconnected_Ioc.intermediate_value ha hb hc hmid
    obtain ⟨k,hk⟩ := hnear z hz
    rcases le_or_gt k i with h | h
    · have hh : (k : ℝ) ≤ i := by exact_mod_cast h
      linarith only [hh,he,(abs_lt.mp hk).2]
    · have hh : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith only [hh,he,(abs_lt.mp hk).1]
  exact le_antisymm (hle hy hx hn hm) (hle hx hy hm hn)

namespace EmbeddedShrinkerChartAtlas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : EmbeddedShrinkerChartAtlas E) {U : Set A.manifold} {q : E} {r L C ε : ℝ}

/-- Common winding, quantitative area at every scale, and the limiting
density measured on the material component itself. -/
@[expose] public def HasAnnularDensityIndex (q : E) (r L C ε : ℝ) (U : Set A.manifold) : Prop :=
  ∃ κ : ℕ, 0 < κ ∧ (κ : ℝ) * Real.pi ≤ L ∧ A.regionMass U ≠ ⊤ ∧
    |(A.regionMass U).toReal - κ * Real.pi * (r / 2)^2| ≤ C * ε^2 * r^2 ∧
    Tendsto (A.regionDensityRatio U q) (𝓝[>] 0) (𝓝 (κ : ℝ)) ∧
    (∀ s ∈ Ioc 0 (r / 2),
      |(A.regionMeasure U (ball q s)).toReal - κ * Real.pi * s^2| ≤ C * ε^2 * (2*s)^2) ∧
    ∃ δ ∈ Icc 0 (C * ε^2), ∀ s ∈ Ioo 0 (r / 2),
      ∃ (γ : ℝ → A.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
        k.natAbs = κ ∧ HasSliceWinding A.immersion (U ∩ A.immersion ⁻¹' sphere q s) q
          (sliceProjection e) s (2 * Real.pi) δ γ k

/-- Forgetting the limiting and interior estimates. -/
public theorem HasAnnularDensityIndex.estimate {A : EmbeddedShrinkerChartAtlas E}
    {U : Set A.manifold} (h : A.HasAnnularDensityIndex q r L C ε U) :
    A.HasAnnularIndexEstimate q r L C ε U := by
  obtain ⟨κ,hκ,hL,hf,he,_,_,hw⟩ := h
  exact ⟨κ,hκ,hL,hf,he,hw⟩

private theorem ratio_error {s : ℝ} {κ : ℕ} (hs : 0 < s) (hC : 0 < C)
    (he : |(A.regionMeasure U (ball q s)).toReal - κ * Real.pi * s^2| ≤ C * ε^2 * (2*s)^2) :
    |A.regionDensityRatio U q s - κ| ≤ 4 * C * ε^2 := by
  have hp : 0 < Real.pi * s^2 := by positivity
  rw [regionDensityRatio,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,
    mul_comm (Real.pi * s^2) (κ : ℝ),← mul_assoc (κ : ℝ)]
  refine le_trans he ?_
  calc
    _ = 4 * C * ε^2 * (1 * s^2) := by ring
    _ ≤ _ := by gcongr; linarith only [Real.pi_gt_three]

private theorem inner_estimate {s : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hi : A.HasAnnularIndexEstimate q (2*s) L C ε (U ∩ A.immersion ⁻¹' ball q s)) :
    ∃ n : ℕ, |A.regionDensityRatio U q s - n| ≤ 4 * C * ε^2 ∧
      |(A.regionMeasure U (ball q s)).toReal - n * Real.pi * s^2| ≤ C * ε^2 * (2*s)^2 := by
  obtain ⟨n,_,_,_,he,_⟩ := hi
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),← A.regionMeasure_apply U measurableSet_ball] at he
  exact ⟨n,A.ratio_error hs hC he,he⟩

/-- Tracking a branch through nested admissible balls identifies its
limiting density with the common winding at the original scale. -/
public theorem annular_density_of_nested (hr : 0 < r) (hC : 0 < C)
    (hgap : 4 * C * ε^2 < 1/2)
    (hsub : U ⊆ A.immersion ⁻¹' ball q (r/2))
    (houter : A.HasAnnularIndexEstimate q r L C ε U)
    (hall : ∀ s ∈ Ioc 0 (r/2),
      A.HasAnnularIndexEstimate q (2*s) L C ε (U ∩ A.immersion ⁻¹' ball q s))
    (hshr : ∀ η > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ ε' : ℝ, 4 * C * ε'^2 < η ∧
      A.HasAnnularIndexEstimate q (2*s) L C ε' (U ∩ A.immersion ⁻¹' ball q s)) :
    A.HasAnnularDensityIndex q r L C ε U := by
  obtain ⟨κ,hκ,hL,hf,he,hw⟩ := houter
  have hc : ContinuousOn (A.regionDensityRatio U q) (Ioc 0 (r/2)) := by
    intro s hs
    refine (A.continuousAt_regionDensityRatio hs.1 hf ?_).continuousWithinAt
    rcases hs.2.eq_or_lt with h | h
    · subst s
      have h0 : U ∩ A.immersion ⁻¹' sphere q (r/2) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        exact (mem_ball.mp (hsub hz.1)).ne (mem_sphere.mp hz.2)
      rw [A.regionMeasure_apply _ isClosed_sphere.measurableSet,h0]
      simp [regionMass]
    · obtain ⟨_,_,ha⟩ := hw
      obtain ⟨_,_,_,_,_,hh⟩ := ha s ⟨hs.1,h⟩
      exact A.regionMeasure_sphere_zero hh
  have hnear (s : ℝ) (hs : s ∈ Ioc 0 (r/2)) :
      ∃ n : ℕ, |A.regionDensityRatio U q s - n| < 1/2 := by
    obtain ⟨n,hn,_⟩ := A.inner_estimate hs.1 hC (hall s hs)
    exact ⟨n,hn.trans_lt hgap⟩
  have hk : |A.regionDensityRatio U q (r/2) - κ| < 1/2 := by
    refine lt_of_le_of_lt (A.ratio_error (half_pos hr) hC ?_) hgap
    rwa [A.regionMeasure_apply _ measurableSet_ball,inter_eq_left.mpr hsub,show 2 * (r/2) = r by ring]
  have hu := fun {s : ℝ} (hs : s ∈ Ioc 0 (r/2)) {n : ℕ}
      (hn : |A.regionDensityRatio U q s - n| < 1/2) ↦
    unique_nearby_integer hc hnear hs (right_mem_Ioc.mpr (half_pos hr)) hn hk
  refine ⟨κ,hκ,hL,hf,he,?_,?_,hw⟩
  · refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    filter_upwards [Ioc_mem_nhdsGT (half_pos hr),hshr (min η (1/2)) (by positivity)]
      with s hs h
    obtain ⟨ε',hε',hi⟩ := h
    obtain ⟨n,hn,_⟩ := A.inner_estimate hs.1 hC hi
    have hn' := lt_min_iff.mp (hn.trans_lt hε')
    rw [Real.dist_eq,← hu hs hn'.2]
    exact hn'.1
  · intro s hs
    obtain ⟨n,hn,he'⟩ := A.inner_estimate hs.1 hC (hall s hs)
    rwa [hu hs (hn.trans_lt hgap)] at he'

end EmbeddedShrinkerChartAtlas
end LeanGeometry.Ilmanen1995
