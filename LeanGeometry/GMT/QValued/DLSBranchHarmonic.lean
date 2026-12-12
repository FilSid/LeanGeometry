module

public import LeanGeometry.GMT.QValued.DLSComplexTrace
public import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-! # Homogeneous harmonic functions in the plane

For the unwrapped branches of De Lellis–Spadaro Proposition 5.1, only
harmonicity on a neighborhood of the origin is needed. Factor a holomorphic
function with the required real part at the origin. Homogeneity forces the
vanishing order to be the prescribed exponent, then determines the function
everywhere from the leading coefficient.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace InnerProductSpace
open scoped Topology

local notation "𝔻" => (ball (0:ℂ) 1)
variable {α : ℝ} {n : ℕ}

private theorem branch_rpow_zero (hα : 0 < α) :
    Tendsto (fun t : ℝ => t ^ α) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).continuousWithinAt
    (s:=Ioi 0)
  simpa [ContinuousWithinAt,Real.zero_rpow hα.ne'] using h

private theorem branch_ray_zero (z : ℂ) :
    Tendsto (fun t : ℝ => t • z) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using ht.smul_const z

private theorem harmonic_order {u : ℂ → ℝ} (hu : HarmonicOnNhd u 𝔻)
    (hz : u 0 = 0) (hs : ∀ z : ℂ, ∀ t : ℝ, 0 < t → u (t • z) = t ^ α * u z)
    (hne : ∃ z, u z ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ α = k ∧ ∃ a : ℂ, ∀ z : ℂ, u z = (z^k * a).re := by
  obtain ⟨F,hF,hre⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have h0 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  let G := fun z => F z - F 0
  have hG : AnalyticAt ℂ G 0 := (hF 0 h0).sub analyticAt_const
  have he : ∀ᶠ z in 𝓝 (0:ℂ), (G z).re = u z := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z h
    rw [show G z = F z - F 0 from rfl,Complex.sub_re,
      show (F z).re = u z from hre h,show (F 0).re = u 0 from hre h0,hz,sub_zero]
  obtain ⟨w,hw⟩ := hne
  have hn : ¬ ∀ᶠ z in 𝓝 (0:ℂ), G z = 0 := by
    intro h
    obtain ⟨t,ht,h₁,h₂⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      ((branch_ray_zero w).eventually (h.and he))).exists
    have hp : 0 < t := ht
    rw [h₁,Complex.zero_re,hs w t hp] at h₂
    exact (mul_ne_zero (Real.rpow_pos_of_pos hp α).ne' hw) h₂.symm
  obtain ⟨k,g,hg,hg0,hg'⟩ := hG.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hk : 0 < k := by
    by_contra! h
    have he0 : G 0 = (0 - (0:ℂ)) ^ k • g 0 := hg'.self_of_nhds
    simp [G,Nat.eq_zero_of_le_zero h] at he0
    exact hg0 he0.symm
  let p (z : ℂ) (t : ℝ) := (z^k * g (t • z)).re
  have hp (z : ℂ) : Tendsto (p z) (𝓝[>] 0) (𝓝 ((z^k * g 0).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.mul
      (hg.continuousAt.tendsto.comp (branch_ray_zero z)))
  have hEq (z : ℂ) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ^ α * u z = t ^ k * p z t := by
    filter_upwards [self_mem_nhdsWithin,(branch_ray_zero z).eventually he,
      (branch_ray_zero z).eventually hg'] with t ht he' hg''
    change 0 < t at ht
    rw [← hs z t ht,← he',hg'',sub_zero,smul_eq_mul,Complex.real_smul,mul_pow,
      ← Complex.ofReal_pow,mul_assoc,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  have hα : α = k := by
    rcases lt_trichotomy α (k:ℝ) with h|h|h
    · have ht : Tendsto (fun _ : ℝ => u w) (𝓝[>] 0) (𝓝 0) := by
        have hl := (branch_rpow_zero (sub_pos.mpr h)).mul (hp w)
        rw [zero_mul] at hl
        refine hl.congr' ?_
        filter_upwards [self_mem_nhdsWithin,hEq w] with t ht he'
        rw [Real.rpow_sub ht,Real.rpow_natCast,div_mul_eq_mul_div,← he',
          mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht α).ne']
      exact (hw (tendsto_nhds_unique tendsto_const_nhds ht)).elim
    · exact h
    · obtain ⟨z,hz'⟩ := IsAlgClosed.exists_pow_nat_eq (g 0)⁻¹ hk
      have ht : Tendsto (p z) (𝓝[>] 0) (𝓝 0) := by
        have hl := (branch_rpow_zero (sub_pos.mpr h)).mul_const (u z)
        rw [zero_mul] at hl
        refine hl.congr' ?_
        filter_upwards [self_mem_nhdsWithin,hEq z] with t ht he'
        rw [Real.rpow_sub ht,Real.rpow_natCast,div_mul_eq_mul_div,he',
          mul_div_cancel_left₀ _ (pow_ne_zero _ (show 0 < t from ht).ne')]
      have he' := tendsto_nhds_unique (hp z) ht
      simp [hz',hg0] at he'
  refine ⟨k,hk,hα,g 0,fun z => ?_⟩
  refine tendsto_nhds_unique (f:=fun _ : ℝ => u z) tendsto_const_nhds
    ((hp z).congr' ?_)
  filter_upwards [self_mem_nhdsWithin,hEq z] with t ht he'
  rw [hα,Real.rpow_natCast] at he'
  exact (mul_left_cancel₀ (pow_ne_zero _ (show 0 < t from ht).ne') he').symm


/-- Every nontrivial homogeneous harmonic branch through zero is the
real-linear image of a complex monomial of strictly positive integral degree. -/
theorem dls_homogeneous_harmonic_branch {u : ℂ → Source n}
    (hu : HarmonicOnNhd u 𝔻) (hz : u 0 = 0)
    (hs : ∀ z : ℂ, ∀ t : ℝ, 0 < t → u (t • z) = t ^ α • u z)
    (hne : ∃ z, u z ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ α = k ∧ ∃ L : ℂ →L[ℝ] Source n, L ≠ 0 ∧ ∀ z : ℂ, u z = L (z^k) := by
  have hc (i : Fin n) (hn : ∃ z, u z i ≠ 0) :
      ∃ k : ℕ, 0 < k ∧ α = k ∧ ∃ a : ℂ, ∀ z : ℂ, u z i = (z^k * a).re := by
    let e : Source n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    apply harmonic_order (u:=e ∘ u) (hu.comp_CLM e) _ _ hn
    · simp [hz]
    · intro z t ht
      simp only [Function.comp_apply,hs z t ht,map_smul,smul_eq_mul]
  obtain ⟨z,hz'⟩ := hne
  obtain ⟨i,hi⟩ : ∃ i, u z i ≠ 0 := by
    by_contra! h
    exact hz' (by ext i; exact h i)
  obtain ⟨k,hk,hα,_⟩ := hc i ⟨z,hi⟩
  have hall (j : Fin n) : ∃ a : ℂ, ∀ w : ℂ, u w j = (w^k * a).re := by
    by_cases h : ∃ w, u w j ≠ 0
    · obtain ⟨l,_,hl,ha⟩ := hc j h
      have he : k = l := by exact_mod_cast hα.symm.trans hl
      rwa [he]
    · push Not at h
      exact ⟨0,fun w => by simp [h w]⟩
  choose a ha using hall
  let L : ℂ →ₗ[ℝ] Source n :=
    { toFun := fun w => WithLp.toLp 2 (fun j => (w * a j).re)
      map_add' := by
        intro p q
        ext j
        exact congrArg Complex.re (add_mul p q (a j))
      map_smul' := by
        intro r p
        ext j
        change ((r • p) * a j).re = r * (p * a j).re
        rw [smul_mul_assoc]
        simp }
  have he (w : ℂ) : u w = L.toContinuousLinearMap (w^k) := by
    ext j
    exact ha j w
  refine ⟨k,hk,hα,L.toContinuousLinearMap,?_,he⟩
  intro h
  exact hz' (by rw [he,h]; rfl)

/-- Pull back a harmonic map on the standard Euclidean plane along
the complex linear isometry. -/
theorem dls_harmonic_plane {u : Source 2 → Source n}
    (hu : HarmonicOnNhd u (ball (0:Source 2) 1)) :
    HarmonicOnNhd (u ∘ dlsPlane) 𝔻 := by
  have h := (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff dlsPlane).mpr hu
  intro z hz
  apply h
  simpa only [mem_preimage,mem_ball,dist_zero_right,dlsPlane.norm_map] using hz

end LeanGeometry.QValued
