module

import LeanGeometry.Geometry.Kahler.LogDivisorCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Util.AssertNoSorry

/-! # The geometric cutoffs of Xu–Zhang, Lemma 4.1 -/

open LeanGeometry.Kahler Filter Set
open scoped ContDiff Manifold Topology

example :
    ContDiff ℝ ∞ singularCutoffProfile ∧ ConvexOn ℝ univ singularCutoffProfile ∧
    Monotone singularCutoffProfile ∧ (∀ t ≤ 0, singularCutoffProfile t = 0) ∧
    singularCutoffProfile 1 = 1 ∧
    ∀ t ≤ 1, deriv singularCutoffProfile t ∈ Icc 0 (deriv singularCutoffProfile 1) ∧
      0 ≤ deriv (deriv singularCutoffProfile) t :=
  ⟨contDiff_singularCutoffProfile, convexOn_singularCutoffProfile, monotone_singularCutoffProfile,
    fun _ ht ↦ singularCutoffProfile_eq_zero ht, singularCutoffProfile_one, fun _ ht ↦
    ⟨⟨monotone_singularCutoffProfile.deriv_nonneg, monotone_deriv_singularCutoffProfile ht⟩,
      monotone_deriv_singularCutoffProfile.deriv_nonneg⟩⟩

variable {n : ℕ} {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace R] [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) R]
    [LocallyCompactSpace Y] [T2Space Y] {q : X → Y} {i : R → Y} {b : R → X}
    {K D : Set Y} {u : X → ℝ}

local notation "I" => 𝓘(ℝ, Fin n → ℂ)

-- From one local squared norm obtain a common scale and the actual
-- cutoffs on the regular locus. The open set of vanishing can vary with k.
example (hq : IsProperMap q) (hK : IsCompact K) (hD : IsOpen D) (hKD : K ⊆ D)
    (hb : ContMDiffOn I I ∞ b (i ⁻¹' D)) (hqb : ∀ r ∈ i ⁻¹' D, q (b r) = i r)
    (hc : ContinuousOn u (q ⁻¹' D)) (hn : ∀ x ∈ q ⁻¹' D, 0 ≤ u x)
    (hz : ∀ x ∈ q ⁻¹' D, u x = 0 ↔ q x ∉ range i)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (q ⁻¹' (D ∩ range i))) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ D ∧ IsCompact (closure U) ∧
      ∃ c : ℝ, 0 < c ∧
      let v := fun x ↦ u x / c
      let χ := fun k ↦ logDivisorCutoff v k ∘ b
      (∀ᶠ x in 𝓝ˢ (q ⁻¹' closure U), q x ∈ range i → 0 < v x ∧ Real.log (v x) ≤ 0) ∧
      (∀ k, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (logDivisorCutoff v k) (q ⁻¹' U)) ∧
      (∀ k, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (χ k) (i ⁻¹' U)) ∧
      (∀ k r, r ∈ i ⁻¹' U → χ k r ∈ Icc (0 : ℝ) 1 ∧
        χ k r = singularCutoffProfile (1 + Real.log (v (b r)) / (k + 1 : ℝ))) ∧
      (∀ k, ∃ W, IsOpen W ∧ U \ range i ⊆ W ∧ W ⊆ U ∧ EqOn (χ k) (fun _ ↦ 0) (i ⁻¹' W)) ∧
      TendstoLocallyUniformlyOn χ (fun _ ↦ 1) atTop (i ⁻¹' U) ∧
      ∀ L ⊆ i ⁻¹' U, IsCompact L → TendstoUniformlyOn χ (fun _ ↦ 1) atTop L := by
  obtain ⟨U, hU, hKU, hUD, hcl, c, hcp, hv, hs, hm, hw, _, hbχ, hlim⟩ :=
    exists_logDivisorCutoff_of_properMap hq hK hD hKD hb hqb hc hn hz hu
  have hsub : U ⊆ D := subset_closure.trans hUD
  refine ⟨U, hU, hKU, hUD, hcl, c, hcp, ?_, hs, hbχ, ?_, ?_, hlim, ?_⟩
  · have hmem := (hD.preimage hq.continuous).mem_nhdsSet.mpr (preimage_mono hUD (f := q))
    filter_upwards [hmem, hv] with x hx hx'
    intro hreg
    have hp := div_pos (lt_of_le_of_ne (hn x hx) (fun h ↦ (hz x hx).mp h.symm hreg)) hcp
    exact ⟨hp, Real.log_nonpos hp.le hx'⟩
  · intro k r hr
    have he := hqb r (hsub hr)
    have hrU : q (b r) ∈ U := he.symm ▸ hr
    have hnz : u (b r) ≠ 0 := fun h ↦ (hz _ (hsub hrU)).mp h ⟨r, he.symm⟩
    exact ⟨hm k (b r) hrU, logDivisorCutoff_of_pos k
      (div_pos (lt_of_le_of_ne (hn _ (hsub hrU)) hnz.symm) hcp)⟩
  · intro k
    obtain ⟨W, hW, hsw, hwu, he⟩ := hw k
    refine ⟨W, hW, hsw, hwu, fun r hr ↦ he (show q (b r) ∈ W from ?_)⟩
    rwa [hqb r (hsub (hwu hr))]
  · exact fun L hL hLc ↦ (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hLc).mp
      (hlim.mono hL)

assert_no_sorry LeanGeometry.Kahler.singularCutoffProfile
assert_no_sorry LeanGeometry.Kahler.singularCutoffProfile_eq_zero
assert_no_sorry LeanGeometry.Kahler.singularCutoffProfile_one
assert_no_sorry LeanGeometry.Kahler.contDiff_singularCutoffProfile
assert_no_sorry LeanGeometry.Kahler.monotone_singularCutoffProfile
assert_no_sorry LeanGeometry.Kahler.monotone_deriv_singularCutoffProfile
assert_no_sorry LeanGeometry.Kahler.convexOn_singularCutoffProfile
assert_no_sorry LeanGeometry.Kahler.logDivisorCutoff
assert_no_sorry LeanGeometry.Kahler.logDivisorCutoff_of_pos
assert_no_sorry LeanGeometry.Kahler.logDivisorCutoff_mem_Icc
assert_no_sorry LeanGeometry.Kahler.logDivisorCutoff_eventuallyEq_zero
assert_no_sorry LeanGeometry.Kahler.tendstoLocallyUniformlyOn_logDivisorCutoff
assert_no_sorry LeanGeometry.Kahler.contMDiffOn_logDivisorCutoff
assert_no_sorry LeanGeometry.Kahler.exists_open_logDivisorCutoff_eq_zero
assert_no_sorry LeanGeometry.Kahler.exists_logDivisorCutoff_of_properMap
