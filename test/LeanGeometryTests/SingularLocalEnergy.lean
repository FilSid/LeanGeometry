module

import LeanGeometry.Bridges.Kahler.SingularLocalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Local energy on an arbitrary ambient compact in the singular argument -/

open LeanGeometry.Kahler KAWA Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

example (hw : IsPositiveForm w)
    (f v γ : FunR) (hγ : HasCompactSupport γ)
    {C : ℝ} (hv : ∀ x, γ x ≠ 0 → |v x| ≤ C ∧ |hw.driftLaplacian f v x| ≤ C) :
    (∫ x, γ x ^ 2 * hw.gradientSq v x ∂(hw.weightedVolume f)) ≤
      4 * C ^ 2 * ∫ x, γ x ^ 2 + hw.gradientSq γ x ∂(hw.weightedVolume f) :=
  hw.integral_sq_mul_gradientSq_le_of_drift f v γ hγ hv

example (hw : IsPositiveForm w)
    (f v η : FunR) (χ : ℕ → FunR) (hm : IsFiniteMeasure (hw.weightedVolume f))
    {K L : Set X} (hK : @MeasurableSet X (borel X) K) (hL : @MeasurableSet X (borel X) L)
    (hs : tsupport η ⊆ L) (hη : ∀ x ∈ L, η x ∈ Icc (0 : ℝ) 1) (hηK : ∀ x ∈ K, η x = 1)
    (hW : Integrable (hw.gradientSq η) (hw.weightedVolume f))
    (hc : ∀ j, HasCompactSupport (η * χ j : FunR))
    (hχ : ∀ j x, x ∈ L → χ j x ∈ Icc (0 : ℝ) 1)
    (hl : ∀ x ∈ K, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hB : ∀ j, IntegrableOn (hw.gradientSq (χ j)) L (hw.weightedVolume f))
    (h0 : Tendsto (fun j ↦ ∫ x in L, hw.gradientSq (χ j) x ∂(hw.weightedVolume f))
      atTop (𝓝 0))
    {C : ℝ} (hv : ∀ x ∈ L, |v x| ≤ C ∧ |hw.driftLaplacian f v x| ≤ C) :
    IntegrableOn (hw.gradientSq v) K (hw.weightedVolume f) :=
  hw.integrableOn_gradientSq_of_singular_cutoffs f v η χ hm hK hL hs hη hηK hW hc hχ hl hB h0 hv

variable {Y : Type*} [TopologicalSpace Y] {ι : X → Y} {K L : Set Y} {U : Set X}

example
    (hι : Topology.IsInducing ι) (hL : IsCompact L) (hU : IsOpen U) (hLU : ι ⁻¹' L ⊆ U)
    (χ : X → ℝ) (hd : ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ χ U)
    (hz : ∀ y ∈ L, y ∉ range ι → ∀ᶠ z in 𝓝 y, ∀ x, ι x = z → χ x = 0) :
    ∃ γ : FunR, HasCompactSupport γ ∧ ∀ x ∈ ι ⁻¹' L, ⇑γ =ᶠ[𝓝 x] χ :=
  exists_compact_smooth_representative_of_vanishing hι hL hU hLU χ hd hz

example [T2Space Y]
    (hw : IsPositiveForm w) (f v η : FunR) (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hι : Topology.IsInducing ι) (hK : IsCompact K) (hL : IsCompact L)
    (hs : tsupport η ⊆ ι ⁻¹' L) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hηK : ∀ x ∈ ι ⁻¹' K, η x = 1)
    (hW : Integrable (hw.gradientSq η) (hw.weightedVolume f))
    (hv : ∀ y ∈ L, ∃ C, ∀ᶠ z in 𝓝 y, ∀ x, ι x = z →
      |v x| ≤ C ∧ |hw.driftLaplacian f v x| ≤ C)
    (hU : IsOpen U) (hLU : ι ⁻¹' L ⊆ U) (χ : ℕ → X → ℝ)
    (hd : ∀ j, ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ (χ j) U)
    (hz : ∀ j y, y ∈ L → y ∉ range ι → ∀ᶠ z in 𝓝 y, ∀ x, ι x = z → χ j x = 0)
    (hχ : ∀ j x, x ∈ U → χ j x ∈ Icc (0 : ℝ) 1)
    (hl : TendstoLocallyUniformlyOn χ (fun _ ↦ 1) atTop U)
    (h0 : ∀ γ : ℕ → FunR, (∀ j x, x ∈ ι ⁻¹' L → ⇑(γ j) =ᶠ[𝓝 x] χ j) →
      Tendsto (fun j ↦ ∫ x in ι ⁻¹' L, hw.gradientSq (γ j) x ∂(hw.weightedVolume f))
        atTop (𝓝 0)) :
    IntegrableOn (hw.gradientSq v) (ι ⁻¹' K) (hw.weightedVolume f) :=
  hw.integrableOn_gradientSq_of_locally_bounded_drift f v η hm hι hK hL hs hη hηK hW hv
    hU hLU χ hd hz hχ hl h0

-- The two drift equations of Lemma 4.3 give the local energies used
-- for the first moment test of Lemma 4.5 before κ is identified.
example [T2Space Y] (hw : IsPositiveForm w) (f φ η : FunR) {κ : ℝ}
    (hf : ∀ x, hw.driftLaplacian f f x = κ - 2 * f x)
    (hφ : ∀ x, hw.driftLaplacian f φ x = 2 * n - 2 * f x)
    (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hι : Topology.IsEmbedding ι) (hK : IsCompact K) (hL : IsCompact L)
    (hs : tsupport η ⊆ ι ⁻¹' L) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hηK : ∀ x ∈ ι ⁻¹' K, η x = 1)
    (hW : Integrable (hw.gradientSq η) (hw.weightedVolume f))
    (hb : ∀ y ∈ L, ∃ B, ∀ᶠ z in 𝓝 y, ∀ x, ι x = z → |f x| ≤ B ∧ |φ x| ≤ B)
    (hU : IsOpen U) (hLU : ι ⁻¹' L ⊆ U) (χ : ℕ → X → ℝ)
    (hd : ∀ j, ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ (χ j) U)
    (hz : ∀ j y, y ∈ L → y ∉ range ι → ∀ᶠ z in 𝓝 y, ∀ x, ι x = z → χ j x = 0)
    (hχ : ∀ j x, x ∈ U → χ j x ∈ Icc (0 : ℝ) 1)
    (hl : TendstoLocallyUniformlyOn χ (fun _ ↦ 1) atTop U)
    (h0 : ∀ γ : ℕ → FunR, (∀ j x, x ∈ ι ⁻¹' L → ⇑(γ j) =ᶠ[𝓝 x] χ j) →
      Tendsto (fun j ↦ ∫ x in ι ⁻¹' L, hw.gradientSq (γ j) x ∂(hw.weightedVolume f))
        atTop (𝓝 0)) :
    IntegrableOn (hw.gradientSq f) (ι ⁻¹' K) (hw.weightedVolume f) ∧
    IntegrableOn (hw.gradientSq φ) (ι ⁻¹' K) (hw.weightedVolume f) := by
  have hi (v : FunR) (k : ℝ) (hv : ∀ x, hw.driftLaplacian f v x = k - 2 * f x)
      (h : v = f ∨ v = φ) : IntegrableOn (hw.gradientSq v) (ι ⁻¹' K) (hw.weightedVolume f) := by
    refine hw.integrableOn_gradientSq_of_locally_bounded_drift f v η hm hι.isInducing hK hL hs hη
      hηK hW ?_ hU hLU χ hd hz hχ hl h0
    intro y hy
    obtain ⟨B,hB⟩ := hb y hy
    refine ⟨|k| + 2 * B, ?_⟩
    filter_upwards [hB] with z hz'
    intro x hx
    obtain ⟨hfx,hφx⟩ := hz' x hx
    have hvx : |v x| ≤ B := h.elim (fun he ↦ he.symm ▸ hfx) (fun he ↦ he.symm ▸ hφx)
    refine ⟨by linarith only [hvx, abs_nonneg (v x), abs_nonneg k], ?_⟩
    rw [hv x]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hfx zero_le_two)
  exact ⟨hi f κ hf (.inl rfl), hi φ (2 * n) hφ (.inr rfl)⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_sq_mul_gradientSq_le_of_drift
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrableOn_gradientSq_of_singular_cutoffs
assert_no_sorry LeanGeometry.Kahler.exists_compact_smooth_representative_of_vanishing
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrableOn_gradientSq_of_locally_bounded_drift
