module

public import LeanGeometry.Ilmanen1995.AtlasLongSlice
public import LeanGeometry.Ilmanen1995.SheetRayCount
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Excluding long spherical traversals by local unit sheets

Ilmanen (1995), Lemma 12, p. 26. A long simple traversal would force
more than `N²` distinct points projecting to the same ray in a small
ball. The prescribed local graph bound controls each label, and the exact
fiber multiplicity controls the number of preimages of a point. The graph
argument works in arbitrary codimension.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {ν : ℝ → Measure E} {Q : Set E} {θ : E → ℝ} {W : Measure (SurfaceVarifoldPoint E)}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {γ : ℝ → D.atlas.manifold} {C s a u v K : ℝ} {q : E} {N : ℕ}

/-- Long-arc exclusion. A ball at each material point need only carry at
most `N` sheets in the decomposition. Its radius must resolve the thin
band of near-returns. The traversal need not map injectively into space. -/
public theorem length_le_of_unit_sheets
    (hW : surfaceVarifoldMass W = ν (-1))
    (hγ : ContMDiff IR IP ∞ γ) (huv : u ≤ v) (hi : InjOn γ (Ioc u v))
    (hv : ∀ t ∈ Ioc u v, deriv (D.atlas.immersion ∘ γ) t ≠ 0)
    (hs : 0 < s) (hr : ∀ t, ‖D.atlas.immersion (γ t) - q‖ = s)
    (ha : 0 ≤ a) (hn : ∀ t ∈ Ioc u v, D.atlas.annularNormalHeight q (γ t) ≤ a * s)
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Ioc u v, let i := D.atlas.chosenIdx (γ t)
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i (γ t))) ≤ C)
    (hK : (N : ℝ) ^ 2 * (2 * Real.pi + 1) ≤ K)
    (hsmall : a + 8 * C * (K * s) ≤ 1 / 8)
    (hwin : ∀ t ∈ Ioc u v, let p := D.atlas.immersion (γ t)
      ∃ (r w δ : ℝ) (m : ℕ) (V : Fin m → Measure (SurfaceVarifoldPoint E)),
        m ≤ N ∧ HasUniformSheetEstimates S W θ p w r δ V ∧ 0 < w ∧ δ ≤ 1/2 ∧
          4 * ((a + 8 * C * (K * s)) * s) < r / 102400 / 2) :
    (∫ t in u..v, ‖deriv (D.atlas.immersion ∘ γ) t‖) ≤ K * s := by
  by_contra! hl
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ (N : ℝ)^2 * (2 * Real.pi + 1)).trans hK
  let b := 8 * C * (K * s)
  let d := (a + b) * s
  have hb : 0 ≤ b := by unfold b; positivity
  have hbs : b ≤ 1 / 8 := by unfold b; linarith
  have hd : d ≤ s / 8 := by
    unfold d b
    linarith only [mul_le_mul_of_nonneg_right hsmall hs.le]
  have hangle : ((a + b)^2 + b^2) * (2 * Real.pi + 1) ≤ 1 := by
    have hsq := add_le_add (pow_le_pow_left₀ (add_nonneg ha hb) hsmall 2)
      (pow_le_pow_left₀ hb hbs 2)
    exact (mul_le_mul hsq (by linarith [Real.pi_lt_four] : 2 * Real.pi + 1 ≤ 9)
      (by positivity) (by positivity)).trans (by norm_num)
  obtain ⟨w, hw, he, P, e, hP, _, φ, _, hp, _, hh⟩ :=
    D.atlas.exists_long_arc_turns hγ huv hi hv hs hr hn hC hcurv hK0 hl hangle
  have hn' : ((N^2 : ℕ) : ℝ) ≤ K / (2 * Real.pi + 1) := by
    rw [Nat.cast_pow]
    exact (le_div_iff₀ (by positivity)).mpr hK
  obtain ⟨σ, hσ, hhit⟩ := hh _ hn'
  obtain ⟨r, w₀, δ, m, V, hm, hc, hsm, hδ, hsize⟩ := hwin w hw
  have hsub : Icc w v ⊆ Ioc u v := fun _ ht ↦ ⟨hw.1.trans_le ht.1, ht.2⟩
  have hspeed := ((contMDiff_iff_contDiff.mp
    (D.atlas.contMDiff_immersion.comp hγ)).continuous_deriv (by simp)).norm
  have ht (t) (h : t ∈ Icc w v) :
      ‖Pᗮ.starProjection - (TauCeti.normalSubspace IP D.atlas.immersion (γ t)).starProjection‖ ≤ b := by
    rw [congrArg (fun U : Submodule ℝ E ↦ U.starProjection) hP, norm_sub_rev]
    refine (D.atlas.normalProjection_sub_le_length hγ h.1
      (fun t' ht' ↦ hcurv _ (hsub ⟨ht'.1.le, ht'.2.le.trans h.2⟩))).trans ?_
    unfold b
    rw [← he]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl h.1 h.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hspeed.intervalIntegrable _ _)) (by positivity)
  have hheight (t) (h : t ∈ Icc w v) :
      ‖Pᗮ.starProjection (D.atlas.immersion (γ t) - q)‖ ≤ d := by
    let y := D.atlas.immersion (γ t) - q
    let L := (TauCeti.normalSubspace IP D.atlas.immersion (γ t)).starProjection
    have hle : ‖Pᗮ.starProjection y‖ - ‖L y‖ ≤ b * ‖y‖ :=
      (norm_sub_norm_le _ _).trans (((Pᗮ.starProjection - L).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (ht t h) (norm_nonneg _)))
    have hy : ‖y‖ = s := hr t
    have hl' : ‖L y‖ ≤ a * s := hn _ (hsub h)
    rw [hy] at hle
    change ‖Pᗮ.starProjection y‖ ≤ (a + b) * s
    linarith only [hle, hl']
  have hmem (i) : D.atlas.immersion (γ (σ i)) ∈ ball (D.atlas.immersion (γ w)) (r/32) := by
    have hw' := left_mem_Icc.mpr hw.2
    have hdist := (ray_chord_bounds e hs hd (hr (σ i)) (hr w) (hheight _ (hhit i).1)
      (hheight _ hw') (hhit i).2.2 (hp _ hw')).1
    rw [sub_sub_sub_cancel_right] at hdist
    rw [mem_ball, dist_eq_norm]
    exact hdist.trans_lt (hsize.trans_le (by linarith [hc.1.1]))
  have hcount := D.card_le_sq_of_sheet_ray_hits hW hc hsm hδ
    e hσ hs hd hsize hmem (fun i ↦ hr _) (fun i ↦ hheight _ (hhit i).1)
    (fun i ↦ (ht _ (hhit i).1).trans hbs) (fun i ↦ (hhit i).2.2)
  exact (Nat.not_succ_le_self _) (hcount.trans (Nat.pow_le_pow_left hm 2))

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
