module

public import LeanGeometry.Ilmanen1995.LabeledMaterialCuts
public import LeanGeometry.Ilmanen1995.ShrinkerChartClassical
import all LeanGeometry.Ilmanen1995.MaterialComponents
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected

/-! # Separation of a ball by a connected embedded smooth hypersurface

For Ilmanen (1995), Theorem 2 (Step 1):
1. Each interior piece `A j ∩ S.position ⁻¹' Metric.ball p r` of a regular
   material cut component `A j` is connected (`isConnected_open_part_of_regular_cut`).
2. Inside an open ball `B = Metric.ball p R` in a 3-dimensional real inner
   product space `E`, if `Σ = η '' A₀ ⊆ B` is a relatively closed connected
   smoothly embedded 2-manifold (injective smooth immersion of an open connected
   subset `A₀ ⊆ M`) and a segment `[z₀, z₁] ⊆ B` with `z₀, z₁ ∉ Σ` meets `Σ`
   transversely at a single point, then `z₀` and `z₁` lie in different connected
   components of `B \ Σ`, and both components have relative frontier `Σ` in `B`.
   The proof uses a smooth disk homotopy `H : ℝ × ℝ → B`, Sard's theorem
   (`ContMDiff.dense_isRegularValue`) on `Ψ(a, w) = H w - η a`, and the parity
   of boundary points of compact 1-manifolds
   (`TauCeti.even_ncard_of_forall_exists_homeomorph_Ico`).
3. If `Σ` is additionally trapped inside a thin slab `|⟪z, e 2⟫ - u(x)| < ε` in a
   cylinder `U ⊆ B`, the separating component `P` agrees with `lowerSheetPhase`
   outside the slab (`symmDiff_lowerSheetPhase_subset_slab_of_trap`). -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold symmDiff

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section RegularCutInterior

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Around a regular boundary point of `{x | ‖f x - p‖² ≤ r²}` in `ℝ × ℝ`, the
sublevel set `{≤ 0}` and strict sublevel set `{< 0}` both contain small
connected neighborhoods meeting the boundary point (and `H_lt` is nonempty). -/
private theorem exists_connected_half_box_of_fderiv_ne_zero
    {g : Plane → ℝ} {V : Set Plane} {z₀ : Plane}
    (hVo : IsOpen V) (hz₀ : z₀ ∈ V) (hg0 : g z₀ = 0)
    (hgC1 : ContDiffOn ℝ 1 g V) (hreg : fderiv ℝ g z₀ ≠ 0) :
    ∃ W : Set Plane, IsOpen W ∧ z₀ ∈ W ∧ W ⊆ V ∧
      IsConnected (W ∩ {z | g z ≤ 0}) ∧
      IsConnected (W ∩ {z | g z < 0}) := by
  have hDiff : DifferentiableAt ℝ g z₀ :=
    (hgC1.contDiffAt (hVo.mem_nhds hz₀)).differentiableAt (by norm_num)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Plane, fderiv ℝ g z₀ v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hreg (ContinuousLinearMap.ext h)
  let c₀ : ℝ := fderiv ℝ g z₀ v₀
  let v : Plane := (c₀⁻¹) • v₀
  have hv : fderiv ℝ g z₀ v = 1 := by
    simp [v, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hv₀
  have hv_ne : v ≠ 0 := by
    intro h
    simp [h] at hv
  let w : Plane := (-v.2, v.1)
  have hw_ne : w ≠ 0 := by
    intro h
    apply hv_ne
    ext
    · simpa [w] using congrArg Prod.snd h
    · have := congrArg Prod.fst h
      simpa [w] using this
  -- Change basis to `(v, w)` so `∂_s (g ∘ T) (0, 0) = 1`.
  have hd : v.1 * v.1 + v.2 * v.2 ≠ 0 := by
    intro h
    apply hv_ne
    have h1 : v.1 = 0 := by nlinarith
    have h2 : v.2 = 0 := by nlinarith
    exact Prod.ext h1 h2
  let T : Plane ≃L[ℝ] Plane :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ p.1 • v + p.2 • w
        invFun := fun q ↦
          let d := v.1 * v.1 + v.2 * v.2
          ((q.1 * v.1 + q.2 * v.2) / d, (-q.1 * v.2 + q.2 * v.1) / d)
        map_add' := fun a b ↦ by
          ext <;> simp [Prod.fst_add, Prod.snd_add, add_smul] <;> ring
        map_smul' := fun r a ↦ by
          ext <;> simp [smul_eq_mul] <;> ring
        left_inv := fun p ↦ by
          have hd2 : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
            simpa [pow_two] using hd
          ext <;> simp [w] <;> field_simp [hd2] <;> ring
        right_inv := fun q ↦ by
          have hd2 : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
            simpa [pow_two] using hd
          ext <;> simp [w] <;> field_simp [hd2] <;> ring }
  let φ : Plane → ℝ := fun p ↦ g (z₀ + T p)
  let V' : Set Plane := (fun p ↦ z₀ + T p) ⁻¹' V
  have hV'o : IsOpen V' := hVo.preimage (continuous_const.add T.continuous)
  have h0V' : (0 : Plane) ∈ V' := by simpa [V'] using hz₀
  have hφC1 : ContDiffOn ℝ 1 φ V' :=
    hgC1.comp (contDiffOn_const.add T.contDiff.contDiffOn) fun _ hp ↦ hp
  have hφ0 : φ 0 = 0 := by simpa [φ] using hg0
  have hφ_ds0 : fderiv ℝ φ 0 (1, 0) = 1 := by
    have hcomp : HasFDerivAt φ ((fderiv ℝ g z₀).comp (T : Plane →L[ℝ] Plane)) 0 := by
      have h1 : HasFDerivAt (fun p : Plane ↦ z₀ + T p) (T : Plane →L[ℝ] Plane) 0 := by
        simpa using (T.hasFDerivAt (x := 0)).const_add z₀
      have hdiff0 : HasFDerivAt g (fderiv ℝ g z₀) (z₀ + T 0) := by
        simpa using hDiff.hasFDerivAt
      exact hdiff0.comp 0 h1
    rw [hcomp.fderiv]
    change fderiv ℝ g z₀ (T (1, 0)) = 1
    simpa [T] using hv
  have hcont_ds : ContinuousAt (fun p : Plane ↦ fderiv ℝ φ p (1, 0)) 0 := by
    have hfd : ContinuousAt (fderiv ℝ φ) 0 :=
      (hφC1.contDiffAt (hV'o.mem_nhds h0V')).continuousAt_fderiv (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.continuousAt.comp hfd
  have hev_pos : ∀ᶠ p in 𝓝 (0 : Plane), p ∈ V' ∧ (1 / 2 : ℝ) < fderiv ℝ φ p (1, 0) :=
    Filter.Eventually.and (hV'o.mem_nhds h0V')
      (hcont_ds.eventually (Ioi_mem_nhds (by linarith [hφ_ds0])))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hev_pos
  have hbox_mem : ∀ s t : ℝ, |s| < ρ → |t| < ρ → (s, t) ∈ V' ∧ (1 / 2 : ℝ) < fderiv ℝ φ (s, t) (1, 0) := by
    intro s t hs ht
    apply hρ_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hs, by simpa [Real.dist_eq] using ht⟩
  have hmono : ∀ t : ℝ, |t| < ρ →
      StrictMonoOn (fun s : ℝ ↦ φ (s, t)) (Ioo (-ρ) ρ) := by
    intro t ht
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-ρ) ρ) ?_ ?_
    · intro s hs
      have hmem := (hbox_mem s t (abs_lt.mpr hs) ht).1
      have hda : DifferentiableAt ℝ φ (s, t) :=
        (hφC1.contDiffAt (hV'o.mem_nhds hmem)).differentiableAt (by norm_num)
      have hline : DifferentiableAt ℝ (fun r : ℝ ↦ (r, t)) s :=
        differentiableAt_id.prodMk (differentiableAt_const t)
      exact (hda.comp s hline).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      have hmem := hbox_mem s t (abs_lt.mpr hs) ht
      have hda : DifferentiableAt ℝ φ (s, t) :=
        (hφC1.contDiffAt (hV'o.mem_nhds hmem.1)).differentiableAt (by norm_num)
      have hline : HasDerivAt (fun r : ℝ ↦ (r, t)) ((1 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
      have hd' : HasDerivAt (fun r : ℝ ↦ φ (r, t)) (fderiv ℝ φ (s, t) (1, 0)) s := by
        simpa [Function.comp_def] using hda.hasFDerivAt.comp_hasDerivAt s hline
      rw [hd'.deriv]
      linarith [hmem.2]
  have hφ_neg : φ (-(ρ / 2), 0) < 0 := by
    have h := hmono 0 (by simp [hρ_pos])
      (show -(ρ / 2) ∈ Ioo (-ρ) ρ by constructor <;> linarith)
      (show (0 : ℝ) ∈ Ioo (-ρ) ρ by constructor <;> linarith)
      (by linarith)
    change φ (-(ρ / 2), 0) < φ 0 at h
    linarith [hφ0]
  have hcont_t : ContinuousAt (fun t : ℝ ↦ φ (-(ρ / 2), t)) 0 := by
    have hmem := (hbox_mem (-(ρ / 2)) 0 (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      (by simp [hρ_pos])).1
    have hda : ContinuousAt φ (-(ρ / 2), 0) :=
      (hφC1.contDiffAt (hV'o.mem_nhds hmem)).continuousAt
    exact hda.comp (continuousAt_const.prodMk continuousAt_id)
  have hev_neg : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ρ ∧ φ (-(ρ / 2), t) < 0 :=
    Filter.Eventually.and
      (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hρ_pos) fun t ht ↦ by
        simpa [Metric.mem_ball, Real.dist_eq] using ht)
      (hcont_t.eventually (Iio_mem_nhds hφ_neg))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev_neg
  have hδ_le : ∀ t : ℝ, |t| < δ → |t| < ρ ∧ φ (-(ρ / 2), t) < 0 := fun t ht ↦
    hδ_sub (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  let R : Set Plane := Ioo (-ρ) ρ ×ˢ Ioo (-δ) δ
  have hRo : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have h0R : (0 : Plane) ∈ R := by
    exact ⟨⟨by change -ρ < 0; linarith, by change (0 : ℝ) < ρ; linarith⟩,
      ⟨by change -δ < 0; linarith, by change (0 : ℝ) < δ; linarith⟩⟩
  have hR_sub : R ⊆ V' := fun p hp ↦
    (hbox_mem p.1 p.2 (abs_lt.mpr hp.1) (hδ_le p.2 (abs_lt.mpr hp.2)).1).1
  have hhalf_mem : -(ρ / 2) ∈ Ioo (-ρ) ρ := ⟨by linarith, by linarith⟩
  have hhalf_pt : (-(ρ / 2), (0 : ℝ)) ∈ R := ⟨hhalf_mem, ⟨by linarith, by linarith⟩⟩
  have hhalf_lt : φ (-(ρ / 2), 0) < 0 := (hδ_le 0 (by simp [hδ_pos])).2
  have hseg_ht : ∀ (t : ℝ), t ∈ Ioo (-δ) δ → ∀ r : unitInterval, (r : ℝ) * t ∈ Ioo (-δ) δ := by
    intro t ht r
    have hr0 : 0 ≤ (r : ℝ) := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    constructor <;> nlinarith [ht.1, ht.2]
  have hseg_hs : ∀ (s : ℝ), s ∈ Ioo (-ρ) ρ → ∀ r : unitInterval,
      (1 - (r : ℝ)) * (-(ρ / 2)) + (r : ℝ) * s ∈ Ioo (-ρ) ρ := by
    intro s hs r
    have hr0 : 0 ≤ (r : ℝ) := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    constructor <;> nlinarith [hs.1, hs.2, hhalf_mem.1, hhalf_mem.2]
  have hseg_bound : ∀ (p : Plane) (r : unitInterval), p ∈ R →
      φ ((1 - (r : ℝ)) * (-(ρ / 2)) + (r : ℝ) * p.1, p.2) ≤ max (φ (-(ρ / 2), p.2)) (φ p) := by
    intro p r hpR
    have hmt := (hδ_le p.2 (abs_lt.mpr hpR.2)).1
    have hr0 : 0 ≤ (r : ℝ) := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    set s := (1 - (r : ℝ)) * (-(ρ / 2)) + (r : ℝ) * p.1
    have hs_mem : s ∈ Ioo (-ρ) ρ := hseg_hs p.1 hpR.1 r
    by_cases hle : s ≤ -(ρ / 2)
    · exact ((hmono p.2 hmt).monotoneOn hs_mem hhalf_mem hle).trans (le_max_left _ _)
    · have hs_le_p1 : s ≤ p.1 := by
        have hlt : -(ρ / 2) < s := lt_of_not_ge hle
        have hdiff : s - -(ρ / 2) = (r : ℝ) * (p.1 - -(ρ / 2)) := by dsimp [s]; ring
        have hp_gt : -(ρ / 2) < p.1 := by
          by_contra h
          have : p.1 ≤ -(ρ / 2) := le_of_not_gt h
          nlinarith [hdiff]
        have : p.1 - s = (1 - (r : ℝ)) * (p.1 - -(ρ / 2)) := by dsimp [s]; ring
        nlinarith [this]
      exact ((hmono p.2 hmt).monotoneOn hs_mem hpR.1 hs_le_p1).trans (le_max_right _ _)
  have hconn_le : IsConnected (R ∩ {p | φ p ≤ 0}) := by
    refine ⟨⟨0, h0R, hφ0.le⟩, ?_⟩
    have hpc : IsPathConnected (R ∩ {p | φ p ≤ 0}) := by
      refine ⟨(-(ρ / 2), 0), ⟨hhalf_pt, hhalf_lt.le⟩, ?_⟩
      intro p hp
      let γ₁ : JoinedIn (R ∩ {q | φ q ≤ 0}) (-(ρ / 2), 0) (-(ρ / 2), p.2) := by
        refine ⟨⟨⟨fun r : unitInterval ↦ (-(ρ / 2), (r : ℝ) * p.2), by fun_prop⟩,
          by simp, by simp⟩, fun r ↦ ?_⟩
        exact ⟨⟨hhalf_mem, hseg_ht p.2 hp.1.2 r⟩,
          (hδ_le _ (abs_lt.mpr (hseg_ht p.2 hp.1.2 r))).2.le⟩
      let γ₂ : JoinedIn (R ∩ {q | φ q ≤ 0}) (-(ρ / 2), p.2) p := by
        refine ⟨⟨⟨fun r : unitInterval ↦ ((1 - (r : ℝ)) * (-(ρ / 2)) + (r : ℝ) * p.1, p.2),
          by fun_prop⟩, by simp, by simp⟩, fun r ↦ ?_⟩
        exact ⟨⟨hseg_hs p.1 hp.1.1 r, hp.1.2⟩,
          (hseg_bound p r hp.1).trans (max_le (hδ_le p.2 (abs_lt.mpr hp.1.2)).2.le hp.2)⟩
      exact JoinedIn.trans γ₁ γ₂
    exact hpc.isConnected.isPreconnected
  have hconn_lt : IsConnected (R ∩ {p | φ p < 0}) := by
    refine ⟨⟨(-(ρ / 2), 0), hhalf_pt, hhalf_lt⟩, ?_⟩
    have hpc : IsPathConnected (R ∩ {p | φ p < 0}) := by
      refine ⟨(-(ρ / 2), 0), ⟨hhalf_pt, hhalf_lt⟩, ?_⟩
      intro p hp
      let γ₁ : JoinedIn (R ∩ {q | φ q < 0}) (-(ρ / 2), 0) (-(ρ / 2), p.2) := by
        refine ⟨⟨⟨fun r : unitInterval ↦ (-(ρ / 2), (r : ℝ) * p.2), by fun_prop⟩,
          by simp, by simp⟩, fun r ↦ ?_⟩
        exact ⟨⟨hhalf_mem, hseg_ht p.2 hp.1.2 r⟩,
          (hδ_le _ (abs_lt.mpr (hseg_ht p.2 hp.1.2 r))).2⟩
      let γ₂ : JoinedIn (R ∩ {q | φ q < 0}) (-(ρ / 2), p.2) p := by
        refine ⟨⟨⟨fun r : unitInterval ↦ ((1 - (r : ℝ)) * (-(ρ / 2)) + (r : ℝ) * p.1, p.2),
          by fun_prop⟩, by simp, by simp⟩, fun r ↦ ?_⟩
        exact ⟨⟨hseg_hs p.1 hp.1.1 r, hp.1.2⟩,
          (hseg_bound p r hp.1).trans_lt (max_lt (hδ_le p.2 (abs_lt.mpr hp.1.2)).2 hp.2)⟩
      exact JoinedIn.trans γ₁ γ₂
    exact hpc.isConnected.isPreconnected
  let hf_homeo : Homeomorph Plane Plane := T.toHomeomorph.trans (Homeomorph.addLeft z₀)
  refine ⟨hf_homeo '' R, hf_homeo.isOpenMap R hRo, ⟨0, h0R, by simp [hf_homeo]⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hR_sub hp
  · have himg : hf_homeo '' (R ∩ {p | φ p ≤ 0}) = (hf_homeo '' R) ∩ {z | g z ≤ 0} := by
      ext z
      constructor
      · rintro ⟨p, ⟨hpR, hple⟩, rfl⟩
        exact ⟨⟨p, hpR, rfl⟩, hple⟩
      · rintro ⟨⟨p, hpR, rfl⟩, hgle⟩
        exact ⟨p, ⟨hpR, hgle⟩, rfl⟩
    rw [← himg]
    exact hconn_le.image hf_homeo hf_homeo.continuous.continuousOn
  · have himg : hf_homeo '' (R ∩ {p | φ p < 0}) = (hf_homeo '' R) ∩ {z | g z < 0} := by
      ext z
      constructor
      · rintro ⟨p, ⟨hpR, hplt⟩, rfl⟩
        exact ⟨⟨p, hpR, rfl⟩, hplt⟩
      · rintro ⟨⟨p, hpR, rfl⟩, hglt⟩
        exact ⟨p, ⟨hpR, hglt⟩, rfl⟩
    rw [← himg]
    exact hconn_lt.image hf_homeo hf_homeo.continuous.continuousOn

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [BorelSpace E] in
/-- For a regular material cut labeling `A` of `S.position ⁻¹' closedBall p r`,
the open interior part `A j ∩ S.position ⁻¹' ball p r` of each component is
connected (and nonempty). -/
public theorem isConnected_open_part_of_regular_cut
    {S : ProperImmersedSurfaceSlice M E} {p : E} {a r : ℝ} {m : ℕ} {A : Fin m → Set M}
    (hl : S.IsComponentLabeling p a r m A) (j : Fin m) :
    IsConnected (A j ∩ S.position ⁻¹' Metric.ball p r) := by
  obtain ⟨hcov, e, he⟩ := hl
  obtain ⟨hr_Ioo, hreg, htop, _⟩ := hcov
  have ha_pos : 0 < a := by linarith [hr_Ioo.1, hr_Ioo.2]
  have hr_pos : 0 < r := lt_trans ha_pos hr_Ioo.1
  let K : Set M := S.position ⁻¹' Metric.closedBall p r
  let D : Set M := S.position ⁻¹' Metric.ball p r
  let A₀ : Set M := A j ∩ D
  have hD_open : IsOpen D := Metric.isOpen_ball.preimage S.proper.continuous
  have hD_sub_K : D ⊆ K := preimage_mono Metric.ball_subset_closedBall
  have hK_finite : Finite (ConnectedComponents ↥K) := by
    obtain ⟨_, hf, _, _, _⟩ := htop
    exact hf
  have hA₀_open : IsOpen A₀ := by
    change IsOpen (A j ∩ D)
    rw [he j]
    exact ProperImmersedSurfaceSlice.open_component_part hD_open hD_sub_K (e j)
  have hA_sub_K : A j ⊆ K := by
    rw [he j]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hmem_comp_iff : ∀ (x : ↥K) (y : M),
      y ∈ connectedComponentIn K x.val ↔ ∃ hyK : y ∈ K, ConnectedComponents.mk (⟨y, hyK⟩ : ↥K) = ConnectedComponents.mk x := by
    intro x y
    rw [connectedComponentIn_eq_image x.property]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, ConnectedComponents.coe_eq_coe'.mpr hz⟩
    · rintro ⟨hyK, heq⟩
      exact ⟨⟨y, hyK⟩, ConnectedComponents.coe_eq_coe'.mp heq, rfl⟩
  have hA_conn : IsConnected (A j) := by
    obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe (e j)
    have hcomp_eq : connectedComponentIn K x₀.val = A j := by
      rw [he j]
      ext y
      rw [hmem_comp_iff x₀ y]
      constructor
      · rintro ⟨hyK, hyc⟩
        exact ⟨⟨y, hyK⟩, by simpa [hx₀] using hyc, rfl⟩
      · rintro ⟨⟨y, hyK⟩, hyc, rfl⟩
        exact ⟨hyK, by simpa [hx₀] using hyc⟩
    rw [← hcomp_eq]
    exact isConnected_connectedComponentIn_iff.mpr x₀.property
  have hcomp_eq_of_mem : ∀ x ∈ A j, connectedComponentIn K x = A j := by
    intro x hxA
    have hxK : x ∈ K := hA_sub_K hxA
    have hcx : ConnectedComponents.mk (⟨x, hxK⟩ : ↥K) = e j := by
      rw [he j] at hxA
      exact (ProperImmersedSurfaceSlice.component_mem (e j) hxK).mp hxA
    ext y
    rw [hmem_comp_iff ⟨x, hxK⟩ y]
    constructor
    · rintro ⟨hyK, hyc⟩
      rw [he j]
      exact (ProperImmersedSurfaceSlice.component_mem (e j) hyK).mpr (hyc.trans hcx)
    · intro hyA
      have hyK : y ∈ K := hA_sub_K hyA
      rw [he j] at hyA
      have hcy : ConnectedComponents.mk (⟨y, hyK⟩ : ↥K) = e j :=
        (ProperImmersedSurfaceSlice.component_mem (e j) hyK).mp hyA
      exact ⟨hyK, hcy.trans hcx.symm⟩
  have hsphere_of_not_ball : ∀ x ∈ A j, S.position x ∉ Metric.ball p r →
      S.position x ∈ Metric.sphere p r := by
    intro x hxA hxb
    have hxK : x ∈ K := hA_sub_K hxA
    rw [Metric.mem_sphere]
    have hle : dist (S.position x) p ≤ r := by simpa [K, Metric.mem_closedBall] using hxK
    have hge : r ≤ dist (S.position x) p := by simpa [Metric.mem_ball] using hxb
    exact le_antisymm hle hge
  -- Local half-box lemma at any boundary point `x ∈ A j ∩ S.position ⁻¹' sphere p r`,
  -- restricted to stay inside any given open neighborhood `O₀` of `x`.
  have hbdry_in : ∀ (x : M), x ∈ A j → S.position x ∈ Metric.sphere p r →
      ∀ (O₀ : Set M), IsOpen O₀ → x ∈ O₀ →
      ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ O₀ ∧
        (O ∩ A₀).Nonempty ∧ IsConnected (O ∩ A₀) ∧ O ∩ K ⊆ A j := by
    intro x hxA hxs O₀ hO₀o hxO₀
    obtain ⟨l, hxl⟩ := S.cover x
    let g : Plane → ℝ := fun z ↦ ‖S.position (S.inverse l z) - p‖ ^ 2 - r ^ 2
    have hzt : S.charts l x ∈ (S.charts l).target := (S.charts l).map_source hxl
    have hinv_x : S.inverse l (S.charts l x) = x := by
      rw [S.inverse_eq l hzt]
      exact (S.charts l).left_inv hxl
    have hnorm_eq : ‖S.position x - p‖ ^ 2 = r ^ 2 := by
      rw [Metric.mem_sphere, dist_eq_norm] at hxs
      rw [hxs]
    have hg0 : g (S.charts l x) = 0 := by
      dsimp [g]
      rw [hinv_x, hnorm_eq, sub_self]
    have hrg : fderiv ℝ g (S.charts l x) ≠ 0 := by
      have h := hreg l x hxl hnorm_eq
      have heq : fderiv ℝ g (S.charts l x) =
          fderiv ℝ (fun z ↦ ‖S.position (S.inverse l z) - p‖ ^ 2) (S.charts l x) :=
        fderiv_sub_const (r ^ 2)
      rwa [heq]
    have hgC1 : ContDiffOn ℝ 1 g (S.charts l).target := by
      have hpos : ContDiffOn ℝ 1 (S.position ∘ S.inverse l) (S.charts l).target :=
        (S.smooth l).of_le (by norm_num)
      exact ((hpos.sub contDiffOn_const).norm_sq ℝ).sub contDiffOn_const
    have hcont_symm : ContinuousOn (S.charts l).symm (S.charts l).target :=
      (S.charts l).continuousOn_symm
    have hV_open : IsOpen ((S.charts l).target ∩ (S.charts l).symm ⁻¹' O₀) :=
      hcont_symm.isOpen_inter_preimage (S.charts l).open_target hO₀o
    have hztV : S.charts l x ∈ (S.charts l).target ∩ (S.charts l).symm ⁻¹' O₀ :=
      ⟨hzt, by simpa [(S.charts l).left_inv hxl] using hxO₀⟩
    obtain ⟨W, hWo, hxW, hWV, hWle, hWlt⟩ :=
      exists_connected_half_box_of_fderiv_ne_zero hV_open hztV hg0
        (hgC1.mono inter_subset_left) hrg
    have hWT : W ⊆ (S.charts l).target := hWV.trans inter_subset_left
    let O : Set M := (S.charts l).source ∩ S.charts l ⁻¹' W
    have hOo : IsOpen O :=
      (S.charts l).continuousOn.isOpen_inter_preimage (S.charts l).open_source hWo
    have hxO : x ∈ O := ⟨hxl, hxW⟩
    have hO_sub : O ⊆ O₀ := by
      rintro y ⟨hyl, hyW⟩
      have hyT : S.charts l y ∈ (S.charts l).target := hWT hyW
      have hmem := (hWV hyW).2
      simpa [(S.charts l).left_inv hyl] using hmem
    have hcont_inv : ContinuousOn (S.inverse l) W :=
      (hcont_symm.mono hWT).congr fun z hz ↦ S.inverse_eq l (hWT hz)
    have hOK_eq : O ∩ K = S.inverse l '' (W ∩ {z | g z ≤ 0}) := by
      ext y
      constructor
      · rintro ⟨⟨hyl, hyW⟩, hyK⟩
        have hyT : S.charts l y ∈ (S.charts l).target := hWT hyW
        have hiy : S.inverse l (S.charts l y) = y := by
          rw [S.inverse_eq l hyT]; exact (S.charts l).left_inv hyl
        refine ⟨S.charts l y, ⟨hyW, ?_⟩, hiy⟩
        change ‖S.position (S.inverse l (S.charts l y)) - p‖ ^ 2 - r ^ 2 ≤ 0
        rw [hiy]
        have hle : ‖S.position y - p‖ ≤ r := by
          simpa [K, Metric.mem_closedBall, dist_eq_norm] using hyK
        nlinarith [norm_nonneg (S.position y - p)]
      · rintro ⟨z, ⟨hzW, hzle⟩, rfl⟩
        have hzT : z ∈ (S.charts l).target := hWT hzW
        have hiz : S.inverse l z = (S.charts l).symm z := S.inverse_eq l hzT
        refine ⟨⟨hiz ▸ (S.charts l).map_target hzT, ?_⟩, ?_⟩
        · change S.charts l (S.inverse l z) ∈ W
          rw [hiz, (S.charts l).right_inv hzT]
          exact hzW
        · change dist (S.position (S.inverse l z)) p ≤ r
          rw [dist_eq_norm]
          have hsq : ‖S.position (S.inverse l z) - p‖ ^ 2 ≤ r ^ 2 := sub_nonpos.mp hzle
          nlinarith [norm_nonneg (S.position (S.inverse l z) - p)]
    have hOK_conn : IsConnected (O ∩ K) := by
      rw [hOK_eq]
      exact hWle.image (S.inverse l) (hcont_inv.mono inter_subset_left)
    have hxOK : x ∈ O ∩ K := ⟨hxO, by
      change dist (S.position x) p ≤ r
      rw [dist_eq_norm]
      have : ‖S.position x - p‖ = r := by
        nlinarith [norm_nonneg (S.position x - p)]
      exact this.le⟩
    have hOK_sub : O ∩ K ⊆ A j := by
      have h := hOK_conn.isPreconnected.subset_connectedComponentIn hxOK inter_subset_right
      rwa [hcomp_eq_of_mem x hxA] at h
    have hOA₀_eq : O ∩ A₀ = S.inverse l '' (W ∩ {z | g z < 0}) := by
      ext y
      constructor
      · rintro ⟨⟨hyl, hyW⟩, _, hyB⟩
        have hyT : S.charts l y ∈ (S.charts l).target := hWT hyW
        have hiy : S.inverse l (S.charts l y) = y := by
          rw [S.inverse_eq l hyT]; exact (S.charts l).left_inv hyl
        refine ⟨S.charts l y, ⟨hyW, ?_⟩, hiy⟩
        change ‖S.position (S.inverse l (S.charts l y)) - p‖ ^ 2 - r ^ 2 < 0
        rw [hiy]
        have hlt : ‖S.position y - p‖ < r := by
          simpa [D, Metric.mem_ball, dist_eq_norm] using hyB
        nlinarith [norm_nonneg (S.position y - p)]
      · rintro ⟨z, ⟨hzW, hzlt⟩, rfl⟩
        have hzT : z ∈ (S.charts l).target := hWT hzW
        have hiz : S.inverse l z = (S.charts l).symm z := S.inverse_eq l hzT
        have hlt_norm : ‖S.position (S.inverse l z) - p‖ < r := by
          have hsq : ‖S.position (S.inverse l z) - p‖ ^ 2 < r ^ 2 := sub_neg.mp hzlt
          nlinarith [norm_nonneg (S.position (S.inverse l z) - p)]
        have hO_mem : S.inverse l z ∈ O := by
          refine ⟨hiz ▸ (S.charts l).map_target hzT, ?_⟩
          change S.charts l (S.inverse l z) ∈ W
          rw [hiz, (S.charts l).right_inv hzT]
          exact hzW
        have hK_mem : S.inverse l z ∈ K := by
          change dist (S.position (S.inverse l z)) p ≤ r
          rw [dist_eq_norm]; exact hlt_norm.le
        exact ⟨hO_mem, hOK_sub ⟨hO_mem, hK_mem⟩, by
          change dist (S.position (S.inverse l z)) p < r
          rw [dist_eq_norm]; exact hlt_norm⟩
    have hOA₀_conn : IsConnected (O ∩ A₀) := by
      rw [hOA₀_eq]
      exact hWlt.image (S.inverse l) (hcont_inv.mono inter_subset_left)
    exact ⟨O, hOo, hxO, hO_sub, hOA₀_conn.nonempty, hOA₀_conn, hOK_sub⟩
  have hA₀_ne : A₀.Nonempty := by
    obtain ⟨x, hx⟩ := hA_conn.nonempty
    by_cases hxb : S.position x ∈ Metric.ball p r
    · exact ⟨x, hx, hxb⟩
    · obtain ⟨_, _, _, _, hne, _, _⟩ := hbdry_in x hx (hsphere_of_not_ball x hx hxb) univ isOpen_univ trivial
      exact hne.mono inter_subset_right
  refine ⟨hA₀_ne, ?_⟩
  intro U V hUo hVo hcov hU_ne hV_ne
  by_contra hdisj
  let U' : Set M := (A₀ ∩ U) ∪ {x : M | ∃ O, IsOpen O ∧ x ∈ O ∧ (O ∩ A₀).Nonempty ∧ O ∩ A₀ ⊆ U}
  let V' : Set M := (A₀ ∩ V) ∪ {x : M | ∃ O, IsOpen O ∧ x ∈ O ∧ (O ∩ A₀).Nonempty ∧ O ∩ A₀ ⊆ V}
  have hU'_open : IsOpen U' := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x (hx | ⟨O, hOo, hxO, hne, hOU⟩)
    · exact ⟨A₀ ∩ U, subset_union_left, hA₀_open.inter hUo, hx⟩
    · exact ⟨O, fun y hy ↦ Or.inr ⟨O, hOo, hy, hne, hOU⟩, hOo, hxO⟩
  have hV'_open : IsOpen V' := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x (hx | ⟨O, hOo, hxO, hne, hOV⟩)
    · exact ⟨A₀ ∩ V, subset_union_left, hA₀_open.inter hVo, hx⟩
    · exact ⟨O, fun y hy ↦ Or.inr ⟨O, hOo, hy, hne, hOV⟩, hOo, hxO⟩
  have hcov' : A j ⊆ U' ∪ V' := by
    intro x hxA
    by_cases hxb : S.position x ∈ Metric.ball p r
    · have hx0 : x ∈ A₀ := ⟨hxA, hxb⟩
      exact (hcov hx0).imp (fun h ↦ Or.inl ⟨hx0, h⟩) (fun h ↦ Or.inl ⟨hx0, h⟩)
    · obtain ⟨O, hOo, hxO, _, hne, hconnO, _⟩ :=
        hbdry_in x hxA (hsphere_of_not_ball x hxA hxb) univ isOpen_univ trivial
      have hsub : O ∩ A₀ ⊆ U ∪ V := inter_subset_right.trans hcov
      have hdisjO : ¬ (O ∩ A₀ ∩ (U ∩ V)).Nonempty := by
        rintro ⟨y, ⟨_, hy0⟩, hyU, hyV⟩
        exact hdisj ⟨y, hy0, hyU, hyV⟩
      by_cases hOU_ne : (O ∩ A₀ ∩ U).Nonempty
      · have hOV_empty : ¬ (O ∩ A₀ ∩ V).Nonempty := fun hOV_ne ↦
          hdisjO (hconnO.isPreconnected U V hUo hVo hsub hOU_ne hOV_ne)
        refine Or.inl (Or.inr ⟨O, hOo, hxO, hne, fun y hy ↦ ?_⟩)
        exact (hsub hy).resolve_right fun hyV ↦ hOV_empty ⟨y, hy, hyV⟩
      · refine Or.inr (Or.inr ⟨O, hOo, hxO, hne, fun y hy ↦ ?_⟩)
        exact (hsub hy).resolve_left fun hyU ↦ hOU_ne ⟨y, hy, hyU⟩
  have hU'_ne : (A j ∩ U').Nonempty := by
    obtain ⟨x, hx0, hxU⟩ := hU_ne
    exact ⟨x, hx0.1, Or.inl ⟨hx0, hxU⟩⟩
  have hV'_ne : (A j ∩ V').Nonempty := by
    obtain ⟨x, hx0, hxV⟩ := hV_ne
    exact ⟨x, hx0.1, Or.inl ⟨hx0, hxV⟩⟩
  obtain ⟨x, hxA, hxU', hxV'⟩ := hA_conn.isPreconnected U' V' hU'_open hV'_open hcov' hU'_ne hV'_ne
  rcases hxU' with ⟨hx0, hxU⟩ | ⟨O₁, hO₁o, hxO₁, _, hO₁U⟩
  · rcases hxV' with ⟨_, hxV⟩ | ⟨O₂, _, hxO₂, _, hO₂V⟩
    · exact hdisj ⟨x, hx0, hxU, hxV⟩
    · exact hdisj ⟨x, hx0, hxU, hO₂V ⟨hxO₂, hx0⟩⟩
  · rcases hxV' with ⟨hx0, hxV⟩ | ⟨O₂, hO₂o, hxO₂, _, hO₂V⟩
    · exact hdisj ⟨x, hx0, hO₁U ⟨hxO₁, hx0⟩, hxV⟩
    · by_cases hxb : S.position x ∈ Metric.ball p r
      · have hx0 : x ∈ A₀ := ⟨hxA, hxb⟩
        exact hdisj ⟨x, hx0, hO₁U ⟨hxO₁, hx0⟩, hO₂V ⟨hxO₂, hx0⟩⟩
      · obtain ⟨O, _, _, hO_sub, ⟨y, hyO, hy0⟩, _, _⟩ :=
          hbdry_in x hxA (hsphere_of_not_ball x hxA hxb) (O₁ ∩ O₂) (hO₁o.inter hO₂o) ⟨hxO₁, hxO₂⟩
        have hy12 : y ∈ O₁ ∩ O₂ := hO_sub hyO
        exact hdisj ⟨y, hy0, hO₁U ⟨hy12.1, hy0⟩, hO₂V ⟨hy12.2, hy0⟩⟩

end RegularCutInterior

section SlabTrap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Open cylinder adapted to an orthonormal frame `e` around `p`. -/
@[expose] public def frameCylinder (e : OrthonormalBasis (Fin 3) ℝ E) (p : E) (δ h : ℝ) : Set E :=
  {z : E | ‖frameCoord e z - frameCoord e p‖ < δ ∧ |⟪z - p, e 2⟫_ℝ| < h}

/-- In a frame cylinder `U ⊆ B`, if a set `S` is trapped in the thin slab
`|⟪z, e 2⟫_ℝ - u (frameCoord e z)| < ε` around a continuous graph `u` with
`|u y - ⟪p, e 2⟫_ℝ| < h / 4` and `0 < ε < h / 4`, then any connected component
`P = connectedComponentIn (B \ S) z_bot` containing the bottom reference point
`z_bot = p - (3h/4) • e 2` and excluding the top reference point
`z_top = p + (3h/4) • e 2` agrees with the lower sheet phase
`{z | ⟪z, e 2⟫_ℝ < u (frameCoord e z)}` everywhere in `U` outside the slab. -/
public theorem symmDiff_lowerSheetPhase_subset_slab_of_trap
    (e : OrthonormalBasis (Fin 3) ℝ E) {p : E} {δ h ε : ℝ}
    {B S : Set E} {u : Plane → ℝ}
    (hδ : 0 < δ) (hε_pos : 0 < ε) (hε_lt : ε < h / 4)
    (hU_sub : frameCylinder e p δ h ⊆ B)
    (hu_bd : ∀ y ∈ Metric.ball (frameCoord e p) δ, |u y - ⟪p, e 2⟫_ℝ| < h / 4)
    (hS_trap : ∀ z ∈ frameCylinder e p δ h ∩ S, |⟪z, e 2⟫_ℝ - u (frameCoord e z)| < ε)
    (hsep : frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ + 3 * h / 4) (frameCoord e p) ∉
      connectedComponentIn (B \ S)
        (frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ - 3 * h / 4) (frameCoord e p))) :
    let P := connectedComponentIn (B \ S)
      (frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ - 3 * h / 4) (frameCoord e p))
    let L := {z : E | ⟪z, e 2⟫_ℝ < u (frameCoord e z)}
    frameCylinder e p δ h ∩ (P ∆ L) ⊆
      {z : E | |⟪z, e 2⟫_ℝ - u (frameCoord e z)| < ε} := by
  intro P L z hz
  obtain ⟨hzU, hzSD⟩ := hz
  by_contra hnot
  have hge : ε ≤ |⟪z, e 2⟫_ℝ - u (frameCoord e z)| := le_of_not_gt hnot
  let y₀ : Plane := frameCoord e p
  let z_bot : E := frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ - 3 * h / 4) y₀
  let z_top : E := frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ + 3 * h / 4) y₀
  have hcoord_param : ∀ (c : ℝ) (y : Plane),
      frameCoord e (frameGraphParam e (fun _ ↦ c) y) = y := by
    intro c y
    ext <;> simp [frameCoord, frameGraphParam, inner_add_right, inner_smul_right]
  have hheight_param : ∀ (c : ℝ) (y : Plane),
      ⟪frameGraphParam e (fun _ ↦ c) y, e 2⟫_ℝ = c := by
    intro c y
    simp [frameGraphParam, inner_add_left, inner_smul_left]
  have hsub_height : ∀ w : E, ⟪w - p, e 2⟫_ℝ = ⟪w, e 2⟫_ℝ - ⟪p, e 2⟫_ℝ := fun w ↦
    inner_sub_left w p (e 2)
  have hparam_mem_U : ∀ (c : ℝ) (y : Plane),
      y ∈ Metric.ball y₀ δ → |c - ⟪p, e 2⟫_ℝ| < h →
      frameGraphParam e (fun _ ↦ c) y ∈ frameCylinder e p δ h := by
    intro c y hy hc
    refine ⟨?_, ?_⟩
    · simpa [hcoord_param, Metric.mem_ball, dist_eq_norm, y₀] using hy
    · simpa [hsub_height, hheight_param] using hc
  have hz_recon : frameGraphParam e (fun _ ↦ ⟪z, e 2⟫_ℝ) (frameCoord e z) = z := by
    have hsum := e.sum_repr' z
    rw [Fin.sum_univ_three] at hsum
    simpa [frameGraphParam, frameCoord, add_assoc, real_inner_comm] using hsum
  have hcont_line_y : ∀ (c : ℝ) (y₁ y₂ : Plane),
      Continuous (fun r : unitInterval ↦
        frameGraphParam e (fun _ ↦ c) ((1 - (r : ℝ)) • y₁ + (r : ℝ) • y₂)) := by
    intro c y₁ y₂
    change Continuous (fun r : unitInterval ↦
      ((1 - (r : ℝ)) * y₁.1 + (r : ℝ) * y₂.1) • e 0 +
      ((1 - (r : ℝ)) * y₁.2 + (r : ℝ) * y₂.2) • e 1 + c • e 2)
    fun_prop
  have hcont_line_c : ∀ (c₁ c₂ : ℝ) (y : Plane),
      Continuous (fun r : unitInterval ↦
        frameGraphParam e (fun _ ↦ (1 - (r : ℝ)) * c₁ + (r : ℝ) * c₂) y) := by
    intro c₁ c₂ y
    change Continuous (fun r : unitInterval ↦
      y.1 • e 0 + y.2 • e 1 + ((1 - (r : ℝ)) * c₁ + (r : ℝ) * c₂) • e 2)
    fun_prop
  have hjoined_mem_comp : ∀ {x₁ x₂ : E}, JoinedIn (B \ S) x₁ x₂ →
      x₂ ∈ connectedComponentIn (B \ S) x₁ := by
    intro x₁ x₂ ⟨γ, hγ⟩
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0, γ.source⟩ (range_subset_iff.mpr hγ) ⟨1, γ.target⟩
  have hy_mem : frameCoord e z ∈ Metric.ball y₀ δ := by
    simpa [Metric.mem_ball, dist_eq_norm, y₀] using hzU.1
  have hzu_bd : |u (frameCoord e z) - ⟪p, e 2⟫_ℝ| < h / 4 := hu_bd _ hy_mem
  have hz_not_mem_S : ∀ w ∈ frameCylinder e p δ h,
      ε ≤ |⟪w, e 2⟫_ℝ - u (frameCoord e w)| → w ∉ S := by
    intro w hwU hwge hwS
    linarith [hS_trap w ⟨hwU, hwS⟩]
  -- Case 1: `z` is below the slab → `z ∈ P` and `z ∈ L`, contradicting `z ∈ P ∆ L`.
  rcases le_or_gt (⟪z, e 2⟫_ℝ) (u (frameCoord e z) - ε) with hle | hgt
  · have hzL : z ∈ L := by change ⟪z, e 2⟫_ℝ < u (frameCoord e z); linarith
    have hz_in_P : z ∈ P := by
      let c_bot : ℝ := ⟪p, e 2⟫_ℝ - 3 * h / 4
      let w_mid : E := frameGraphParam e (fun _ ↦ c_bot) (frameCoord e z)
      have hseg1 : JoinedIn (B \ S) z_bot w_mid := by
        refine ⟨⟨⟨fun r : unitInterval ↦
          frameGraphParam e (fun _ ↦ c_bot) ((1 - (r : ℝ)) • y₀ + (r : ℝ) • frameCoord e z),
          hcont_line_y c_bot y₀ (frameCoord e z)⟩, by simp [z_bot, c_bot], by simp [w_mid]⟩,
          fun r ↦ ?_⟩
        set y := (1 - (r : ℝ)) • y₀ + (r : ℝ) • frameCoord e z
        have hy_ball : y ∈ Metric.ball y₀ δ :=
          (convex_ball y₀ δ) (Metric.mem_ball_self hδ) hy_mem
            (sub_nonneg.mpr r.2.2) r.2.1 (by ring)
        have hmemU : frameGraphParam e (fun _ ↦ c_bot) y ∈ frameCylinder e p δ h :=
          hparam_mem_U c_bot y hy_ball (by
            rw [show c_bot - ⟪p, e 2⟫_ℝ = -(3 * h / 4) by dsimp [c_bot]; ring,
              abs_neg, abs_of_pos (by linarith)]
            linarith)
        refine ⟨hU_sub hmemU, hz_not_mem_S _ hmemU ?_⟩
        simp only [Path.coe_mk_mk, hcoord_param, hheight_param]
        have huy := abs_lt.mp (hu_bd y hy_ball)
        rw [abs_of_neg (by dsimp [c_bot]; linarith [huy.1])]
        dsimp [c_bot]; linarith [huy.1]
      have hseg2 : JoinedIn (B \ S) w_mid z := by
        refine ⟨⟨⟨fun r : unitInterval ↦
          frameGraphParam e (fun _ ↦ (1 - (r : ℝ)) * c_bot + (r : ℝ) * ⟪z, e 2⟫_ℝ) (frameCoord e z),
          hcont_line_c c_bot ⟪z, e 2⟫_ℝ (frameCoord e z)⟩, by simp [w_mid], by simp [hz_recon]⟩,
          fun r ↦ ?_⟩
        set c := (1 - (r : ℝ)) * c_bot + (r : ℝ) * ⟪z, e 2⟫_ℝ
        have hr0 : 0 ≤ (r : ℝ) := r.2.1
        have hr1 : (r : ℝ) ≤ 1 := r.2.2
        have hhz := abs_lt.mp (show |⟪z, e 2⟫_ℝ - ⟪p, e 2⟫_ℝ| < h by
          simpa [hsub_height] using hzU.2)
        have hc_lt_h : |c - ⟪p, e 2⟫_ℝ| < h := abs_lt.mpr ⟨by
          dsimp [c, c_bot]; nlinarith [hhz.1], by
          dsimp [c, c_bot]; nlinarith [hhz.2]⟩
        have hmemU : frameGraphParam e (fun _ ↦ c) (frameCoord e z) ∈ frameCylinder e p δ h :=
          hparam_mem_U c (frameCoord e z) hy_mem hc_lt_h
        refine ⟨hU_sub hmemU, hz_not_mem_S _ hmemU ?_⟩
        simp only [Path.coe_mk_mk, hcoord_param, hheight_param]
        have huy := abs_lt.mp hzu_bd
        have hc_le : c ≤ u (frameCoord e z) - ε := by
          dsimp [c, c_bot]; nlinarith [huy.1]
        rw [abs_of_neg (by linarith)]
        linarith
      exact hjoined_mem_comp (JoinedIn.trans hseg1 hseg2)
    rcases hzSD with ⟨_, hnotL⟩ | ⟨_, hnotP⟩
    · exact hnotL hzL
    · exact hnotP hz_in_P
  -- Case 2: `z` is above the slab → `z ∉ P` and `z ∉ L`, contradicting `z ∈ P ∆ L`.
  · have hge_top : u (frameCoord e z) + ε ≤ ⟪z, e 2⟫_ℝ := by
      rcases le_or_gt (u (frameCoord e z)) (⟪z, e 2⟫_ℝ) with h1 | h1
      · rw [abs_of_nonneg (by linarith)] at hge; linarith
      · rw [abs_of_neg (by linarith)] at hge; linarith
    have hz_not_L : z ∉ L := by change ¬ ⟪z, e 2⟫_ℝ < u (frameCoord e z); linarith
    have hz_not_P : z ∉ P := by
      intro hzP
      let c_top : ℝ := ⟪p, e 2⟫_ℝ + 3 * h / 4
      let w_mid : E := frameGraphParam e (fun _ ↦ c_top) (frameCoord e z)
      have hseg1 : JoinedIn (B \ S) z w_mid := by
        refine ⟨⟨⟨fun r : unitInterval ↦
          frameGraphParam e (fun _ ↦ (1 - (r : ℝ)) * ⟪z, e 2⟫_ℝ + (r : ℝ) * c_top) (frameCoord e z),
          hcont_line_c ⟪z, e 2⟫_ℝ c_top (frameCoord e z)⟩, by simp [hz_recon], by simp [w_mid]⟩,
          fun r ↦ ?_⟩
        set c := (1 - (r : ℝ)) * ⟪z, e 2⟫_ℝ + (r : ℝ) * c_top
        have hr0 : 0 ≤ (r : ℝ) := r.2.1
        have hr1 : (r : ℝ) ≤ 1 := r.2.2
        have hhz := abs_lt.mp (show |⟪z, e 2⟫_ℝ - ⟪p, e 2⟫_ℝ| < h by
          simpa [hsub_height] using hzU.2)
        have hc_lt_h : |c - ⟪p, e 2⟫_ℝ| < h := abs_lt.mpr ⟨by
          dsimp [c, c_top]; nlinarith [hhz.1], by
          dsimp [c, c_top]; nlinarith [hhz.2]⟩
        have hmemU : frameGraphParam e (fun _ ↦ c) (frameCoord e z) ∈ frameCylinder e p δ h :=
          hparam_mem_U c (frameCoord e z) hy_mem hc_lt_h
        refine ⟨hU_sub hmemU, hz_not_mem_S _ hmemU ?_⟩
        simp only [Path.coe_mk_mk, hcoord_param, hheight_param]
        have huy := abs_lt.mp hzu_bd
        have hc_ge : u (frameCoord e z) + ε ≤ c := by
          dsimp [c, c_top]; nlinarith [huy.2]
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hseg2 : JoinedIn (B \ S) w_mid z_top := by
        refine ⟨⟨⟨fun r : unitInterval ↦
          frameGraphParam e (fun _ ↦ c_top) ((1 - (r : ℝ)) • frameCoord e z + (r : ℝ) • y₀),
          hcont_line_y c_top (frameCoord e z) y₀⟩, by simp [w_mid], by simp [z_top, c_top]⟩,
          fun r ↦ ?_⟩
        set y := (1 - (r : ℝ)) • frameCoord e z + (r : ℝ) • y₀
        have hy_ball : y ∈ Metric.ball y₀ δ :=
          (convex_ball y₀ δ) hy_mem (Metric.mem_ball_self hδ)
            (sub_nonneg.mpr r.2.2) r.2.1 (by ring)
        have hmemU : frameGraphParam e (fun _ ↦ c_top) y ∈ frameCylinder e p δ h :=
          hparam_mem_U c_top y hy_ball (by
            rw [show c_top - ⟪p, e 2⟫_ℝ = 3 * h / 4 by dsimp [c_top]; ring,
              abs_of_pos (by linarith)]
            linarith)
        refine ⟨hU_sub hmemU, hz_not_mem_S _ hmemU ?_⟩
        simp only [Path.coe_mk_mk, hcoord_param, hheight_param]
        have huy := abs_lt.mp (hu_bd y hy_ball)
        rw [abs_of_nonneg (by dsimp [c_top]; linarith [huy.2])]
        dsimp [c_top]; linarith [huy.2]
      have htop_in : z_top ∈ connectedComponentIn (B \ S) z :=
        hjoined_mem_comp (JoinedIn.trans hseg1 hseg2)
      have htop_in_P : z_top ∈ P := by
        have hcomp_eq : connectedComponentIn (B \ S) z = P := (connectedComponentIn_eq hzP).symm
        rwa [hcomp_eq] at htop_in
      exact hsep htop_in_P
    rcases hzSD with ⟨hzP, _⟩ | ⟨hzL, _⟩
    · exact hz_not_P hzP
    · exact hz_not_L hzL

end SlabTrap

end LeanGeometry.Ilmanen1995
