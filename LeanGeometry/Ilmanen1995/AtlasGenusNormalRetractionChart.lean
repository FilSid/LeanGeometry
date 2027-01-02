module

public import LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
public import LeanGeometry.Ilmanen1995.LocalMultiplicityCriterion
import all LeanGeometry.Ilmanen1995.PunctureRemovalInteriorExcision
import all LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Theorem 1 Step 4 Genus Transfer (Ilmanen 1995)

This module closes the genus transfer step in Theorem 1 (Ilmanen 1995, Step 4)
by establishing:
1. `unconditional_materialTwiceCappedGenus_atlas_le`:
   `materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)`
   with no extra hook hypotheses (`hGoodTransfer` / `hPuncturedLift` eliminated).
2. `unconditional_materialTwiceCappedGenus_punctureFilling_le`:
   the corresponding bound on the puncture-filled compactified surface `PunctureFilling φ`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section ClosedBallMerging

/-- Two intersecting closed Euclidean balls of radii `r₁, r₂ ≥ 0` are contained in a single
closed ball of radius `r₁ + r₂` (multiplier `= 1`, no blowup under repeated merging). -/
public theorem merge_two_closedBalls
    {c₁ c₂ : E2} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hmeet : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty) :
    ∃ c : E2, Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂ ⊆ Metric.closedBall c (r₁ + r₂) := by
  obtain ⟨z, hz₁, hz₂⟩ := hmeet
  have hd12 : dist c₁ c₂ ≤ r₁ + r₂ := by
    calc dist c₁ c₂ ≤ dist c₁ z + dist z c₂ := dist_triangle c₁ z c₂
      _ = dist z c₁ + dist z c₂ := by rw [dist_comm c₁ z]
      _ ≤ r₁ + r₂ := add_le_add (Metric.mem_closedBall.mp hz₁) (Metric.mem_closedBall.mp hz₂)
  by_cases hsum : r₁ + r₂ = 0
  · have h1 : r₁ = 0 := by linarith
    have h2 : r₂ = 0 := by linarith
    refine ⟨c₁, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, hsum]
    rcases hx with hx₁ | hx₂
    · rw [Metric.mem_closedBall, h1] at hx₁; exact hx₁
    · rw [Metric.mem_closedBall, h2] at hx₂
      calc dist x c₁ ≤ dist x c₂ + dist c₂ c₁ := dist_triangle _ _ _
        _ = dist x c₂ + dist c₁ c₂ := by rw [dist_comm c₂ c₁]
        _ ≤ 0 + 0 := add_le_add hx₂ (by linarith)
        _ = 0 := add_zero 0
  · have hpos : 0 < r₁ + r₂ := lt_of_le_of_ne (add_nonneg hr₁ hr₂) (Ne.symm hsum)
    let c : E2 := (r₁ / (r₁ + r₂)) • c₁ + (r₂ / (r₁ + r₂)) • c₂
    have hdc₁ : dist c₁ c = (r₂ / (r₁ + r₂)) * dist c₁ c₂ := by
      have heq : c₁ - c = (r₂ / (r₁ + r₂)) • (c₁ - c₂) := by
        dsimp only [c]
        have h1 : (1 : ℝ) = r₁ / (r₁ + r₂) + r₂ / (r₁ + r₂) := by
          field_simp [hpos.ne']
        calc c₁ - ((r₁ / (r₁ + r₂)) • c₁ + (r₂ / (r₁ + r₂)) • c₂)
            = ((r₁ / (r₁ + r₂)) + (r₂ / (r₁ + r₂))) • c₁ -
              ((r₁ / (r₁ + r₂)) • c₁ + (r₂ / (r₁ + r₂)) • c₂) := by rw [← h1, one_smul]
          _ = (r₂ / (r₁ + r₂)) • (c₁ - c₂) := by rw [add_smul, smul_sub]; abel
      rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr₂ hpos.le), ← dist_eq_norm]
    have hdc₂ : dist c₂ c = (r₁ / (r₁ + r₂)) * dist c₁ c₂ := by
      have heq : c₂ - c = (r₁ / (r₁ + r₂)) • (c₂ - c₁) := by
        dsimp only [c]
        have h1 : (1 : ℝ) = r₁ / (r₁ + r₂) + r₂ / (r₁ + r₂) := by
          field_simp [hpos.ne']
        calc c₂ - ((r₁ / (r₁ + r₂)) • c₁ + (r₂ / (r₁ + r₂)) • c₂)
            = ((r₁ / (r₁ + r₂)) + (r₂ / (r₁ + r₂))) • c₂ -
              ((r₁ / (r₁ + r₂)) • c₁ + (r₂ / (r₁ + r₂)) • c₂) := by rw [← h1, one_smul]
          _ = (r₁ / (r₁ + r₂)) • (c₂ - c₁) := by rw [add_smul, smul_sub]; abel
      rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr₁ hpos.le), ← dist_eq_norm, dist_comm]
    refine ⟨c, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall]
    rcases hx with hx₁ | hx₂
    · have hxc₁ := Metric.mem_closedBall.mp hx₁
      have hbd : dist c₁ c ≤ r₂ := by
        rw [hdc₁]
        calc (r₂ / (r₁ + r₂)) * dist c₁ c₂
            ≤ (r₂ / (r₁ + r₂)) * (r₁ + r₂) :=
              mul_le_mul_of_nonneg_left hd12 (div_nonneg hr₂ hpos.le)
          _ = r₂ := div_mul_cancel₀ r₂ hpos.ne'
      linarith [dist_triangle x c₁ c]
    · have hxc₂ := Metric.mem_closedBall.mp hx₂
      have hbd : dist c₂ c ≤ r₁ := by
        rw [hdc₂]
        calc (r₁ / (r₁ + r₂)) * dist c₁ c₂
            ≤ (r₁ / (r₁ + r₂)) * (r₁ + r₂) :=
              mul_le_mul_of_nonneg_left hd12 (div_nonneg hr₁ hpos.le)
          _ = r₁ := div_mul_cancel₀ r₁ hpos.ne'
      linarith [dist_triangle x c₂ c]

/-- Insert a single closed ball `(c, r)` into an already pairwise-disjoint list of closed balls,
merging transitively whenever it intersects any existing ball, without increasing the total sum
of radii. -/
private theorem insert_merge_closedBall (c : E2) (r : ℝ) (hr : 0 ≤ r) :
    ∀ (l : List (E2 × ℝ)),
      (∀ p ∈ l, 0 ≤ p.2) →
      l.Pairwise (fun p q ↦ Disjoint (Metric.closedBall p.1 p.2) (Metric.closedBall q.1 q.2)) →
      ∃ l' : List (E2 × ℝ),
        (∀ p ∈ l', 0 ≤ p.2) ∧
        l'.Pairwise (fun p q ↦ Disjoint (Metric.closedBall p.1 p.2) (Metric.closedBall q.1 q.2)) ∧
        Metric.closedBall c r ∪ (⋃ p ∈ l, Metric.closedBall p.1 p.2) ⊆
          ⋃ p ∈ l', Metric.closedBall p.1 p.2 ∧
        (l'.map Prod.snd).sum ≤ r + (l.map Prod.snd).sum := by
  classical
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing c r l with
  | ind n ih =>
    intro hnn hpw
    by_cases hhit : ∃ p ∈ l,
        (Metric.closedBall c r ∩ Metric.closedBall p.1 p.2).Nonempty
    · obtain ⟨p, hpm, hmeet⟩ := hhit
      have hrp : 0 ≤ p.2 := hnn p hpm
      obtain ⟨c', hc'⟩ := merge_two_closedBalls hr hrp hmeet
      let rest := l.erase p
      have hrest_nn : ∀ q ∈ rest, 0 ≤ q.2 := fun q hq ↦ hnn q (List.mem_of_mem_erase hq)
      have hrest_pw : rest.Pairwise
          (fun a b ↦ Disjoint (Metric.closedBall a.1 a.2) (Metric.closedBall b.1 b.2)) :=
        hpw.sublist (List.erase_sublist)
      have hlen_lt : rest.length < n := by
        rw [← hlen, List.length_erase_of_mem hpm]
        exact Nat.sub_lt (List.length_pos_of_mem hpm) Nat.one_pos
      obtain ⟨l', hl'_nn, hl'_pw, hl'_cov, hl'_sum⟩ :=
        ih rest.length hlen_lt c' (r + p.2) (add_nonneg hr hrp) rest rfl hrest_nn hrest_pw
      refine ⟨l', hl'_nn, hl'_pw, ?_, ?_⟩
      · intro x hx
        apply hl'_cov
        rcases hx with hxc | hxl
        · exact Or.inl (hc' (Or.inl hxc))
        · obtain ⟨q, hqm, hxq⟩ := mem_iUnion₂.mp hxl
          by_cases hqp : q = p
          · subst hqp; exact Or.inl (hc' (Or.inr hxq))
          · exact Or.inr (mem_iUnion₂.mpr ⟨q, (List.mem_erase_of_ne hqp).mpr hqm, hxq⟩)
      · have hsum_split : (l.map Prod.snd).sum = p.2 + (rest.map Prod.snd).sum := by
          have hperm := List.perm_cons_erase hpm
          simpa [rest] using (hperm.map Prod.snd).sum_eq
        linarith
    · push Not at hhit
      refine ⟨(c, r) :: l, ?_, ?_, ?_, ?_⟩
      · rintro q hq
        rcases List.mem_cons.mp hq with rfl | hql
        · exact hr
        · exact hnn q hql
      · refine List.pairwise_cons.mpr ⟨fun q hql ↦ ?_, hpw⟩
        rw [Set.disjoint_iff_inter_eq_empty]
        exact hhit q hql
      · intro x hx
        rcases hx with hxc | hxl
        · exact mem_iUnion₂.mpr ⟨(c, r), List.mem_cons_self, hxc⟩
        · obtain ⟨q, hqm, hxq⟩ := mem_iUnion₂.mp hxl
          exact mem_iUnion₂.mpr ⟨q, List.mem_cons_of_mem _ hqm, hxq⟩
      · simp

/-- Any finite list of closed Euclidean balls with nonnegative radii can be merged into a
pairwise-disjoint list of closed balls covering their union with total radius sum no larger
than the original sum. -/
public theorem exists_pairwise_disjoint_closedBalls_cover :
    ∀ (l : List (E2 × ℝ)),
      (∀ p ∈ l, 0 ≤ p.2) →
      ∃ l' : List (E2 × ℝ),
        (∀ p ∈ l', 0 ≤ p.2) ∧
        l'.Pairwise (fun p q ↦ Disjoint (Metric.closedBall p.1 p.2) (Metric.closedBall q.1 q.2)) ∧
        (⋃ p ∈ l, Metric.closedBall p.1 p.2) ⊆ (⋃ p ∈ l', Metric.closedBall p.1 p.2) ∧
        (l'.map Prod.snd).sum ≤ (l.map Prod.snd).sum
  | [], _ => ⟨[], by simp, List.Pairwise.nil, by simp, by simp⟩
  | (c, r) :: t, hnn => by
    have hr : 0 ≤ r := hnn (c, r) List.mem_cons_self
    have ht_nn : ∀ p ∈ t, 0 ≤ p.2 := fun p hp ↦ hnn p (List.mem_cons_of_mem _ hp)
    obtain ⟨t', ht'_nn, ht'_pw, ht'_cov, ht'_sum⟩ := exists_pairwise_disjoint_closedBalls_cover t ht_nn
    obtain ⟨l', hl'_nn, hl'_pw, hl'_cov, hl'_sum⟩ :=
      insert_merge_closedBall c r hr t' ht'_nn ht'_pw
    refine ⟨l', hl'_nn, hl'_pw, ?_, ?_⟩
    · intro x hx
      apply hl'_cov
      obtain ⟨q, hqm, hxq⟩ := mem_iUnion₂.mp hx
      rcases List.mem_cons.mp hqm with rfl | hqt
      · exact Or.inl hxq
      · exact Or.inr (ht'_cov (mem_iUnion₂.mpr ⟨q, hqt, hxq⟩))
    · simp only [List.map_cons, List.sum_cons]
      linarith

end ClosedBallMerging

section HalfSpaceClosedBallPush

/-- A smooth (`C^∞`) diffeomorphism of `E2` that is the identity outside `ball c R`, preserves
the closed half-space `{v | 0 ≤ v 0}`, and pushes the entire half-space strictly off the closed
ball `closedBall c ρ` whenever `0 ≤ ρ` and `16 * ρ < R`. -/
public theorem exists_inward_push_halfSpace0_closedBall
    (c : E2) (hc : c 0 = 0) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 < R) (hsmall : 16 * ρ < R) :
    ∃ g : E2 ≃ₜ E2,
      ContDiff ℝ ∞ g ∧
      ContDiff ℝ ∞ g.symm ∧
      (∀ v : E2, R ≤ ‖v - c‖ → g v = v) ∧
      (∀ v : E2, 0 ≤ v 0 → 0 ≤ (g v) 0) ∧
      (∀ v : E2, 0 ≤ v 0 → g v ∉ Metric.closedBall c ρ) := by
  let e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  by_cases hρ0 : ρ = 0
  · subst hρ0
    obtain ⟨g, hgs, hgsi, hgid, hgpres, hgav⟩ := exists_inward_push_halfSpace0 c hc hR
    refine ⟨g, hgs, hgsi, fun v hv ↦ hgid v (by linarith), hgpres, fun v hv hmem ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_le_zero] at hmem
    exact hgav v hv hmem
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    -- Choose a smooth radial bump function `b` with `b = 1` on `closedBall c (R/2)`
    -- and `tsupport b ⊆ ball c R`.
    let b : ContDiffBump c :=
      { rIn := R / 2
        rOut := R
        rIn_pos := half_pos hR
        rIn_lt_rOut := by linarith }
    have hb_smooth : ContDiff ℝ ∞ (b : E2 → ℝ) := b.contDiff
    have hbd_cont : Continuous (fun v : E2 ↦ ‖fderiv ℝ (b : E2 → ℝ) v‖) :=
      (hb_smooth.continuous_fderiv (by simp)).norm
    let B_lip : ℝ := sSup ((fun v : E2 ↦ ‖fderiv ℝ (b : E2 → ℝ) v‖) '' Metric.closedBall c R)
    have hB_bdd : BddAbove ((fun v : E2 ↦ ‖fderiv ℝ (b : E2 → ℝ) v‖) '' Metric.closedBall c R) :=
      ((isCompact_closedBall c R).image hbd_cont).bddAbove
    have hB_nn : 0 ≤ B_lip := by
      have hc_mem : ‖fderiv ℝ (b : E2 → ℝ) c‖ ∈
          (fun v : E2 ↦ ‖fderiv ℝ (b : E2 → ℝ) v‖) '' Metric.closedBall c R :=
        ⟨c, Metric.mem_closedBall_self hR.le, rfl⟩
      exact (norm_nonneg _).trans (le_csSup hB_bdd hc_mem)
    have hB_le : ∀ v : E2, ‖fderiv ℝ (b : E2 → ℝ) v‖ ≤ B_lip := by
      intro v
      by_cases hv : v ∈ Metric.closedBall c R
      · exact le_csSup hB_bdd ⟨v, hv, rfl⟩
      · have hzero : fderiv ℝ (b : E2 → ℝ) v = 0 := by
          have hev : (b : E2 → ℝ) =ᶠ[𝓝 v] 0 := by
            filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hv] with w hw
            exact b.zero_of_le_dist (by
              have : R < dist w c := by simpa [Metric.mem_closedBall, not_le] using hw
              exact this.le)
          exact (hev.fderiv_eq).trans (by simp)
        rw [hzero, norm_zero]
        exact hB_nn
    have hstep : ∀ δ : ℝ, 0 < δ → δ * B_lip ≤ 1 / 2 →
        ∃ g : E2 ≃ₜ E2,
          ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
          (∀ v : E2, R ≤ ‖v - c‖ → g v = v) ∧
          (∀ v : E2, 0 ≤ v 0 → v 0 ≤ (g v) 0) ∧
          (∀ v : E2, ‖v - c‖ ≤ R / 2 → (g v) 0 = v 0 + δ) ∧
          (∀ v : E2, ‖g v - v‖ ≤ δ) := by
      intro δ hδ hδB
      let f : E2 → E2 := fun v ↦ v + (δ * b v) • e0
      have hpert_smooth : ContDiff ℝ ∞ (fun v : E2 ↦ (δ * b v) • e0) :=
        ((contDiff_const (c := δ)).mul hb_smooth).smul contDiff_const
      have hf_smooth : ContDiff ℝ ∞ f := contDiff_id.add hpert_smooth
      have hpert_fderiv : ∀ v : E2, fderiv ℝ (fun w : E2 ↦ (δ * b w) • e0) v =
          (δ • fderiv ℝ (b : E2 → ℝ) v).smulRight e0 := fun v ↦ by
        have hb_d : DifferentiableAt ℝ (b : E2 → ℝ) v := hb_smooth.differentiable (by simp) v
        simpa [smul_eq_mul] using ((hb_d.hasFDerivAt.const_mul δ).smul_const e0).fderiv
      have hpert_norm : ∀ v : E2, ‖fderiv ℝ (fun w : E2 ↦ (δ * b w) • e0) v‖ ≤ 1 / 2 := by
        intro v
        rw [hpert_fderiv v]
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
        calc ‖(δ * fderiv ℝ (b : E2 → ℝ) v u) • e0‖
            = δ * |fderiv ℝ (b : E2 → ℝ) v u| := by
              rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
          _ ≤ δ * (‖fderiv ℝ (b : E2 → ℝ) v‖ * ‖u‖) := by
              gcongr; exact (fderiv ℝ (b : E2 → ℝ) v).le_opNorm u
          _ ≤ δ * (B_lip * ‖u‖) := by gcongr; exact hB_le v
          _ = (δ * B_lip) * ‖u‖ := by ring
          _ ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hδB (norm_nonneg u)
      have hpert_lip : LipschitzWith (1 / 2 : ℝ≥0) (fun v : E2 ↦ (δ * b v) • e0) := by
        refine lipschitzWith_of_nnNorm_fderiv_le (hpert_smooth.differentiable (by simp)) fun v ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        exact hpert_norm v
      have hcontr : ∀ w : E2, ContractingWith (1 / 2 : ℝ≥0) (fun v : E2 ↦ w - (δ * b v) • e0) := by
        intro w
        refine ⟨by norm_num, fun v₁ v₂ ↦ ?_⟩
        have hsub : (w - (δ * b v₁) • e0) - (w - (δ * b v₂) • e0) =
            -((δ * b v₁) • e0 - (δ * b v₂) • e0) := by abel
        have hed : edist (w - (δ * b v₁) • e0) (w - (δ * b v₂) • e0) =
            edist ((δ * b v₁) • e0) ((δ * b v₂) • e0) := by
          rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, hsub, eNorm_neg]
        rw [hed]
        exact hpert_lip v₁ v₂
      let finv : E2 → E2 := fun w ↦ (hcontr w).fixedPoint (fun v : E2 ↦ w - (δ * b v) • e0)
      have hf_finv : ∀ w, f (finv w) = w := by
        intro w
        have hfix : w - (δ * b (finv w)) • e0 = finv w := (hcontr w).fixedPoint_isFixedPt
        change finv w + (δ * b (finv w)) • e0 = w
        have := congrArg (fun u ↦ u + (δ * b (finv w)) • e0) hfix
        simpa [sub_add_cancel] using this.symm
      have hf_inj : Injective f := by
        intro v₁ v₂ h
        have hdist : dist ((δ * b v₁) • e0) ((δ * b v₂) • e0) ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
          simpa using hpert_lip.dist_le_mul v₁ v₂
        have heq : v₁ - v₂ = (δ * b v₂) • e0 - (δ * b v₁) • e0 := by
          have : v₁ + (δ * b v₁) • e0 = v₂ + (δ * b v₂) • e0 := h
          calc v₁ - v₂ = (v₁ + (δ * b v₁) • e0) - v₂ - (δ * b v₁) • e0 := by abel
            _ = (v₂ + (δ * b v₂) • e0) - v₂ - (δ * b v₁) • e0 := by rw [this]
            _ = (δ * b v₂) • e0 - (δ * b v₁) • e0 := by abel
        have hle : dist v₁ v₂ ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
          calc dist v₁ v₂ = ‖v₁ - v₂‖ := dist_eq_norm _ _
            _ = ‖(δ * b v₂) • e0 - (δ * b v₁) • e0‖ := by rw [heq]
            _ = dist ((δ * b v₁) • e0) ((δ * b v₂) • e0) := by rw [dist_comm, dist_eq_norm]
            _ ≤ (1 / 2 : ℝ) * dist v₁ v₂ := hdist
        exact dist_eq_zero.mp (by linarith [dist_nonneg (x := v₁) (y := v₂)])
      have hfinv_f : ∀ v, finv (f v) = v := fun v ↦ hf_inj (hf_finv (f v))
      have hfinv_lip : LipschitzWith 2 finv := by
        refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
        have h1 : f (finv w₁) = w₁ := hf_finv w₁
        have h2 : f (finv w₂) = w₂ := hf_finv w₂
        have hd : dist ((δ * b (finv w₁)) • e0) ((δ * b (finv w₂)) • e0) ≤
            (1 / 2 : ℝ) * dist (finv w₁) (finv w₂) := by
          simpa using hpert_lip.dist_le_mul (finv w₁) (finv w₂)
        have htri : dist (finv w₁) (finv w₂) ≤
            dist w₁ w₂ + dist ((δ * b (finv w₁)) • e0) ((δ * b (finv w₂)) • e0) := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have heq : finv w₁ - finv w₂ =
              (w₁ - w₂) - ((δ * b (finv w₁)) • e0 - (δ * b (finv w₂)) • e0) := by
            calc finv w₁ - finv w₂
                = (f (finv w₁) - (δ * b (finv w₁)) • e0) -
                  (f (finv w₂) - (δ * b (finv w₂)) • e0) := by simp [f]
              _ = (w₁ - w₂) - ((δ * b (finv w₁)) • e0 - (δ * b (finv w₂)) • e0) := by
                  rw [h1, h2]; abel
          rw [heq]
          exact norm_sub_le _ _
        have h2eq : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
        rw [h2eq]
        linarith
      let g : E2 ≃ₜ E2 :=
        { toFun := f
          invFun := finv
          left_inv := hfinv_f
          right_inv := hf_finv
          continuous_toFun := hf_smooth.continuous
          continuous_invFun := hfinv_lip.continuous }
      have hg_inv_smooth : ContDiff ℝ ∞ g.symm := by
        refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
        let v := g.symm w
        have hfd_inj : Injective (fderiv ℝ f v) := by
          intro u₁ u₂ hu
          have hd : fderiv ℝ f v (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
          have hfd_eq : fderiv ℝ f v =
              ContinuousLinearMap.id ℝ E2 + fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v :=
            ((hasFDerivAt_id v).add ((hpert_smooth.differentiable (by simp) v).hasFDerivAt)).fderiv
          have heval : (u₁ - u₂) + fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v (u₁ - u₂) = 0 := by
            simpa [hfd_eq] using hd
          have hneg : u₁ - u₂ = -(fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v (u₁ - u₂)) :=
            eq_neg_of_add_eq_zero_left heval
          have hle : ‖u₁ - u₂‖ ≤ (1 / 2) * ‖u₁ - u₂‖ := by
            calc ‖u₁ - u₂‖
                = ‖fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v (u₁ - u₂)‖ := by
                    conv_lhs => rw [hneg]
                    exact norm_neg _
              _ ≤ ‖fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v‖ * ‖u₁ - u₂‖ :=
                    (fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v).le_opNorm _
              _ ≤ (1 / 2) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right (hpert_norm v) (norm_nonneg _)
          exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u₁ - u₂)]))
        let L : E2 ≃L[ℝ] E2 :=
          LinearEquiv.toContinuousLinearEquiv
            (LinearEquiv.ofBijective (fderiv ℝ f v).toLinearMap
              ⟨hfd_inj, LinearMap.injective_iff_surjective.mp hfd_inj⟩)
        have hL_eq : (L : E2 →L[ℝ] E2) = fderiv ℝ f v := by ext u; rfl
        have hfd_at : HasFDerivAt f (L : E2 →L[ℝ] E2) v := by
          rw [hL_eq]; exact (hf_smooth.differentiable (by simp) v).hasFDerivAt
        have hstrict : HasStrictFDerivAt f (L : E2 →L[ℝ] E2) v :=
          (hf_smooth.contDiffAt (x := v)).hasStrictFDerivAt hfd_at (by simp)
        have hloc : ContDiffAt ℝ ∞ (hstrict.localInverse f L v) w := by
          rw [show w = f v from (hf_finv w).symm]
          exact (hf_smooth.contDiffAt (x := v)).to_localInverse (f := f) (f' := L) hfd_at (by simp)
        refine hloc.congr_of_eventuallyEq ?_
        have hmem := hstrict.eventually_left_inverse
        have hg_cont : ContinuousAt g.symm w := g.symm.continuous.continuousAt
        filter_upwards [hg_cont.eventually hmem] with u hu
        have h1 : hstrict.localInverse f L v (f (g.symm u)) = g.symm u := hu
        rw [show f (g.symm u) = u from hf_finv u] at h1
        exact h1.symm
      refine ⟨g, hf_smooth, hg_inv_smooth, ?_, ?_, ?_, ?_⟩
      · intro v hv
        have hb0 : b v = 0 := b.zero_of_le_dist (by simpa [dist_eq_norm] using hv)
        simp [g, f, hb0]
      · intro v _
        have h0 : (g v) 0 = v 0 + δ * b v := by simp [g, f, e0]
        rw [h0]
        have := mul_nonneg hδ.le (b.nonneg' v)
        linarith
      · intro v hv
        have hb1 : b v = 1 :=
          b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
        simp [g, f, e0, hb1]
      · intro v
        have : g v - v = (δ * b v) • e0 := by simp [g, f]
        rw [this, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hδ.le (b.nonneg' v))]
        exact mul_le_of_le_one_right hδ.le (b.le_one)
    -- Iterate `K` steps of size `δ = 2 * ρ / K` so `δ * B_lip ≤ 1 / 2`.
    let K : ℕ := max 1 (Nat.ceil (4 * ρ * B_lip))
    have hK_pos : 0 < K := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have hK_rpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    let δ : ℝ := 2 * ρ / (K : ℝ)
    have hδ_pos : 0 < δ := by positivity
    have hδB : δ * B_lip ≤ 1 / 2 := by
      have hK_ge : 4 * ρ * B_lip ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (4 * ρ * B_lip)))
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hK_rpos]
      linarith
    obtain ⟨g₁, hg₁_s, hg₁_si, hg₁_id, hg₁_mono, hg₁_shift, hg₁_move⟩ := hstep δ hδ_pos hδB
    have hpow_smooth : ∀ m : ℕ, ContDiff ℝ ∞ (g₁ ^ m) := by
      intro m
      induction m with
      | zero => exact contDiff_id
      | succ m ih =>
        rw [pow_succ']
        exact hg₁_s.comp ih
    have hpow_inv_smooth : ∀ m : ℕ, ContDiff ℝ ∞ ((g₁ ^ m).symm) := by
      intro m
      induction m with
      | zero => exact contDiff_id
      | succ m ih =>
        rw [pow_succ']
        exact ih.comp hg₁_si
    have hpow_id : ∀ m : ℕ, ∀ v : E2, R ≤ ‖v - c‖ → (g₁ ^ m) v = v := by
      intro m v hv
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ']
        change g₁ ((g₁ ^ m) v) = v
        rw [ih, hg₁_id v hv]
    have hpow_mono : ∀ m : ℕ, ∀ v : E2, 0 ≤ v 0 → v 0 ≤ ((g₁ ^ m) v) 0 := by
      intro m v hv
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [pow_succ']
        change v 0 ≤ (g₁ ((g₁ ^ m) v)) 0
        exact ih.trans (hg₁_mono ((g₁ ^ m) v) (hv.trans ih))
    have hpow_move : ∀ m : ℕ, ∀ v : E2, ‖(g₁ ^ m) v - v‖ ≤ (m : ℝ) * δ := by
      intro m v
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ']
        change ‖g₁ ((g₁ ^ m) v) - v‖ ≤ ((m + 1 : ℕ) : ℝ) * δ
        have htri : ‖g₁ ((g₁ ^ m) v) - v‖ ≤
            ‖g₁ ((g₁ ^ m) v) - (g₁ ^ m) v‖ + ‖(g₁ ^ m) v - v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h1 := hg₁_move ((g₁ ^ m) v)
        push_cast
        linarith
    have hpow_shift : ∀ m : ℕ, m ≤ K → ∀ v : E2, ‖v - c‖ ≤ R / 4 →
        ((g₁ ^ m) v) 0 = v 0 + (m : ℝ) * δ := by
      intro m hm v hv
      induction m with
      | zero => simp
      | succ m ih =>
        have hprev_in : ‖(g₁ ^ m) v - c‖ ≤ R / 2 := by
          have hmv : ‖(g₁ ^ m) v - v‖ ≤ 2 * ρ := by
            refine (hpow_move m v).trans ?_
            have hmk : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hm)
            calc (m : ℝ) * δ ≤ (K : ℝ) * (2 * ρ / (K : ℝ)) := by gcongr
              _ = 2 * ρ := mul_div_cancel₀ _ hK_rpos.ne'
          have htri : ‖(g₁ ^ m) v - c‖ ≤ ‖(g₁ ^ m) v - v‖ + ‖v - c‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          linarith
        rw [pow_succ']
        change (g₁ ((g₁ ^ m) v)) 0 = v 0 + ((m + 1 : ℕ) : ℝ) * δ
        rw [hg₁_shift ((g₁ ^ m) v) hprev_in, ih (Nat.le_of_succ_le hm)]
        push_cast; ring
    refine ⟨g₁ ^ K, hpow_smooth K, hpow_inv_smooth K, hpow_id K,
      fun v hv ↦ hv.trans (hpow_mono K v hv), ?_⟩
    intro v hv hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    by_cases hnear : ‖v - c‖ ≤ R / 4
    · have h0 : ((g₁ ^ K) v) 0 = v 0 + 2 * ρ := by
        calc ((g₁ ^ K) v) 0 = v 0 + (K : ℝ) * δ := hpow_shift K le_rfl v hnear
          _ = v 0 + (K : ℝ) * (2 * ρ / (K : ℝ)) := rfl
          _ = v 0 + 2 * ρ := by rw [mul_div_cancel₀ _ hK_rpos.ne']
      have hcoord : |((g₁ ^ K) v) 0 - c 0| ≤ ‖(g₁ ^ K) v - c‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le ((g₁ ^ K) v - c) (0 : Fin 2)
      rw [h0, hc, sub_zero, abs_of_nonneg (by linarith)] at hcoord
      linarith
    · push Not at hnear
      have hmv : ‖(g₁ ^ K) v - v‖ ≤ 2 * ρ := by
        refine (hpow_move K v).trans ?_
        rw [show (K : ℝ) * δ = 2 * ρ from mul_div_cancel₀ _ hK_rpos.ne']
      have htri : ‖v - c‖ ≤ ‖(g₁ ^ K) v - c‖ + ‖(g₁ ^ K) v - v‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub v ((g₁ ^ K) v) c
        rw [norm_sub_rev v ((g₁ ^ K) v)] at this
        linarith
      linarith

end HalfSpaceClosedBallPush

section CompSetHausdorffCloseness

variable {M E : Type*}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Testing vague convergence with a `ContDiffBump` yields an eventual upper bound on a closed
ball from a strict upper bound on a slightly larger closed ball. -/
public theorem vague_eventually_closedBall_lt
    {μ : ℕ → Measure E} {ν : Measure E}
    [∀ k, IsFiniteMeasureOnCompacts (μ k)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueMeasureTendsto μ atTop ν)
    {x₀ : E} {R R' c : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hν : ν (Metric.closedBall x₀ R') < ENNReal.ofReal c) :
    ∀ᶠ k in atTop, μ k (Metric.closedBall x₀ R) < ENNReal.ofReal c := by
  let b : ContDiffBump x₀ :=
    { rIn := R
      rOut := R'
      rIn_pos := hR
      rIn_lt_rOut := hRR' }
  have hbc : HasCompactSupport (b : E → ℝ) := b.hasCompactSupport
  have hcont : Continuous (b : E → ℝ) := b.continuous
  have hν_fin : ν (Metric.closedBall x₀ R') ≠ ⊤ :=
    (isCompact_closedBall x₀ R').measure_lt_top.ne
  have hν_int : ∫ x, b x ∂ν < c := by
    have hle : ∫ x, b x ∂ν ≤ ν.real (Metric.closedBall x₀ R') := by
      have hind_int : Integrable ((Metric.closedBall x₀ R').indicator (fun _ : E ↦ (1 : ℝ))) ν := by
        rw [integrable_indicator_iff measurableSet_closedBall]
        exact integrableOn_const (hs := hν_fin)
      calc ∫ x, b x ∂ν
          ≤ ∫ x, (Metric.closedBall x₀ R').indicator (fun _ : E ↦ (1 : ℝ)) x ∂ν := by
            refine integral_mono (hcont.integrable_of_hasCompactSupport hbc) hind_int fun x ↦ ?_
            by_cases hx : x ∈ Metric.closedBall x₀ R'
            · simp only [Set.indicator_of_mem hx]; exact b.le_one
            · simp only [Set.indicator_of_notMem hx]
              have : R' < dist x x₀ := by simpa [Metric.mem_closedBall, not_le] using hx
              rw [b.zero_of_le_dist this.le]
        _ = ν.real (Metric.closedBall x₀ R') := by
            simp [integral_indicator_const _ measurableSet_closedBall]
    have hc_pos : 0 < c := by
      by_contra hle0
      push Not at hle0
      rw [ENNReal.ofReal_of_nonpos hle0] at hν
      exact not_lt_bot hν
    have hlt_real : ν.real (Metric.closedBall x₀ R') < c := by
      rw [measureReal_def]
      exact (ENNReal.toReal_lt_toReal hν_fin ENNReal.ofReal_ne_top).mpr hν
        |>.trans_eq (ENNReal.toReal_ofReal hc_pos.le)
    linarith
  have ht := h b hcont hbc
  filter_upwards [ht.eventually (Iio_mem_nhds hν_int)] with k hk
  have hμ_fin : μ k (Metric.closedBall x₀ R) ≠ ⊤ :=
    (isCompact_closedBall x₀ R).measure_lt_top.ne
  have hμ_ge : (μ k).real (Metric.closedBall x₀ R) ≤ ∫ x, b x ∂(μ k) := by
    have hind_int : Integrable ((Metric.closedBall x₀ R).indicator (fun _ : E ↦ (1 : ℝ))) (μ k) := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const (hs := hμ_fin)
    calc (μ k).real (Metric.closedBall x₀ R)
        = ∫ x, (Metric.closedBall x₀ R).indicator (fun _ : E ↦ (1 : ℝ)) x ∂(μ k) := by
            simp [integral_indicator_const _ measurableSet_closedBall]
      _ ≤ ∫ x, b x ∂(μ k) := by
          refine integral_mono hind_int (hcont.integrable_of_hasCompactSupport hbc) fun x ↦ ?_
          by_cases hx : x ∈ Metric.closedBall x₀ R
          · simp only [Set.indicator_of_mem hx]; rw [b.one_of_mem_closedBall hx]
          · simp only [Set.indicator_of_notMem hx]; exact b.nonneg' x
  have hlt : (μ k).real (Metric.closedBall x₀ R) < c := hμ_ge.trans_lt hk
  calc μ k (Metric.closedBall x₀ R)
      = ENNReal.ofReal ((μ k).real (Metric.closedBall x₀ R)) := by
          rw [measureReal_def, ENNReal.ofReal_toReal hμ_fin]
    _ < ENNReal.ofReal c := by
          refine ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt measureReal_nonneg hlt) |>.mpr hlt

/-- For a sequence of surface slices `S' k` whose curvature energy converges vaguely to `Λ`,
if `D.compSet i k` is eventually closed and open inside `pos⁻¹(D.atlas.U i)`, and
`closedBall x₀ (r + η) ⊆ D.atlas.U i` has `Λ`-mass strictly less than `ENNReal.ofReal (1 / 4)`,
then eventually every point of `D.compSet i k` mapping into `closedBall x₀ r` lies within
distance `η` of `D.atlas.D i`. -/
public theorem compSet_eventually_close_to_D
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    (hΛ_vague : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    (i : D.atlas.ι) [IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D.sheetVarifold i))]
    {x₀ : E} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hsubU : Metric.closedBall x₀ (r + η) ⊆ D.atlas.U i)
    (hΛ_small : Λ (Metric.closedBall x₀ (r + η)) < ENNReal.ofReal (1 / 4)) :
    ∀ᶠ k in atTop, ∀ m ∈ D.compSet i k,
      (S (D.diag k)).position m ∈ Metric.closedBall x₀ r →
      ∃ z ∈ D.atlas.D i, dist ((S (D.diag k)).position m) z < η := by
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, ∃ m ∈ D.compSet i k,
      (S (D.diag k)).position m ∈ Metric.closedBall x₀ r ∧
      ∀ z ∈ D.atlas.D i, η ≤ dist ((S (D.diag k)).position m) z := by
    simpa [Filter.Frequently, not_forall, not_exists, not_lt] using hnot
  obtain ⟨_, hEmb⟩ := D.eventually_embedded_compSet i
  have hΛ_ev : ∀ᶠ k in atTop,
      (S (D.diag k)).curvatureEnergyMeasure (Metric.closedBall x₀ (r + η / 2)) <
        ENNReal.ofReal (1 / 4) := by
    let : ∀ k, IsFiniteMeasureOnCompacts (S (D.diag k)).curvatureEnergyMeasure :=
      fun k ↦ (S (D.diag k)).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
    exact vague_eventually_closedBall_lt hΛ_vague (by linarith) (by linarith) hΛ_small
  have hEmb_ev : ∀ᶠ k in atTop,
      IsClosed (D.compSet i k) ∧
      IsOpen (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U i) ∧
      (S (D.diag k)).curvatureEnergyMeasure (Metric.closedBall x₀ (r + η / 2)) <
        ENNReal.ofReal (1 / 4) := by
    filter_upwards [hEmb.2, hΛ_ev] with k hk1 hk2
    exact ⟨hk1.1, hk1.2.1, hk2⟩
  have hfreq_good : ∃ᶠ k in atTop,
      IsClosed (D.compSet i k) ∧
      IsOpen (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U i) ∧
      (S (D.diag k)).curvatureEnergyMeasure (Metric.closedBall x₀ (r + η / 2)) <
        ENNReal.ofReal (1 / 4) ∧
      ∃ m ∈ D.compSet i k,
        (S (D.diag k)).position m ∈ Metric.closedBall x₀ r ∧
        ∀ z ∈ D.atlas.D i, η ≤ dist ((S (D.diag k)).position m) z := by
    exact (hfreq.and_eventually hEmb_ev).mono fun k ⟨hex, h1, h2, h3⟩ ↦ ⟨h1, h2, h3, hex⟩
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq_good
  choose m_seq hm_comp hm_in hm_far using fun n ↦ (hφ n).2.2.2
  let y_seq : ℕ → E := fun n ↦ (S (D.diag (φ n))).position (m_seq n)
  obtain ⟨y_lim, hy_lim_in, ψ, hψ_mono, hy_tend⟩ :=
    (isCompact_closedBall x₀ r).tendsto_subseq (fun n ↦ hm_in n)
  have hy_lim_far : ∀ z ∈ D.atlas.D i, η ≤ dist y_lim z := by
    intro z hz
    have ht : Tendsto (fun l ↦ dist (y_seq (ψ l)) z) atTop (𝓝 (dist y_lim z)) :=
      hy_tend.dist tendsto_const_nhds
    exact ge_of_tendsto ht (Eventually.of_forall fun l ↦ hm_far (ψ l) z hz)
  have hρ_pos : 0 < η / 4 := by linarith
  have hlow_ev : ∀ᶠ l in atTop,
      (Real.pi / 2) * (η / 4) ^ 2 ≤
        (S (D.diag (φ (ψ l)))).area.real
          (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
            Metric.ball y_lim (η / 2)) := by
    filter_upwards [hy_tend.eventually (Metric.ball_mem_nhds y_lim hρ_pos)] with l hl
    let k := φ (ψ l)
    let Sk := S (D.diag k)
    let Uk := D.compSet i k ∩ Sk.position ⁻¹' D.atlas.U i
    let yl := y_seq (ψ l)
    have hball_sub : Metric.closedBall yl (η / 4) ⊆ Metric.closedBall x₀ (r + η / 2) := by
      intro w hw
      rw [Metric.mem_closedBall]
      have h1 := Metric.mem_closedBall.mp hw
      have h2 := Metric.mem_closedBall.mp (hm_in (ψ l))
      linarith [dist_triangle w yl x₀]
    have hball_sub_lim : Metric.ball yl (η / 4) ⊆ Metric.ball y_lim (η / 2) := by
      intro w hw
      rw [Metric.mem_ball]
      have h1 := Metric.mem_ball.mp hw
      have h2 : dist yl y_lim < η / 4 := Metric.mem_ball.mp hl
      linarith [dist_triangle w yl y_lim]
    have hball_subU : Metric.closedBall yl (η / 4) ⊆ D.atlas.U i :=
      hball_sub.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hsubU)
    have hUk_open : IsOpen Uk := (hφ (ψ l)).2.1
    have hK_comp : IsCompact (Uk ∩ Sk.position ⁻¹' Metric.closedBall yl (η / 4)) := by
      have heq : Uk ∩ Sk.position ⁻¹' Metric.closedBall yl (η / 4) =
          D.compSet i k ∩ Sk.position ⁻¹' Metric.closedBall yl (η / 4) := by
        ext x; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, hball_subU h3⟩, h3⟩
      rw [heq]
      exact (Sk.proper.isCompact_preimage (isCompact_closedBall yl (η / 4))).of_isClosed_subset
        ((hφ (ψ l)).1.inter (Metric.isClosed_closedBall.preimage Sk.proper.continuous))
        inter_subset_right
    have hmult := ProperImmersedSurfaceSlice.local_multiplicity_bound (S := Sk) hUk_open hK_comp
      hρ_pos (η := 1 / 4) (by norm_num) (by norm_num)
    have hcard_ge : (1 : ℝ) ≤ (Nat.card ↥(Uk ∩ Sk.position ⁻¹' {yl}) : ℝ) := by
      let := ((Sk.finite_position_fiber yl).subset
        (show Uk ∩ Sk.position ⁻¹' {yl} ⊆ _ from inter_subset_right)).to_subtype
      have hne : Nonempty ↥(Uk ∩ Sk.position ⁻¹' {yl}) :=
        ⟨⟨m_seq (ψ l), ⟨hm_comp (ψ l), hball_subU (Metric.mem_closedBall_self hρ_pos.le)⟩, rfl⟩⟩
      exact_mod_cast Nat.card_pos (α := ↥(Uk ∩ Sk.position ⁻¹' {yl}))
    have hE_le : (∫ x in Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4),
        ‖Sk.meanCurvature x‖ ^ 2 ∂Sk.area) ≤ 1 / 2 := by
      have hmeas_le := Sk.meanCurvatureEnergyMeasure_le_two_curvatureEnergyMeasure
      have hsub : Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4) ⊆
          Sk.position ⁻¹' Metric.closedBall x₀ (r + η / 2) :=
        inter_subset_right.trans (preimage_mono (Metric.ball_subset_closedBall.trans hball_sub))
      have h2 : Sk.curvatureEnergyMeasure (Metric.closedBall x₀ (r + η / 2)) <
          ENNReal.ofReal (1 / 4) := (hφ (ψ l)).2.2.1
      have h3 : Sk.meanCurvatureEnergyMeasure (Metric.closedBall x₀ (r + η / 2)) ≤
          ENNReal.ofReal (1 / 2) := by
        calc Sk.meanCurvatureEnergyMeasure (Metric.closedBall x₀ (r + η / 2))
            ≤ ((2 : ℝ≥0∞) • Sk.curvatureEnergyMeasure) (Metric.closedBall x₀ (r + η / 2)) :=
                hmeas_le _
          _ = (2 : ℝ≥0∞) * Sk.curvatureEnergyMeasure (Metric.closedBall x₀ (r + η / 2)) := by simp
          _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) := by gcongr
          _ = ENNReal.ofReal (2 * (1 / 4)) := by
                rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num)]
          _ = ENNReal.ofReal (1 / 2) := by norm_num
      have hmc_eq : Sk.meanCurvatureEnergyMeasure (Metric.closedBall x₀ (r + η / 2)) =
          ∫⁻ x in Sk.position ⁻¹' Metric.closedBall x₀ (r + η / 2),
            ENNReal.ofReal (‖Sk.meanCurvature x‖ ^ 2) ∂Sk.area :=
        Sk.meanCurvatureEnergyMeasure_apply Metric.isClosed_closedBall.measurableSet
      have hlint : ∫⁻ x in Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4),
          ENNReal.ofReal (‖Sk.meanCurvature x‖ ^ 2) ∂Sk.area ≤ ENNReal.ofReal (1 / 2) :=
        (lintegral_mono_set hsub).trans (hmc_eq ▸ h3)
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Sk.continuous_meanCurvature.norm.pow 2).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have hdiv : (Real.pi / 2) ≤ Sk.area.real (Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4)) /
        (η / 4) ^ 2 := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h1 : (3 / 4 : ℝ) * Real.pi ≤ (1 - 1 / 4) * (Real.pi *
          ↑(Nat.card ↥(Uk ∩ Sk.position ⁻¹' {yl}))) := by nlinarith
      linarith
    have harea_ge : (Real.pi / 2) * (η / 4) ^ 2 ≤
        Sk.area.real (Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4)) :=
      (le_div_iff₀ (sq_pos_of_pos hρ_pos)).mp hdiv
    have hfin_lim : Sk.area (D.compSet i k ∩ Sk.position ⁻¹' Metric.ball y_lim (η / 2)) ≠ ⊤ := by
      let _ : IsFiniteMeasureOnCompacts Sk.area := Sk.area_compact_finite
      exact ne_top_of_le_ne_top
        (Sk.proper.isCompact_preimage (isCompact_closedBall y_lim (η / 2))).measure_lt_top.ne
        (measure_mono (inter_subset_right.trans (preimage_mono Metric.ball_subset_closedBall)))
    exact harea_ge.trans (measureReal_mono
      (inter_subset_inter inter_subset_left (preimage_mono hball_sub_lim)) hfin_lim)
  have hmass_zero : surfaceVarifoldMass (D.sheetVarifold i)
      (Metric.closedBall y_lim (3 * η / 4)) = 0 := by
    have hdisj : Disjoint (Metric.closedBall y_lim (3 * η / 4)) (D.atlas.D i) := by
      refine disjoint_left.mpr fun z hz hD ↦ ?_
      have h1 : dist z y_lim ≤ 3 * η / 4 := Metric.mem_closedBall.mp hz
      have h2 : η ≤ dist y_lim z := hy_lim_far z hD
      rw [dist_comm] at h1
      linarith
    rw [D.D_eq_support i] at hdisj
    have hsub : Metric.closedBall y_lim (3 * η / 4) ⊆
        (surfaceVarifoldMass (D.sheetVarifold i)).supportᶜ :=
      fun z hz hsup ↦ disjoint_left.mp hdisj hz hsup
    exact measure_mono_null hsub Measure.measure_compl_support
  have hmass_vague : VagueMeasureTendsto
      (fun k ↦ surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k)))
      atTop (surfaceVarifoldMass (D.sheetVarifold i)) := by
    have hshift := (D.tendsto_compSet i).surfaceVarifoldMass
    intro f hf hfc
    have ht := hshift f hf hfc
    rw [← tendsto_add_atTop_iff_nat (D.tailIdx i)]
    simpa [Nat.add_comm] using ht
  have hmass_apply : ∀ (k : ℕ) {B : Set E}, MeasurableSet B →
      surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k)) B =
        (S (D.diag k)).area (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' B) := by
    intro k B hB
    rw [ProperImmersedSurfaceSlice.mass_partVarifold,
      Measure.map_apply (S (D.diag k)).proper.continuous.measurable hB,
      Measure.restrict_apply ((S (D.diag k)).proper.continuous.measurable hB), inter_comm]
  let c_pos : ℝ := (Real.pi / 2) * (η / 4) ^ 2
  have hc_pos : 0 < c_pos := by positivity
  have hup_ev : ∀ᶠ k in atTop,
      surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k))
        (Metric.closedBall y_lim (η / 2)) < ENNReal.ofReal c_pos := by
    let : ∀ k, IsFiniteMeasureOnCompacts
        (surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k))) := fun k ↦ by
      refine ⟨fun K hK ↦ ?_⟩
      rw [hmass_apply k hK.isClosed.measurableSet]
      let := (S (D.diag k)).area_compact_finite
      exact lt_of_le_of_lt (measure_mono inter_subset_right)
        ((S (D.diag k)).proper.isCompact_preimage hK).measure_lt_top
    exact vague_eventually_closedBall_lt hmass_vague (R := η / 2) (R' := 3 * η / 4)
      (by linarith) (by linarith)
      (by rw [hmass_zero]; exact ENNReal.ofReal_pos.mpr hc_pos)
  have hup_sub : ∀ᶠ l in atTop,
      (S (D.diag (φ (ψ l)))).area
        (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
          Metric.ball y_lim (η / 2)) < ENNReal.ofReal c_pos := by
    have hsub_tend : Tendsto (fun l ↦ φ (ψ l)) atTop atTop :=
      (hφ_mono.comp hψ_mono).tendsto_atTop
    filter_upwards [hsub_tend.eventually hup_ev] with l hl
    refine lt_of_le_of_lt ?_ hl
    rw [hmass_apply (φ (ψ l)) measurableSet_closedBall]
    exact measure_mono (inter_subset_inter_right _ (preimage_mono Metric.ball_subset_closedBall))
  obtain ⟨l, hlo, hhi⟩ := (hlow_ev.and hup_sub).exists
  have hfin_l : (S (D.diag (φ (ψ l)))).area
      (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
        Metric.ball y_lim (η / 2)) ≠ ⊤ :=
    ne_top_of_lt (hhi.trans_le le_top)
  have hlo' : ENNReal.ofReal c_pos ≤ (S (D.diag (φ (ψ l)))).area
      (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
        Metric.ball y_lim (η / 2)) := by
    calc ENNReal.ofReal c_pos
        ≤ ENNReal.ofReal ((S (D.diag (φ (ψ l)))).area.real
            (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
              Metric.ball y_lim (η / 2))) := ENNReal.ofReal_le_ofReal hlo
      _ = _ := by rw [measureReal_def, ENNReal.ofReal_toReal hfin_l]
  exact not_lt_of_ge hlo' hhi

end CompSetHausdorffCloseness

section BoundaryClosedBallPush

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] [IsManifold IP ∞ X]

omit [IsManifold IP ∞ X] in
/-- Push a compact smooth subsurface `S` strictly off a closed ball `closedBall c ρ` inside
a boundary half-space extended chart `ψ := extChartAt (𝓡∂ 2) ps`, preserving `twiceEulerDefect`
and fixing every point outside `ψ.source ∩ ψ⁻¹(ball c (R / 2))`. -/
public theorem exists_subsurface_avoiding_closedBall_on_halfSpace0
    (S : CompactSmoothSubsurface X ∞) (ps : S.carrier)
    (c : E2) (hc_bdry : c 0 = 0) {ρ R : ℝ}
    (hρ : 0 ≤ ρ) (hR : 0 < R) (hsmall : 16 * ρ < R)
    (hsub_target :
      letI := S.atlas
      ∀ v : E2, 0 ≤ v 0 → ‖v - c‖ < 2 * R → v ∈ (extChartAt (𝓡∂ 2) ps).target) :
    ∃ S₁ : CompactSmoothSubsurface X ∞,
      S₁.carrier ⊆ S.carrier ∧
      (letI := S.atlas
       ∀ x : S.carrier, x ∈ (extChartAt (𝓡∂ 2) ps).source →
         ‖extChartAt (𝓡∂ 2) ps x - c‖ ≤ ρ → x.val ∉ S₁.carrier) ∧
      (letI := S.atlas
       ∀ x : S.carrier, ¬(x ∈ (extChartAt (𝓡∂ 2) ps).source ∧
         ‖extChartAt (𝓡∂ 2) ps x - c‖ < R) → x.val ∈ S₁.carrier) ∧
      S₁.twiceEulerDefect = S.twiceEulerDefect := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.atlas
  let _ : IsManifold (𝓡∂ 2) ∞ S.carrier := S.isManifold_carrier
  let ψ := extChartAt (𝓡∂ 2) ps
  have hrange_eq : range (𝓡∂ 2) = {v : E2 | 0 ≤ v 0} := by
    ext v; constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hv; exact ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨g, hg_smooth, _, hg_id, hg_pres, hg_avoid⟩ :=
    exists_inward_push_halfSpace0_closedBall c hc_bdry hρ hR hsmall
  have hg_ball : ∀ v : E2, ‖v - c‖ < R → ‖g v - c‖ < R := by
    intro v hv
    by_contra hge
    push Not at hge
    have heq : g (g v) = g v := hg_id (g v) hge
    have : g v = v := g.injective heq
    rw [this] at hge
    linarith
  have hψ_nonneg : ∀ x ∈ ψ.source, 0 ≤ (ψ x) 0 := fun x hx ↦ by
    have : ψ x ∈ range (𝓡∂ 2) := extChartAt_target_subset_range ps (ψ.map_source hx)
    rwa [hrange_eq] at this
  let hfun : S.carrier → S.carrier := fun x ↦
    if hx : x ∈ ψ.source ∧ ‖ψ x - c‖ < R then ψ.symm (g (ψ x)) else x
  have hhfun_eq_id : ∀ x : S.carrier, ¬ (x ∈ ψ.source ∧ ‖ψ x - c‖ < R) → hfun x = x :=
    fun x hx ↦ dite_eq_right hx
  have hhfun_gx_mem : ∀ x : S.carrier, x ∈ ψ.source → ‖ψ x - c‖ < R → g (ψ x) ∈ ψ.target :=
    fun x hx1 hx2 ↦ hsub_target (g (ψ x)) (hg_pres (ψ x) (hψ_nonneg x hx1))
      ((hg_ball (ψ x) hx2).trans (by linarith))
  have hhfun_avoid_ball : ∀ x : S.carrier, ∀ y : S.carrier,
      y ∈ ψ.source → ‖ψ y - c‖ ≤ ρ → hfun x ≠ y := by
    intro x y hy1 hy2 heq
    by_cases hx : x ∈ ψ.source ∧ ‖ψ x - c‖ < R
    · simp only [hfun, dite_eq_left hx] at heq
      have hgv_mem : g (ψ x) ∈ ψ.target := hhfun_gx_mem x hx.1 hx.2
      have hgy : g (ψ x) = ψ y := by
        calc g (ψ x) = ψ (ψ.symm (g (ψ x))) := (ψ.right_inv hgv_mem).symm
          _ = ψ y := congrArg ψ heq
      refine hg_avoid (ψ x) (hψ_nonneg x hx.1) ?_
      rw [hgy, Metric.mem_closedBall, dist_eq_norm]
      exact hy2
    · simp only [hfun, dite_eq_right hx] at heq
      subst heq
      exact hx ⟨hy1, by linarith⟩
  have hhfun_inj : Injective hfun := by
    intro x y hxy
    by_cases hx : x ∈ ψ.source ∧ ‖ψ x - c‖ < R
    · by_cases hy : y ∈ ψ.source ∧ ‖ψ y - c‖ < R
      · simp only [hfun, dite_eq_left hx, dite_eq_left hy] at hxy
        have hg_eq : g (ψ x) = g (ψ y) := by
          have := congrArg ψ hxy
          rwa [ψ.right_inv (hhfun_gx_mem x hx.1 hx.2),
               ψ.right_inv (hhfun_gx_mem y hy.1 hy.2)] at this
        exact ψ.injOn hx.1 hy.1 (g.injective hg_eq)
      · simp only [hfun, dite_eq_left hx, dite_eq_right hy] at hxy
        have hgx_mem := hhfun_gx_mem x hx.1 hx.2
        have hy_src : y ∈ ψ.source := hxy ▸ ψ.map_target hgx_mem
        have hψy : ψ y = g (ψ x) := by rw [← hxy, ψ.right_inv hgx_mem]
        exact (hy ⟨hy_src, by rw [hψy]; exact hg_ball (ψ x) hx.2⟩).elim
    · by_cases hy : y ∈ ψ.source ∧ ‖ψ y - c‖ < R
      · simp only [hfun, dite_eq_right hx, dite_eq_left hy] at hxy
        have hgy_mem := hhfun_gx_mem y hy.1 hy.2
        have hx_src : x ∈ ψ.source := hxy.symm ▸ ψ.map_target hgy_mem
        have hψx : ψ x = g (ψ y) := by rw [hxy, ψ.right_inv hgy_mem]
        exact (hx ⟨hx_src, by rw [hψx]; exact hg_ball (ψ y) hy.2⟩).elim
      · simpa only [hfun, dite_eq_right hx, dite_eq_right hy] using hxy
  have hhfun_smooth : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ hfun := by
    intro x
    by_cases hx : x ∈ ψ.source ∧ ‖ψ x - c‖ < 2 * R
    · have hopen_ball : IsOpen (ψ.source ∩ ψ ⁻¹' Metric.ball c (2 * R)) :=
        (continuousOn_extChartAt ps).isOpen_inter_preimage (isOpen_extChartAt_source ps) Metric.isOpen_ball
      have hx_open : x ∈ ψ.source ∩ ψ ⁻¹' Metric.ball c (2 * R) :=
        ⟨hx.1, by simpa [Metric.mem_ball, dist_eq_norm] using hx.2⟩
      have hev : hfun =ᶠ[𝓝 x] fun z ↦ ψ.symm (g (ψ z)) := by
        filter_upwards [hopen_ball.mem_nhds hx_open] with z ⟨hz1, _⟩
        by_cases hlt : ‖ψ z - c‖ < R
        · exact dite_eq_left ⟨hz1, hlt⟩
        · push Not at hlt
          change (if hx : z ∈ ψ.source ∧ ‖ψ z - c‖ < R then ψ.symm (g (ψ z)) else z) =
            ψ.symm (g (ψ z))
          rw [dite_eq_right (by rintro ⟨_, h⟩; linarith), hg_id (ψ z) hlt, ψ.left_inv hz1]
      have hgx_mem : g (ψ x) ∈ ψ.target :=
        hsub_target (g (ψ x)) (hg_pres (ψ x) (hψ_nonneg x hx.1)) (by
          by_cases hlt : ‖ψ x - c‖ < R
          · exact (hg_ball (ψ x) hlt).trans (by linarith)
          · push Not at hlt; rw [hg_id (ψ x) hlt]; exact hx.2)
      have hψ_smooth : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ ψ ψ.source x :=
        (contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := ps) x
          (by simpa [ψ, extChartAt] using hx.1)).mono (by simp [ψ, extChartAt])
      have hψs_smooth : ContMDiffWithinAt 𝓘(ℝ, E2) (𝓡∂ 2) ∞ ψ.symm ψ.target (g (ψ x)) :=
        contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (x := ps) (g (ψ x)) hgx_mem
      have hmaps : MapsTo (fun z ↦ g (ψ z)) (ψ.source ∩ ψ ⁻¹' Metric.ball c (2 * R)) ψ.target := by
        rintro z ⟨hz1, hz2⟩
        have hz_lt : ‖ψ z - c‖ < 2 * R := by simpa [Metric.mem_ball, dist_eq_norm] using hz2
        exact hsub_target (g (ψ z)) (hg_pres (ψ z) (hψ_nonneg z hz1)) (by
          by_cases hlt : ‖ψ z - c‖ < R
          · exact (hg_ball (ψ z) hlt).trans (by linarith)
          · push Not at hlt; rw [hg_id (ψ z) hlt]; exact hz_lt)
      have hgψ_smooth : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun z ↦ g (ψ z))
          (ψ.source ∩ ψ ⁻¹' Metric.ball c (2 * R)) x :=
        hg_smooth.contMDiff.contMDiffAt.comp_contMDiffWithinAt x (hψ_smooth.mono inter_subset_left)
      have hcompW : ContMDiffWithinAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun z ↦ ψ.symm (g (ψ z)))
          (ψ.source ∩ ψ ⁻¹' Metric.ball c (2 * R)) x :=
        hψs_smooth.comp x hgψ_smooth hmaps
      have hcomp : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun z ↦ ψ.symm (g (ψ z))) x :=
        hcompW.contMDiffAt (hopen_ball.mem_nhds hx_open)
      exact hcomp.congr_of_eventuallyEq hev
    · have hclosed : IsClosed (ψ.source ∩ ψ ⁻¹' Metric.closedBall c R) := by
        have hK : IsCompact (Metric.closedBall c R ∩ range (𝓡∂ 2)) :=
          (isCompact_closedBall c R).inter_right
            (by rw [hrange_eq]; exact isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous)
        have hK_sub : Metric.closedBall c R ∩ range (𝓡∂ 2) ⊆ ψ.target := fun v ⟨hv1, hv2⟩ ↦
          hsub_target v (by rwa [hrange_eq] at hv2) (by
            have : ‖v - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv1
            linarith)
        have hpre : ψ.source ∩ ψ ⁻¹' Metric.closedBall c R =
            ψ.symm '' (Metric.closedBall c R ∩ range (𝓡∂ 2)) := by
          ext z; constructor
          · rintro ⟨hz1, hz2⟩
            exact ⟨ψ z, ⟨hz2, extChartAt_target_subset_range ps (ψ.map_source hz1)⟩, ψ.left_inv hz1⟩
          · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
            have hvt : v ∈ ψ.target := hK_sub ⟨hv1, hv2⟩
            exact ⟨ψ.map_target hvt, by
              change ψ (ψ.symm v) ∈ Metric.closedBall c R
              rw [ψ.right_inv hvt]; exact hv1⟩
        rw [hpre]
        exact (hK.image_of_continuousOn ((continuousOn_extChartAt_symm ps).mono hK_sub)).isClosed
      have hx_not : x ∉ ψ.source ∩ ψ ⁻¹' Metric.closedBall c R := by
        rintro ⟨hx1, hx2⟩
        have : ‖ψ x - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx2
        exact hx ⟨hx1, by linarith⟩
      have hev : hfun =ᶠ[𝓝 x] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hx_not] with z hz
        apply hhfun_eq_id
        rintro ⟨hz1, hz2⟩
        exact hz ⟨hz1, by simpa [Metric.mem_closedBall, dist_eq_norm] using hz2.le⟩
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let emb : S.carrier → X := fun x ↦ (hfun x).val
  have hemb_inj : Injective emb := Subtype.val_injective.comp hhfun_inj
  have hemb_cont : Continuous emb := continuous_subtype_val.comp hhfun_smooth.continuous
  have _ : CompactSpace S.carrier := isCompact_iff_compactSpace.mp S.isCompact_carrier
  let K₁ : Set X := range emb
  have hK₁_compact : IsCompact K₁ := isCompact_range hemb_cont
  have hK₁_sub : K₁ ⊆ S.carrier := by rintro _ ⟨x, rfl⟩; exact (hfun x).property
  let e_emb : IsClosedEmbedding emb := hemb_cont.isClosedEmbedding hemb_inj
  let e : K₁ ≃ₜ S.carrier := (IsEmbedding.toHomeomorph e_emb.isEmbedding).symm
  let atlas₁ : ChartedSpace (EuclideanHalfSpace 2) K₁ := chartedSpaceOfHomeomorph e S.atlas
  have hMan₁ : @IsManifold ℝ _ E2 _ _ (EuclideanHalfSpace 2) _ (𝓡∂ 2) ∞ K₁ _ atlas₁ :=
    isManifold_of_homeomorph (𝓡∂ 2) ∞ e S.atlas S.isManifold_carrier
  have hSmooth₁ :
      letI := atlas₁
      ContMDiff (𝓡∂ 2) IP ∞ (Subtype.val : K₁ → X) := by
    let _ : ChartedSpace (EuclideanHalfSpace 2) K₁ := atlas₁
    intro y
    have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (e : K₁ → S.carrier) y := by
      rw [contMDiffAt_iff]
      refine ⟨e.continuous.continuousAt, ?_⟩
      have heq : EqOn (extChartAt (𝓡∂ 2) (e y) ∘ e ∘ (extChartAt (𝓡∂ 2) y).symm) id
          (extChartAt (𝓡∂ 2) y).target := by
        intro z hz
        have hzr : z ∈ range (𝓡∂ 2) := by
          simpa [extChartAt, OpenPartialHomeomorph.extend_target] using hz.1
        have hzt : (𝓡∂ 2).symm z ∈ (S.atlas.chartAt (e y)).target := by
          have hz' : z ∈ ((chartAt (EuclideanHalfSpace 2) y).extend (𝓡∂ 2)).target := hz
          rw [OpenPartialHomeomorph.extend_target] at hz'
          have h1 : (𝓡∂ 2).symm z ∈
              (e.toOpenPartialHomeomorph.trans (S.atlas.chartAt (e y))).target := hz'.1
          simpa [OpenPartialHomeomorph.trans_target] using h1
        change (𝓡∂ 2) ((S.atlas.chartAt (e y))
          (e (e.symm ((S.atlas.chartAt (e y)).symm ((𝓡∂ 2).symm z))))) = z
        rw [e.apply_symm_apply, (S.atlas.chartAt (e y)).right_inv hzt, (𝓡∂ 2).right_inv hzr]
      have hnhds : (extChartAt (𝓡∂ 2) y).target ∈ 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) y y) :=
        extChartAt_target_mem_nhdsWithin y
      exact contDiffWithinAt_id.congr_of_eventuallyEq
        (Eventually.mono hnhds fun z hz ↦ heq hz)
        (heq (mem_extChartAt_target y))
    have hcomp := (S.smooth_inclusion (hfun (e y))).comp y ((hhfun_smooth (e y)).comp y h1)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    have hz : e.symm (e z) = z := e.symm_apply_apply z
    change z.val = (hfun (e z)).val
    exact (congrArg Subtype.val hz).symm
  have hLC₁ :
      letI := atlas₁
      LocallyConnectedSpace ((𝓡∂ 2).boundary K₁) := by
    let _ := atlas₁
    let hb := boundaryHomeomorph_of_homeomorph e S.atlas
    have : LocallyConnectedSpace ((𝓡∂ 2).boundary S.carrier) := S.locallyConnected_boundary
    exact Topology.IsOpenEmbedding.locallyConnectedSpace (f := hb) hb.isOpenEmbedding
  let S₁ : CompactSmoothSubsurface X ∞ := ⟨K₁, hK₁_compact, atlas₁, hMan₁, hSmooth₁, hLC₁⟩
  refine ⟨S₁, hK₁_sub, ?_, ?_, ?_⟩
  · intro y hy1 hy2 ⟨x, hx⟩
    exact hhfun_avoid_ball x y hy1 hy2 (Subtype.ext hx)
  · intro x hx
    exact ⟨x, congrArg Subtype.val (hhfun_eq_id x hx)⟩
  · exact (twiceEulerDefect_eq_of_homeomorph S S₁ e.symm
      (boundaryHomeomorph_of_homeomorph e S.atlas).symm).symm

end BoundaryClosedBallPush

section InteriorClosedBallExcision

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] [IsManifold IP ∞ X]

/-- Smooth (`C^∞`) radial expansion on `E2 \ {c}` that equals the identity outside `ball c R`,
and pushes every point with `r₀ ≤ ‖v - c‖` strictly outside `closedBall c ρ`, whenever
`0 < r₀ < ρ` and `4 * ρ < R`. -/
public theorem exists_radial_expansion_off_closedBall
    (c : E2) {r₀ ρ R : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ < ρ) (hR : 4 * ρ < R) :
    ∃ g : E2 → E2,
      ContDiffOn ℝ ∞ g {c}ᶜ ∧
      InjOn g {c}ᶜ ∧
      (∀ v : E2, R ≤ ‖v - c‖ → g v = v) ∧
      (∀ v : E2, r₀ ≤ ‖v - c‖ → ρ < ‖g v - c‖) := by
  let A : ℝ := r₀ ^ 2
  let B : ℝ := R ^ 2
  have hA_pos : 0 < A := sq_pos_of_pos hr₀
  have hR_pos : 0 < R := by linarith
  have hB_gt : 16 * ρ ^ 2 < B := by dsimp [B]; nlinarith
  have hA_lt_B8 : A < B / 8 := by dsimp [A, B]; nlinarith
  -- Smooth bump `b` on `ℝ` with `b = 1` on `[B/4, 3*B/4]` and `b = 0` outside `(B/8, 7*B/8)`.
  let b : ContDiffBump (B / 2) :=
    { rIn := B / 4
      rOut := 3 * B / 8
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hb_smooth : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb_cont : Continuous (b : ℝ → ℝ) := hb_smooth.continuous
  let h : ℝ → ℝ := fun t ↦ t + (1 / 2 : ℝ) * ∫ s in t..B, b s
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (1 - (1 / 2 : ℝ) * b t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ ∫ s in B..x, b s) (b t) t :=
      intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable _ _)
        (hb_cont.stronglyMeasurableAtFilter _ _) hb_cont.continuousAt
    have h2 : HasDerivAt (fun x : ℝ ↦ ∫ s in x..B, b s) (-b t) t := by
      have heq : (fun x : ℝ ↦ ∫ s in x..B, b s) = fun x : ℝ ↦ -(∫ s in B..x, b s) := by
        ext x; exact intervalIntegral.integral_symm B x
      rw [heq]; exact h1.neg
    have h3 : HasDerivAt (fun x : ℝ ↦ x + (1 / 2 : ℝ) * ∫ s in x..B, b s)
        (1 + (1 / 2 : ℝ) * (-b t)) t :=
      (hasDerivAt_id t).add (h2.const_mul (1 / 2 : ℝ))
    have h4 : (1 : ℝ) + (1 / 2 : ℝ) * (-b t) = 1 - (1 / 2 : ℝ) * b t := by ring
    rwa [h4] at h3
  have hh_deriv_eq : deriv h = fun t : ℝ ↦ 1 - (1 / 2 : ℝ) * b t := by
    ext t; exact (hh_deriv t).deriv
  have hh_smooth : ContDiff ℝ ∞ h := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hh_deriv t).differentiableAt, ?_⟩
    rw [hh_deriv_eq]
    exact contDiff_const.sub (contDiff_const.mul hb_smooth)
  have hh_strictMono : StrictMono h := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    rw [hh_deriv_eq]
    linarith [b.le_one (x := t)]
  have hh_id : ∀ t : ℝ, B ≤ t → h t = t := by
    intro t ht
    have hz : ∫ s in t..B, b s = 0 := by
      have hsymm : ∫ s in t..B, b s = -(∫ s in B..t, b s) :=
        intervalIntegral.integral_symm B t
      rw [hsymm]
      have : ∫ s in B..t, b s = 0 := by
        have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (0 : ℝ)) (Set.uIcc B t) := by
          intro s hs
          rw [uIcc_of_le ht] at hs
          refine b.zero_of_le_dist ?_
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          dsimp [b]; linarith [hs.1]
        rw [intervalIntegral.integral_congr heq]
        simp
      simp [this]
    simp [h, hz]
  have hh_pos : ∀ t : ℝ, 0 < t → 0 < h t := by
    intro t ht
    by_cases hle : t ≤ B
    · have hint_nn : 0 ≤ ∫ s in t..B, b s :=
        intervalIntegral.integral_nonneg hle (fun s _ ↦ b.nonneg)
      dsimp [h]; linarith
    · push Not at hle; rw [hh_id t hle.le]; exact ht
  have hh_at_A : ρ ^ 2 < h A := by
    have hAB : A ≤ B := by linarith
    have hmid : ∫ s in (B / 4)..(3 * B / 4), b s = B / 2 := by
      have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) (Set.uIcc (B / 4) (3 * B / 4)) := by
        intro s hs
        rw [uIcc_of_le (by linarith)] at hs
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp [b]; constructor <;> linarith [hs.1, hs.2]
      rw [intervalIntegral.integral_congr heq]
      simp; ring
    have hsplit : ∫ s in A..B, b s ≥ ∫ s in (B / 4)..(3 * B / 4), b s := by
      have h1 : ∫ s in A..B, b s = (∫ s in A..(B / 4), b s) +
          (∫ s in (B / 4)..(3 * B / 4), b s) + (∫ s in (3 * B / 4)..B, b s) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)]
      have hnn1 : 0 ≤ ∫ s in A..(B / 4), b s :=
        intervalIntegral.integral_nonneg (by linarith) (fun s _ ↦ b.nonneg)
      have hnn2 : 0 ≤ ∫ s in (3 * B / 4)..B, b s :=
        intervalIntegral.integral_nonneg (by linarith) (fun s _ ↦ b.nonneg)
      linarith
    dsimp [h]
    linarith
  let g : E2 → E2 := fun v ↦
    c + (Real.sqrt (h (‖v - c‖ ^ 2)) / ‖v - c‖) • (v - c)
  have hnorm_g : ∀ v : E2, v ≠ c → ‖g v - c‖ = Real.sqrt (h (‖v - c‖ ^ 2)) := by
    intro v hv
    have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
    have hhp : 0 ≤ h (‖v - c‖ ^ 2) := (hh_pos _ (sq_pos_of_pos hn)).le
    simp only [g, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hn.le)]
    exact div_mul_cancel₀ _ hn.ne'
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · -- Smooth on `{c}ᶜ`
    intro v hv
    have hne : v - c ≠ 0 := sub_ne_zero.mpr hv
    have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr hne
    have hsq_smooth : ContDiffAt ℝ ∞ (fun w : E2 ↦ ‖w - c‖ ^ 2) v := by
      have : (fun w : E2 ↦ ‖w - c‖ ^ 2) = fun w ↦ inner ℝ (w - c) (w - c) := by
        ext w; exact (real_inner_self_eq_norm_sq _).symm
      rw [this]
      exact (contDiffAt_id.sub contDiffAt_const).inner ℝ (contDiffAt_id.sub contDiffAt_const)
    have hnorm_smooth : ContDiffAt ℝ ∞ (fun w : E2 ↦ ‖w - c‖) v := by
      have : (fun w : E2 ↦ ‖w - c‖) = fun w ↦ Real.sqrt (‖w - c‖ ^ 2) := by
        ext w; exact (Real.sqrt_sq (norm_nonneg _)).symm
      rw [this]
      exact hsq_smooth.sqrt (sq_pos_of_pos hn).ne'
    have hnum_smooth : ContDiffAt ℝ ∞ (fun w : E2 ↦ Real.sqrt (h (‖w - c‖ ^ 2))) v :=
      (hh_smooth.contDiffAt.comp v hsq_smooth).sqrt (hh_pos _ (sq_pos_of_pos hn)).ne'
    exact (contDiffAt_const.add
      ((hnum_smooth.div hnorm_smooth hn.ne').smul
        (contDiffAt_id.sub contDiffAt_const))).contDiffWithinAt
  · -- Injective on `{c}ᶜ`
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : ‖v₁ - c‖ = ‖v₂ - c‖ := by
      have hn : ‖g v₁ - c‖ = ‖g v₂ - c‖ := congrArg (fun x ↦ ‖x - c‖) heq
      rw [hnorm_g v₁ hv₁, hnorm_g v₂ hv₂] at hn
      have hp1 : 0 ≤ h (‖v₁ - c‖ ^ 2) := (hh_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv₁)))).le
      have hp2 : 0 ≤ h (‖v₂ - c‖ ^ 2) := (hh_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv₂)))).le
      have hsq : h (‖v₁ - c‖ ^ 2) = h (‖v₂ - c‖ ^ 2) := by
        calc h (‖v₁ - c‖ ^ 2) = Real.sqrt (h (‖v₁ - c‖ ^ 2)) ^ 2 := (Real.sq_sqrt hp1).symm
          _ = Real.sqrt (h (‖v₂ - c‖ ^ 2)) ^ 2 := by rw [hn]
          _ = h (‖v₂ - c‖ ^ 2) := Real.sq_sqrt hp2
      have hsq' : ‖v₁ - c‖ ^ 2 = ‖v₂ - c‖ ^ 2 := hh_strictMono.injective hsq
      nlinarith [norm_nonneg (v₁ - c), norm_nonneg (v₂ - c)]
    have hn_pos : 0 < ‖v₁ - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv₁)
    have hfac_ne : Real.sqrt (h (‖v₁ - c‖ ^ 2)) / ‖v₁ - c‖ ≠ 0 :=
      div_ne_zero (Real.sqrt_ne_zero'.mpr (hh_pos _ (sq_pos_of_pos hn_pos))) hn_pos.ne'
    have hsub : (Real.sqrt (h (‖v₁ - c‖ ^ 2)) / ‖v₁ - c‖) • (v₁ - c) =
        (Real.sqrt (h (‖v₁ - c‖ ^ 2)) / ‖v₁ - c‖) • (v₂ - c) := by
      have := congrArg (fun x ↦ x - c) heq
      simpa only [g, add_sub_cancel_left, h1] using this
    exact sub_left_injective (smul_right_injective E2 hfac_ne hsub)
  · -- Identity outside `ball c R`
    intro v hv
    have hv_ne : v ≠ c := by intro heq; subst heq; simp at hv; linarith
    have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)
    have hB_le : B ≤ ‖v - c‖ ^ 2 := by dsimp [B]; nlinarith
    simp only [g, hh_id _ hB_le, Real.sqrt_sq hn.le, div_self hn.ne', one_smul, add_sub_cancel]
  · -- Pushes `{r₀ ≤ ‖v - c‖}` strictly outside `closedBall c ρ`
    intro v hv
    have hv_ne : v ≠ c := by intro heq; subst heq; simp at hv; linarith
    rw [hnorm_g v hv_ne]
    have hsq : A ≤ ‖v - c‖ ^ 2 := by dsimp [A]; nlinarith
    have hlt : ρ ^ 2 < h (‖v - c‖ ^ 2) := lt_of_lt_of_le hh_at_A (hh_strictMono.monotone hsq)
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (h (‖v - c‖ ^ 2)) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt

end InteriorClosedBallExcision

end LeanGeometry.Ilmanen1995

