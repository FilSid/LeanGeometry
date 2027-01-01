module

public import LeanGeometry.Ilmanen1995.RegularBandCollar
public import LeanGeometry.Ilmanen1995.SupportedHomotopy
public import LeanGeometry.Ilmanen1995.SmallVerticalHomotopy
import LeanGeometry.Ilmanen1995.MovingLevelComparison
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! # Adjusting moving radial cuts in a regular band

Fix the collar and the velocity bound before choosing the perturbation and its
cut radius. Positivity of the perturbed radial velocity is needed only where
the perturbed curve meets the moving sphere.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IL" => 𝓘(ℝ, Fin 1 → ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {N E : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [T2Space N]
    [IsManifold IP ∞ N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {y : E} {a b u v r : ℝ}

/-- Control every track in the ambient metric of the reference immersion.
The displacement tolerance is fixed before the choice of moving level. -/
public theorem IsRegularRadiusWindow.exists_small_supported_band_adjustment
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) (hr : r ∈ Ioo u v) {τ : ℝ} (hτ : 0 < τ) :
    let f := fun z ↦ dist (G z) y ^ 2 - r ^ 2
    let B := {x : N // dist (G x) y ^ 2 = r ^ 2}
    ∃ w > 0, u ^ 2 ≤ r ^ 2 - w ∧ r ^ 2 + w ≤ v ^ 2 ∧
      ∃ ε > 0, 2 * ε ≤ w ∧ ∃ L > 0, ∃ C : B → ℝ → N,
        (∀ x, ContMDiff IR IP ∞ (C x)) ∧ (∀ x, C x 0 = x.val) ∧
        (∀ x t, |t| < w →
          dist (G (C x t)) y ^ 2 = r ^ 2 + t ∧ ‖G (C x t) - y‖ ≤ v ∧
          ‖deriv (G ∘ C x) t‖ ≤ L ∧ deriv (fun s ↦ dist (G (C x s)) y ^ 2) t = 1) ∧
        ∀ δ : ℝ, |δ| < ε → ∀ g : N → ℝ,
          (∀ z, |f z| < w → ContMDiffAt IP IR ∞ g z) →
          (∀ x t, |t| < w → g (C x t) = δ → 0 < deriv (fun s ↦ g (C x s)) t) →
          (∀ z, 2 * ε ≤ |f z| → |g z - f z| < ε) →
          ∃ Φ : Diffeomorph IP IP N N ∞,
            HasSmallSupportedHomotopy Φ {z | |f z| ≤ w / 2} G τ ∧
            (∀ z, w / 2 < |f z| → Φ z = z ∧ Φ.symm z = z) ∧
            (∀ z, g (Φ z) < δ ↔ f z < δ) ∧ (∀ z, f (Φ.symm z) < δ ↔ g z < δ) ∧
            (∀ z, g (Φ z) = δ ↔ f z = δ) ∧ (∀ z, f (Φ.symm z) = δ ↔ g z = δ) := by
  intro f B
  obtain ⟨w, hw, hl, hu', hc⟩ := H.exists_band_collar hG hu hr
  refine ⟨w, hw, hl, hu', ?_⟩
  rcases hc with hem | ⟨_, _, _, C, hsource, _, hzero, hcoord, hC, himage⟩
  · have hmiss (z : N) : w ≤ |f z| := le_of_not_gt fun h ↦
      Set.notMem_empty z (hem ▸ (show z ∈ {z | |dist (G z) y ^ 2 - r ^ 2| < w} from h))
    have hB (x : B) : False := by
      have hz := hmiss x
      rw [show f x = 0 from sub_eq_zero.mpr x.property, abs_zero] at hz
      exact hw.not_ge hz
    refine ⟨w / 2, half_pos hw, by rw [two_mul, add_halves], 1, one_pos,
      fun x _ ↦ x.val, fun _ ↦ contMDiff_const, fun _ ↦ rfl, fun x ↦ (hB x).elim, ?_⟩
    intro δ hδ g _ _ herr
    have hs (z : N) : (g z < δ ↔ f z < δ) ∧ (g z = δ ↔ f z = δ) := by
      obtain ⟨h₁, h₂⟩ := abs_lt.mp hδ
      obtain ⟨h₃, h₄⟩ := abs_lt.mp (herr z (by rw [two_mul, add_halves]; exact hmiss z))
      rcases le_abs.mp (hmiss z) with h | h
      · have hg : δ < g z := by linarith
        have hf : δ < f z := by linarith
        exact ⟨iff_of_false hg.not_gt hf.not_gt, iff_of_false hg.ne' hf.ne'⟩
      · have hg : g z < δ := by linarith
        have hf : f z < δ := by linarith
        exact ⟨iff_of_true hg hf, iff_of_false hg.ne hf.ne⟩
    exact ⟨Diffeomorph.refl IP N ∞, HasSmallSupportedHomotopy.id _ G hτ,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun z ↦ (hs z).1,
      fun z ↦ (hs z).1.symm, fun z ↦ (hs z).2, fun z ↦ (hs z).2.symm⟩
  have hnorm (x : B) (t : ℝ) (ht : |t| < w) : f (C (x, t)) = t := by
    simp only [f, hcoord x t ht, add_sub_cancel_left]
  obtain ⟨η, hη, hmatch⟩ := exists_small_supported_adjustment_moving_sublevels C hw hsource.ge
    (p := f) (fun x t ht ↦ hnorm x t (abs_lt.mpr ht)) ⟨w, hw, by
      intro z hz
      rw [himage _ (Subset.refl _)] at hz
      exact le_of_not_gt fun h ↦ hz (abs_lt.mp h)⟩ hG.continuous.continuousOn hτ
  let ε := min η (w / 2)
  have hε : ε ≤ η := min_le_left _ _
  have hεw : 2 * ε ≤ w := by linarith [show ε ≤ w / 2 from min_le_right _ _]
  have hGC : ContMDiff ((IL).prod IR) 𝓘(ℝ, E) 1 (G ∘ C) := (hG.comp hC).of_le (by simp)
  have hK : IsCompact ((univ : Set B) ×ˢ Icc (-w) w) := isCompact_univ.prod isCompact_Icc
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hGC.continuous_deriv_prodMk.continuousOn
  refine ⟨ε, lt_min hη (half_pos hw), hεw, max L 1, one_pos.trans_le (le_max_right _ _),
    fun x t ↦ C (x, t), fun _ ↦ hC.comp (contMDiff_const.prodMk contMDiff_id), hzero, ?_, ?_⟩
  · intro x t ht
    have he : (fun s ↦ dist (G (C (x, s))) y ^ 2) =ᶠ[𝓝 t] fun s ↦ r ^ 2 + s :=
      (isOpen_Ioo.eventually_mem (abs_lt.mp ht)).mono fun s hs ↦ hcoord x s (abs_lt.mpr hs)
    refine ⟨hcoord x t ht, ?_, (hL (x, t) ⟨mem_univ _, abs_le.mp ht.le⟩).trans
      (le_max_left _ _), ?_⟩
    · rw [← dist_eq_norm]
      apply (sq_le_sq₀ dist_nonneg (hu.trans H.lt.le)).mp
      rw [hcoord x t ht]
      exact (add_le_add_right (abs_lt.mp ht).2.le _).trans hu'
    · rw [he.deriv_eq, deriv_const_add, deriv_id'']
  intro δ hδ g hg hd herr
  obtain ⟨Φ, hhom, hfix, hm⟩ := hmatch δ (hδ.trans_le hε) g (by
    intro x t ht
    have ht' := abs_lt.mpr (show -w < t ∧ t < w from ht)
    exact (hg _ (by rwa [hnorm x t ht'])).comp (x, t) (hC (x, t)))
    (fun x t ht ↦ hd x t (abs_lt.mpr ht))
    (fun z hz ↦ (herr z (le_trans (by linarith) hz)).trans_le hε)
  refine ⟨Φ, hhom.mono ?_, ?_, hm⟩
  · rw [himage _ (Icc_subset_Ioo (neg_lt_neg (half_lt_self hw)) (half_lt_self hw))]
    exact fun _ hz ↦ abs_le.mpr hz
  intro z hz
  apply hfix
  rw [himage _ (Icc_subset_Ioo (neg_lt_neg (half_lt_self hw)) (half_lt_self hw))]
  exact fun h ↦ hz.not_ge (abs_le.mpr h)
/-- Smooth curves at unit squared-distance speed in a fixed band, with a
uniform ambient speed bound. For all small changes of level, match the
sublevels and exact levels of a perturbation by an ambient diffeomorphism.
Both directions fix the complement of the closed middle half of the band. -/
public theorem IsRegularRadiusWindow.exists_supported_band_adjustment
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) (hr : r ∈ Ioo u v) :
    let f := fun z ↦ dist (G z) y ^ 2 - r ^ 2
    let B := {x : N // dist (G x) y ^ 2 = r ^ 2}
    ∃ w > 0, u ^ 2 ≤ r ^ 2 - w ∧ r ^ 2 + w ≤ v ^ 2 ∧
      ∃ ε > 0, 2 * ε ≤ w ∧ ∃ L > 0, ∃ C : B → ℝ → N,
        (∀ x, ContMDiff IR IP ∞ (C x)) ∧ (∀ x, C x 0 = x.val) ∧
        (∀ x t, |t| < w →
          dist (G (C x t)) y ^ 2 = r ^ 2 + t ∧ ‖G (C x t) - y‖ ≤ v ∧
          ‖deriv (G ∘ C x) t‖ ≤ L ∧ deriv (fun s ↦ dist (G (C x s)) y ^ 2) t = 1) ∧
        ∀ δ : ℝ, |δ| < ε → ∀ g : N → ℝ,
          (∀ z, |f z| < w → ContMDiffAt IP IR ∞ g z) →
          (∀ x t, |t| < w → g (C x t) = δ → 0 < deriv (fun s ↦ g (C x s)) t) →
          (∀ z, 2 * ε ≤ |f z| → |g z - f z| < ε) →
          ∃ Φ : Diffeomorph IP IP N N ∞,
            HasSupportedHomotopy Φ {z | |f z| ≤ w / 2} ∧
            (∀ z, w / 2 < |f z| → Φ z = z ∧ Φ.symm z = z) ∧
            (∀ z, g (Φ z) < δ ↔ f z < δ) ∧ (∀ z, f (Φ.symm z) < δ ↔ g z < δ) ∧
            (∀ z, g (Φ z) = δ ↔ f z = δ) ∧ (∀ z, f (Φ.symm z) = δ ↔ g z = δ) := by
  obtain ⟨w, hw, hl, hu', ε, he, hew, L, hL, C, hc, hzero, hcoord, h⟩ :=
    H.exists_small_supported_band_adjustment hG hu hr zero_lt_one
  refine ⟨w, hw, hl, hu', ε, he, hew, L, hL, C, hc, hzero, hcoord, ?_⟩
  intro δ hδ g hg hd herr
  obtain ⟨Φ, hhom, hrest⟩ := h δ hδ g hg hd herr
  exact ⟨Φ, hhom.supported, hrest⟩

/-- The moving band comparison without the homotopy. -/
public theorem IsRegularRadiusWindow.exists_band_adjustment
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) (hr : r ∈ Ioo u v) :
    let f := fun z ↦ dist (G z) y ^ 2 - r ^ 2
    let B := {x : N // dist (G x) y ^ 2 = r ^ 2}
    ∃ w > 0, u ^ 2 ≤ r ^ 2 - w ∧ r ^ 2 + w ≤ v ^ 2 ∧
      ∃ ε > 0, 2 * ε ≤ w ∧ ∃ L > 0, ∃ C : B → ℝ → N,
        (∀ x, ContMDiff IR IP ∞ (C x)) ∧ (∀ x, C x 0 = x.val) ∧
        (∀ x t, |t| < w →
          dist (G (C x t)) y ^ 2 = r ^ 2 + t ∧ ‖G (C x t) - y‖ ≤ v ∧
          ‖deriv (G ∘ C x) t‖ ≤ L ∧ deriv (fun s ↦ dist (G (C x s)) y ^ 2) t = 1) ∧
        ∀ δ : ℝ, |δ| < ε → ∀ g : N → ℝ,
          (∀ z, |f z| < w → ContMDiffAt IP IR ∞ g z) →
          (∀ x t, |t| < w → g (C x t) = δ → 0 < deriv (fun s ↦ g (C x s)) t) →
          (∀ z, 2 * ε ≤ |f z| → |g z - f z| < ε) →
          ∃ Φ : Diffeomorph IP IP N N ∞,
            (∀ z, w / 2 < |f z| → Φ z = z ∧ Φ.symm z = z) ∧
            (∀ z, g (Φ z) < δ ↔ f z < δ) ∧ (∀ z, f (Φ.symm z) < δ ↔ g z < δ) ∧
            (∀ z, g (Φ z) = δ ↔ f z = δ) ∧ (∀ z, f (Φ.symm z) = δ ↔ g z = δ) := by
  intro f B
  obtain ⟨w, hw, hl, hu', ε, hε, hew, L, hL, C, hC, h0, hc, hmatch⟩ :=
    H.exists_supported_band_adjustment hG hu hr
  refine ⟨w, hw, hl, hu', ε, hε, hew, L, hL, C, hC, h0, hc, ?_⟩
  intro δ hδ g hg hd herr
  obtain ⟨Φ, _, hΦ⟩ := hmatch δ hδ g hg hd herr
  exact ⟨Φ, hΦ⟩

end LeanGeometry.Ilmanen1995
