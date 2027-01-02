module

import LeanGeometry.Ilmanen1995.RegularBandAdjustment
import LeanGeometry.Ilmanen1995.NormalLiftVelocity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Util.AssertNoSorry

/-! # Matching a material radial cut after disk replacements -/

namespace LeanGeometryTests.IlmanenRegularBandAdjustment

open LeanGeometry.Ilmanen1995 Filter Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {N E : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [T2Space N]
    [IsManifold IP ∞ N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {y : E} {a b u v r : ℝ}

example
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
            (∀ z, g (Φ z) = δ ↔ f z = δ) ∧ (∀ z, f (Φ.symm z) = δ ↔ g z = δ) :=
  H.exists_supported_band_adjustment hG hu hr

example {τ : ℝ} (hτ : 0 < τ)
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
            HasSmallSupportedHomotopy Φ {z | |f z| ≤ w / 2} G τ ∧
            (∀ z, w / 2 < |f z| → Φ z = z ∧ Φ.symm z = z) ∧
            (∀ z, g (Φ z) < δ ↔ f z < δ) ∧ (∀ z, f (Φ.symm z) < δ ↔ g z < δ) ∧
            (∀ z, g (Φ z) = δ ↔ f z = δ) ∧ (∀ z, f (Φ.symm z) = δ ↔ g z = δ) :=
  H.exists_small_supported_band_adjustment hG hu hr hτ

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [FiniteDimensional ℝ E]

-- The material lift needs a retraction estimate only off the disks. Their
-- images avoid the chosen sphere, so no estimate on their velocities is used.
example (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) (hr : r ∈ Ioo u v) :
    let f := fun z ↦ dist (G z) y ^ 2 - r ^ 2
    ∃ w > 0, ∃ ε > 0, ∃ L > 0, ∀ R : ℝ, 0 < R → |R ^ 2 - r ^ 2| < ε →
      ∀ (X : ProperImmersedSurfaceSlice M E), ContMDiff IP 𝓘(ℝ, E) ∞ X.position →
      ∀ Φ : N → M, (∀ z, |f z| < w → ContMDiffAt IP IP ∞ Φ z) →
      ∀ ζ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 2 → 4 * (ζ + v * ρ) * L < 1 →
      ∀ D : ι → Set N,
        (∀ i, ∀ z ∈ D i, dist (X.position (Φ z)) y ≠ R) →
        (∀ z, |f z| < w → z ∉ ⋃ i, D i →
          dist (X.position (Φ z)) (G z) < ζ ∧
          ∃ A : E → E, DifferentiableAt ℝ A (X.position (Φ z)) ∧
            A ∘ X.position ∘ Φ =ᶠ[𝓝 z] G ∧
            ‖fderiv ℝ A (X.position (Φ z)) - (X.tangentPlane (Φ z)).val‖ ≤ ρ) →
        (∀ z, 2 * ε ≤ |f z| →
          (dist (X.position (Φ z)) y + dist (G z) y) * dist (X.position (Φ z)) (G z) < ε) →
        ∃ e : Diffeomorph IP IP N N ∞,
          (∀ z, w / 2 < |f z| → e z = z ∧ e.symm z = z) ∧
          (∀ z, dist (X.position (Φ (e z))) y < R ↔ dist (G z) y < R) ∧
          (∀ z, dist (G (e.symm z)) y < R ↔ dist (X.position (Φ z)) y < R) ∧
          (∀ z, dist (X.position (Φ (e z))) y = R ↔ dist (G z) y = R) ∧
          (∀ z, dist (G (e.symm z)) y = R ↔ dist (X.position (Φ z)) y = R) := by
  intro f
  obtain ⟨w, hw, _, _, ε, hε, _, L, hL, C, hC, _, hcoord, hmatch⟩ :=
    H.exists_band_adjustment hG hu hr
  refine ⟨w, hw, ε, hε, L, hL, ?_⟩
  intro R hR hδ X hX Φ hΦ ζ ρ hρ hhalf hsmall D hD hlift herr
  let g := fun z ↦ dist (X.position (Φ z)) y ^ 2 - r ^ 2
  have hg (z) (hz : |f z| < w) : ContMDiffAt IP IR ∞ g z := by
    have hs : ContMDiff 𝓘(ℝ, E) IR ∞ (fun p ↦ dist p y ^ 2) := by
      simp only [dist_eq_norm]
      exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff
    exact ((hs.comp hX).contMDiffAt.comp z (hΦ z hz)).sub contMDiffAt_const
  have he (z) (hz : 2 * ε ≤ |f z|) : |g z - f z| < ε := by
    dsimp only [g, f]
    rw [sub_sub_sub_cancel_right, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact (mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _)
      (add_nonneg dist_nonneg dist_nonneg)).trans_lt (herr z hz)
  obtain ⟨e, hfix, hm⟩ := hmatch _ hδ g hg (by
    intro x t ht hz
    obtain ⟨hc, hb, hs, hone⟩ := hcoord x t ht
    have hmem : |f (C x t)| < w := by rwa [show f (C x t) = t by
      simp only [f, hc, add_sub_cancel_left]]
    have hlevel : dist (X.position (Φ (C x t))) y = R :=
      (sq_eq_sq₀ dist_nonneg hR.le).mp (sub_left_inj.mp hz)
    have hoff : C x t ∉ ⋃ i, D i := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hD i _ hi hlevel
    obtain ⟨hpos, A, hA, hlocal, hclose⟩ := hlift _ hmem hoff
    have hc' : ContMDiffAt IR IP ∞ (Φ ∘ C x) t := (hΦ _ hmem).comp t (hC x t)
    have hfst : DifferentiableAt ℝ (G ∘ C x) t :=
      ((hG.comp (hC x)) t).contDiffAt.differentiableAt (by simp)
    obtain ⟨hsnd, hvel⟩ := velocity_error_of_retraction X hX hc' hA
      (hlocal.comp_tendsto (hC x t).continuousAt) hclose hρ hhalf
    dsimp only [g]
    rw [deriv_sub_const]
    exact deriv_dist_sq_pos_of_velocity_error hfst hsnd hb hs hpos hvel hρ hhalf hsmall hone) he
  refine ⟨e, hfix, ?_⟩
  simpa only [g, f, sub_lt_sub_iff_right, sub_left_inj, sq_lt_sq₀ dist_nonneg hR.le,
    sq_eq_sq₀ dist_nonneg hR.le] using hm

assert_no_sorry IsRegularRadiusWindow.exists_small_supported_band_adjustment
assert_no_sorry IsRegularRadiusWindow.exists_supported_band_adjustment
assert_no_sorry IsRegularRadiusWindow.exists_band_adjustment

end LeanGeometryTests.IlmanenRegularBandAdjustment
