module

import LeanGeometry.Ilmanen1995.SmallVerticalHomotopy
import LeanGeometry.Ilmanen1995.RegularBandAdjustment
import LeanGeometry.Ilmanen1995.ProjectedMaterialCut
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Clients for small vertical homotopies

The first test retains the band and velocity data used to choose regular
spheres. The second tests the inverse adjustment at the end of the actual
relative projection, conditional on the small adjustment of the two cuts.
-/

namespace LeanGeometryTests.IlmanenSmallVerticalHomotopy

open LeanGeometry.Ilmanen1995

open Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IL" => 𝓘(ℝ, Fin 1 → ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- RegularBandAdjustment, including the case of an empty level.
private theorem smallBandClient {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N]
    [T2Space N] [IsManifold IP ∞ N] {G : N → E} {y : E} {a b u v r ε : ℝ}
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) (hr : r ∈ Ioo u v) (hε : 0 < ε) :
    let f := fun z ↦ dist (G z) y ^ 2 - r ^ 2
    let B := {x : N // dist (G x) y ^ 2 = r ^ 2}
    ∃ w > 0, u ^ 2 ≤ r ^ 2 - w ∧ r ^ 2 + w ≤ v ^ 2 ∧
      ∃ η > 0, 2 * η ≤ w ∧ ∃ L > 0, ∃ C : B → ℝ → N,
        (∀ x, ContMDiff IR IP ∞ (C x)) ∧ (∀ x, C x 0 = x.val) ∧
        (∀ x t, |t| < w →
          dist (G (C x t)) y ^ 2 = r ^ 2 + t ∧ ‖G (C x t) - y‖ ≤ v ∧
          ‖deriv (G ∘ C x) t‖ ≤ L ∧ deriv (fun s ↦ dist (G (C x s)) y ^ 2) t = 1) ∧
        ∀ δ : ℝ, |δ| < η → ∀ g : N → ℝ,
          (∀ z, |f z| < w → ContMDiffAt IP IR ∞ g z) →
          (∀ x t, |t| < w → g (C x t) = δ → 0 < deriv (fun s ↦ g (C x s)) t) →
          (∀ z, 2 * η ≤ |f z| → |g z - f z| < η) →
          ∃ Φ : Diffeomorph IP IP N N ∞,
            HasSmallSupportedHomotopy Φ {z | |f z| ≤ w / 2} G ε ∧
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
    exact ⟨Diffeomorph.refl IP N ∞, HasSmallSupportedHomotopy.id _ G hε,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun z ↦ (hs z).1,
      fun z ↦ (hs z).1.symm, fun z ↦ (hs z).2, fun z ↦ (hs z).2.symm⟩
  have hnorm (x : B) (t : ℝ) (ht : |t| < w) : f (C (x, t)) = t := by
    simp only [f, hcoord x t ht, add_sub_cancel_left]
  obtain ⟨α, hα, hmatch⟩ := exists_small_supported_adjustment_moving_sublevels C hw hsource.ge
    (p := f) (fun x t ht ↦ hnorm x t (abs_lt.mpr ht)) ⟨w, hw, by
      intro z hz
      rw [himage _ (Subset.refl _)] at hz
      exact le_of_not_gt fun h ↦ hz (abs_lt.mp h)⟩ hG.continuous.continuousOn hε
  let η := min α (w / 2)
  have hη : η ≤ α := min_le_left _ _
  have hηw : 2 * η ≤ w := by linarith [show η ≤ w / 2 from min_le_right _ _]
  have hGC : ContMDiff ((IL).prod IR) 𝓘(ℝ, E) 1 (G ∘ C) := (hG.comp hC).of_le (by simp)
  have hK : IsCompact ((univ : Set B) ×ˢ Icc (-w) w) := isCompact_univ.prod isCompact_Icc
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hGC.continuous_deriv_prodMk.continuousOn
  refine ⟨η, lt_min hα (half_pos hw), hηw, max L 1, one_pos.trans_le (le_max_right _ _),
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
  obtain ⟨Φ, hhom, hfix, hm⟩ := hmatch δ (hδ.trans_le hη) g (by
    intro x t ht
    have ht' := abs_lt.mpr (show -w < t ∧ t < w from ht)
    exact (hg _ (by rwa [hnorm x t ht'])).comp (x, t) (hC (x, t)))
    (fun x t ht ↦ hd x t (abs_lt.mpr ht))
    (fun z hz ↦ (herr z (le_trans (by linarith) hz)).trans_le hη)
  refine ⟨Φ, hhom.mono ?_, ?_, hm⟩
  · rw [himage _ (Icc_subset_Ioo (neg_lt_neg (half_lt_self hw)) (half_lt_self hw))]
    exact fun _ hz ↦ abs_le.mpr hz
  intro z hz
  apply hfix
  rw [himage _ (Icc_subset_Ioo (neg_lt_neg (half_lt_self hw)) (half_lt_self hw))]
  exact fun h ↦ hz.not_ge (abs_le.mpr h)

-- ProjectedMaterialCut: use the inverse deformation on the same witness
-- as the cut comparison. No global continuity of the material extension F.
private theorem smallProjectionClient [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M]
    {A : EmbeddedShrinkerChartAtlas E} {X : M → E} {C O : Set E}
    {V : Opens A.manifold} {U : Opens M} {g : Diffeomorph IP IP V U ∞}
    {hB : X ⁻¹' C ⊆ U} {ι : Type} {t : Finset ι} {c : ι → E} {s : ι → ℝ}
    (ha : ∀ z ∈ C \ O, ∀ i ∈ t, z ∉ closedBall (c i) (s i))
    (hp : HasMaterialProjection A X g (X ⁻¹' C) hB t c s)
    {F : A.manifold → E} {e : Diffeomorph IP IP A.manifold A.manifold ∞} {ε : ℝ}
    (he : ∀ y : V, F y.val = X (g y).val)
    (hhom : HasSmallSupportedHomotopy e V A.immersion ε)
    (hclosed : ∀ y ∈ V, F (e y) ∈ C ↔ A.immersion y ∈ C)
    (hopen : ∀ y ∈ V, F (e y) ∈ O ↔ A.immersion y ∈ O) :
    let B := X ⁻¹' C
    ∃ (d : Diffeomorph IP IP U V ∞) (H K : unitInterval × B → A.manifold),
      Continuous H ∧ Continuous K ∧
      (∀ x : B, H (1, x) = (g.symm ⟨x.val, hB x.property⟩).val) ∧
      (∀ x : B, X x.val ∉ O → ∀ u, H (u, x) = H (1, x)) ∧
      (∀ x, K (0, x) = H (1, x)) ∧ (∀ u x, K (u, x) ∈ V) ∧
      (∀ u x, dist (A.immersion (K (u, x))) (A.immersion (H (1, x))) < ε) ∧
      (∀ x : B, K (1, x) = (d ⟨x.val, hB x.property⟩).val) ∧
      ∀ x : U, (X x.val ∈ C ↔ A.immersion (d x).val ∈ C) ∧
        (X x.val ∈ O ↔ A.immersion (d x).val ∈ O) := by
  intro B
  obtain ⟨H, hc, h1, hrel, _, _⟩ :=
    hp.exists_relative_homotopy (X ⁻¹' (C \ O)) (fun _ hx ↦ ha _ hx)
  obtain ⟨L, hL, h0, hend, hfix, hm, hd⟩ := hhom.symm.exists_dist_lt
  have hiff (z : A.manifold) : z ∈ V ↔ e.symm z ∈ V := by
    rw [← hend]
    exact ⟨hm 1 z, fun hz ↦ by_contra fun hn ↦ hn (hfix 1 z hn ▸ hz)⟩
  let f : Diffeomorph IP IP V V ∞ := e.symm.subtype hiff
  let d := g.symm.trans f
  let K (p : unitInterval × B) := L (p.1, H (1, p.2))
  refine ⟨d, H, K, hc,
    hL.comp (continuous_fst.prodMk (hc.comp (continuous_const.prodMk continuous_snd))),
    h1, fun x hx u ↦ (hrel x ⟨x.property, hx⟩ u).trans (h1 x).symm,
    fun x ↦ h0 _, ?_, fun u x ↦ hd u (H (1, x)), ?_, ?_⟩
  · intro u x
    apply hm
    rw [h1]
    exact Subtype.property _
  · intro x
    change L (1, H (1, x)) = (e.symm.subtype hiff (g.symm ⟨x.val, hB x.property⟩)).val
    rw [hend, h1, e.symm.subtype_apply_coe]
  · intro x
    have hF : F (e (d x).val) = X x.val := by
      simp only [d, f, Diffeomorph.coe_trans, comp_apply, e.symm.subtype_apply_coe,
        e.apply_symm_apply, he, g.apply_symm_apply]
    rw [← hF]
    exact ⟨hclosed _ (d x).property, hopen _ (d x).property⟩

assert_no_sorry HasSmallSupportedHomotopy
assert_no_sorry HasSmallSupportedHomotopy.supported
assert_no_sorry HasSmallSupportedHomotopy.exists_dist_lt
assert_no_sorry HasSmallSupportedHomotopy.id
assert_no_sorry HasSmallSupportedHomotopy.mono
assert_no_sorry HasSmallSupportedHomotopy.comp
assert_no_sorry HasSmallSupportedHomotopy.symm
assert_no_sorry HasSmallSupportedHomotopy.comp_disjoint
assert_no_sorry exists_small_vertical_interpolation
assert_no_sorry exists_vertical_dist_tolerance
assert_no_sorry HasSmallSupportedHomotopy.exists_of_vertical
assert_no_sorry exists_small_supported_adjustment_of_deriv_pos_at_zero
assert_no_sorry exists_small_supported_adjustment_moving_sublevels
assert_no_sorry smallBandClient
assert_no_sorry smallProjectionClient

end LeanGeometryTests.IlmanenSmallVerticalHomotopy
