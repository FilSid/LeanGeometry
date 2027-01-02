module

public import LeanGeometry.Ilmanen1995.RegularBandAdjustment
import LeanGeometry.Ilmanen1995.NormalLiftVelocity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic.Linarith

/-! # Comparing moving sphere cuts on an open set

Choose an interval of radii and tolerances before choosing the perturbed map.
On the regular band use its squared distance, and elsewhere use the reference
squared distance. This auxiliary function only needs to be smooth inside the
band. Outside, the two distances give the same strict sublevels and levels
by the triangle inequality, even on an unbounded open set.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem exists_sphere_comparison_parameters {u v r ε L : ℝ}
    (hr : r ∈ Ioo u v) (hε : 0 < ε) :
    ∃ l h η : ℝ, u < l ∧ l < h ∧ h < v ∧ 0 < η ∧ η ≤ 1 / 2 ∧
      η < l - u ∧ η < v - h ∧ (2 * v + 1) * η < ε ∧
      4 * (η + v * η) * L < 1 ∧ ∀ s ∈ Ioo l h, |s ^ 2 - r ^ 2| < ε := by
  have hs : Continuous (fun s : ℝ ↦ |s ^ 2 - r ^ 2|) :=
    ((continuous_id.pow 2).sub continuous_const).abs
  have hsub : ∀ᶠ s in 𝓝 r, |s ^ 2 - r ^ 2| < ε :=
    (hs.tendsto r).eventually_lt_const (by simpa using hε)
  obtain ⟨l, h, _, hlh, hb⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (isOpen_Ioo.mem_nhds hr) hsub)
  have hlt := (Icc_mem_nhds_iff.mp hlh).1.trans (Icc_mem_nhds_iff.mp hlh).2
  have hl := (hb (left_mem_Icc.mpr hlt.le)).1.1
  have hh := (hb (right_mem_Icc.mpr hlt.le)).1.2
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ 1 / 2 ∧ η < l - u ∧ η < v - h ∧
      (2 * v + 1) * η < ε ∧ 4 * (η + v * η) * L < 1 := by
    filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const (half_pos one_pos),
      ht.eventually_lt_const (sub_pos.mpr hl), ht.eventually_lt_const (sub_pos.mpr hh),
      (ht.const_mul (2 * v + 1)).eventually_lt_const (by simpa using hε),
      (((ht.add (ht.const_mul v)).const_mul 4).mul_const L).eventually_lt_const
        (by simp : 4 * (0 + v * 0) * L < 1)] with η hη hhalf hl' hh' herr hvel
    exact ⟨hη, hhalf.le, hl', hh', herr, hvel⟩
  obtain ⟨η, hη, hhalf, hl', hh', herr, hvel⟩ := hsmall.exists
  exact ⟨l, h, η, hl, hlt, hh, hη, hhalf, hl', hh', herr, hvel,
    fun s h ↦ (hb (Ioo_subset_Icc_self h)).2⟩

private theorem same_sphere_cut_outside {p q u v s η : ℝ}
    (hq : q ∉ Ioo u v) (hpq : |p - q| < η) (hl : η < s - u) (hh : η < v - s) :
    (q < s ↔ p < s) ∧ (q = s ↔ p = s) := by
  obtain ⟨hm, hp⟩ := abs_lt.mp hpq
  rcases le_or_gt q u with hu | hu
  · have h₁ : q < s := by linarith
    have h₂ : p < s := by linarith
    exact ⟨iff_of_true h₁ h₂, iff_of_false h₁.ne h₂.ne⟩
  · have hv : v ≤ q := le_of_not_gt fun h ↦ hq ⟨hu, h⟩
    have h₁ : s < q := by linarith
    have h₂ : s < p := by linarith
    exact ⟨iff_of_false h₁.not_gt h₂.not_gt, iff_of_false h₁.ne' h₂.ne'⟩

variable {N E : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [T2Space N]
    [IsManifold IP ∞ N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {y : E} {a b u v : ℝ}

/-- Match strict sublevels and exact levels with an arbitrarily small
homotopy in the reference metric, uniformly in the open region. -/
public theorem IsRegularRadiusWindow.exists_small_supported_sphere_comparison
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) {τ : ℝ} (hτ : 0 < τ) :
    ∃ l h ζ ρ : ℝ, u < l ∧ l < h ∧ h < v ∧ 0 < ζ ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∀ V : Opens N, G ⁻¹' {z | dist z y ∈ Icc u v} ⊆ (V : Set N) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ζ) →
      ∀ s ∈ Ioo l h,
        (∀ (γ : ℝ → N) (t : ℝ), ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
          dist (F (γ t)) y = s →
          ‖deriv (F ∘ γ) t - deriv (G ∘ γ) t‖ ≤ (2 * ρ) * ‖deriv (G ∘ γ) t‖) →
        ∃ e : Diffeomorph IP IP N N ∞,
          HasSmallSupportedHomotopy e {z | dist (G z) y ∈ Ioo u v} G τ ∧
          (∀ z, dist (G z) y ∉ Ioo u v → e z = z ∧ e.symm z = z) ∧
          MapsTo e V V ∧ MapsTo e.symm V V ∧
          (∀ z ∈ V, dist (F (e z)) y < s ↔ dist (G z) y < s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y < s ↔ dist (F z) y < s) ∧
          (∀ z ∈ V, dist (F (e z)) y = s ↔ dist (G z) y = s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y = s ↔ dist (F z) y = s) := by
  classical
  obtain ⟨r, hru, hrv⟩ := exists_between H.lt
  have hr : r ∈ Ioo u v := ⟨hru, hrv⟩
  let f := fun z ↦ dist (G z) y ^ 2 - r ^ 2
  obtain ⟨w, hw, hwl, hwr, ε, hε, _, L, _, C, hC, _, hcoord, hmatch⟩ :=
    H.exists_small_supported_band_adjustment hG hu hr hτ
  obtain ⟨l, h, η, hl, hlh, hh, hη, hhalf, hleft, hright, herr, hsmall, hδ⟩ :=
    exists_sphere_comparison_parameters (L := L) hr hε
  refine ⟨l, h, η, η, hl, hlh, hh, hη, hη, hhalf, ?_⟩
  intro V hV F hF hclose s hs hvel
  let U := G ⁻¹' {z | dist z y ∈ Ioo u v}
  have hU : IsOpen U := isOpen_Ioo.preimage (hG.continuous.dist continuous_const)
  have hUV : U ⊆ (V : Set N) := fun _ hz ↦ hV (Ioo_subset_Icc_self hz)
  have hband (z : N) (hz : |f z| < w) : z ∈ U := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hz
    dsimp only [f] at h₁ h₂
    exact ⟨(sq_lt_sq₀ hu dist_nonneg).mp (by linarith),
      (sq_lt_sq₀ dist_nonneg (hu.trans H.lt.le)).mp (by linarith)⟩
  have hs₀ := (hu.trans hl.le).trans hs.1.le
  let g := fun z ↦ if z ∈ U then dist (F z) y ^ 2 - r ^ 2 else f z
  have heq (z : N) (hz : z ∈ U) : g =ᶠ[𝓝 z] fun p ↦ dist (F p) y ^ 2 - r ^ 2 :=
    (hU.eventually_mem hz).mono fun _ hp ↦ ite_eq_left hp
  have hFat (z : N) (hz : z ∈ U) := hF.contMDiffAt (V.isOpen.mem_nhds (hUV hz))
  have hg (z : N) (hz : |f z| < w) : ContMDiffAt IP IR ∞ g z := by
    have hsq : ContMDiff 𝓘(ℝ, E) IR ∞ (fun p ↦ dist p y ^ 2) := by
      simp only [dist_eq_norm]
      exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff
    exact ((hsq.contMDiffAt.comp z (hFat z (hband z hz))).sub contMDiffAt_const)
      |>.congr_of_eventuallyEq (heq z (hband z hz))
  have herror (z : N) : |g z - f z| < ε := by
    by_cases hz : z ∈ U
    · have hc := hclose z (hUV hz)
      have hd := (abs_lt.mp ((abs_dist_sub_le _ _ y).trans_lt hc)).2
      have hv : dist (G z) y < v := hz.2
      have hsum : dist (F z) y + dist (G z) y ≤ 2 * v + 1 := by linarith
      rw [(heq z hz).eq_of_nhds]
      dsimp only [f]
      rw [sub_sub_sub_cancel_right, sq_sub_sq, abs_mul,
        abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact (mul_le_mul hsum ((abs_dist_sub_le _ _ y).trans hc.le) (abs_nonneg _)
        (by linarith [H.lt])).trans_lt herr
    · rw [show g z = f z from ite_eq_right hz, sub_self, abs_zero]
      exact hε
  obtain ⟨e, hhom, hfix, hlt, hlt', he, he'⟩ := hmatch _ (hδ s hs) g hg (by
    intro x t ht hz
    obtain ⟨hc, hb, hspeed, hone⟩ := hcoord x t ht
    have hmem : C x t ∈ U := hband _ (by simp only [f, hc, add_sub_cancel_left, ht])
    rw [(heq _ hmem).eq_of_nhds] at hz
    have hlevel := (sq_eq_sq₀ dist_nonneg hs₀).mp (sub_left_inj.mp hz)
    have hG' : DifferentiableAt ℝ (G ∘ C x) t :=
      ((hG.comp (hC x)) t).contDiffAt.differentiableAt (by simp)
    have hF' : DifferentiableAt ℝ (F ∘ C x) t :=
      ((hFat _ hmem).comp t (hC x t)).contDiffAt.differentiableAt (by simp)
    have heq' : (fun b ↦ g (C x b)) =ᶠ[𝓝 t] fun b ↦ dist (F (C x b)) y ^ 2 - r ^ 2 :=
      (heq _ hmem).comp_tendsto (hC x t).continuousAt
    rw [heq'.deriv_eq, deriv_sub_const]
    exact deriv_dist_sq_pos_of_velocity_error hG' hF' hb hspeed (hclose _ (hUV hmem))
      (hvel (C x) t (hC x t) (hUV hmem) hlevel) hη.le hhalf hsmall hone)
    (fun z _ ↦ herror z)
  have hfixed (z : N) (hz : z ∉ U) : e z = z ∧ e.symm z = z :=
    hfix z ((half_lt_self hw).trans_le (le_of_not_gt fun h ↦ hz (hband z h)))
  have hmap : MapsTo e V V := by
    intro z hz
    by_contra hn
    have hx := (hfixed (e z) (fun h ↦ hn (hUV h))).2
    rw [e.symm_apply_apply] at hx
    exact hn (hx ▸ hz)
  have hmap' : MapsTo e.symm V V := by
    intro z hz
    by_contra hn
    have hx := (hfixed (e.symm z) (fun h ↦ hn (hUV h))).1
    rw [e.apply_symm_apply] at hx
    exact hn (hx ▸ hz)
  have haux (z : N) (hz : z ∈ V) :
      (g z < s ^ 2 - r ^ 2 ↔ dist (F z) y < s) ∧ (g z = s ^ 2 - r ^ 2 ↔ dist (F z) y = s) := by
    by_cases h : z ∈ U
    · simp only [g, ite_eq_left h, sub_lt_sub_iff_right, sub_left_inj, sq_lt_sq₀ dist_nonneg hs₀,
        sq_eq_sq₀ dist_nonneg hs₀, iff_self, and_self]
    · simp only [g, ite_eq_right h, f, sub_lt_sub_iff_right, sub_left_inj, sq_lt_sq₀ dist_nonneg hs₀,
        sq_eq_sq₀ dist_nonneg hs₀]
      exact same_sphere_cut_outside h ((abs_dist_sub_le _ _ y).trans_lt (hclose z hz))
        (by linarith [hs.1]) (by linarith [hs.2])
  simp only [sub_lt_sub_iff_right, sub_left_inj, sq_lt_sq₀ dist_nonneg hs₀,
    sq_eq_sq₀ dist_nonneg hs₀] at hlt hlt' he he'
  exact ⟨e, hhom.mono (fun z hz ↦ hband z (lt_of_le_of_lt hz (half_lt_self hw))),
    hfixed, hmap, hmap',
    fun z hz ↦ (haux _ (hmap hz)).1.symm.trans (hlt z),
    fun z hz ↦ (hlt' z).trans (haux z hz).1,
    fun z hz ↦ (haux _ (hmap hz)).2.symm.trans (he z),
    fun z hz ↦ (he' z).trans (haux z hz).2⟩
/-- Reserve radii and error bounds on the reference surface alone. For any
open set containing the closed band, a uniformly close smooth map with small
relative velocity error on the chosen sphere gives the same cut up to a
diffeomorphism supported in the band. The map outside the open set is arbitrary. -/
public theorem IsRegularRadiusWindow.exists_supported_sphere_comparison
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) :
    ∃ l h ζ ρ : ℝ, u < l ∧ l < h ∧ h < v ∧ 0 < ζ ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∀ V : Opens N, G ⁻¹' {z | dist z y ∈ Icc u v} ⊆ (V : Set N) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ζ) →
      ∀ s ∈ Ioo l h,
        (∀ (γ : ℝ → N) (t : ℝ), ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
          dist (F (γ t)) y = s →
          ‖deriv (F ∘ γ) t - deriv (G ∘ γ) t‖ ≤ (2 * ρ) * ‖deriv (G ∘ γ) t‖) →
        ∃ e : Diffeomorph IP IP N N ∞,
          HasSupportedHomotopy e {z | dist (G z) y ∈ Ioo u v} ∧
          (∀ z, dist (G z) y ∉ Ioo u v → e z = z ∧ e.symm z = z) ∧
          MapsTo e V V ∧ MapsTo e.symm V V ∧
          (∀ z ∈ V, dist (F (e z)) y < s ↔ dist (G z) y < s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y < s ↔ dist (F z) y < s) ∧
          (∀ z ∈ V, dist (F (e z)) y = s ↔ dist (G z) y = s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y = s ↔ dist (F z) y = s) := by
  obtain ⟨l, h, ζ, ρ, hl, hlh, hh, hζ, hρ, hhalf, hm⟩ :=
    H.exists_small_supported_sphere_comparison hG hu zero_lt_one
  refine ⟨l, h, ζ, ρ, hl, hlh, hh, hζ, hρ, hhalf, ?_⟩
  intro V hV F hF hclose s hs hvel
  obtain ⟨e, hhom, hrest⟩ := hm V hV F hF hclose s hs hvel
  exact ⟨e, hhom.supported, hrest⟩

/-- Match the perturbed spheres and their interiors. -/
public theorem IsRegularRadiusWindow.exists_regular_sphere_comparison
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) :
    ∃ l h ζ ρ : ℝ, u < l ∧ l < h ∧ h < v ∧ 0 < ζ ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∀ V : Opens N, G ⁻¹' {z | dist z y ∈ Icc u v} ⊆ (V : Set N) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ζ) →
      ∀ s ∈ Ioo l h,
        (∀ (γ : ℝ → N) (t : ℝ), ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
          dist (F (γ t)) y = s →
          ‖deriv (F ∘ γ) t - deriv (G ∘ γ) t‖ ≤ (2 * ρ) * ‖deriv (G ∘ γ) t‖) →
        ∃ e : Diffeomorph IP IP N N ∞,
          (∀ z, dist (G z) y ∉ Ioo u v → e z = z ∧ e.symm z = z) ∧
          MapsTo e V V ∧ MapsTo e.symm V V ∧
          (∀ z ∈ V, dist (F (e z)) y < s ↔ dist (G z) y < s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y < s ↔ dist (F z) y < s) ∧
          (∀ z ∈ V, dist (F (e z)) y = s ↔ dist (G z) y = s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y = s ↔ dist (F z) y = s) := by
  obtain ⟨l, h, ζ, ρ, hl, hlh, hh, hζ, hρ, hhalf, hmatch⟩ :=
    H.exists_supported_sphere_comparison hG hu
  refine ⟨l, h, ζ, ρ, hl, hlh, hh, hζ, hρ, hhalf, ?_⟩
  intro V hV F hF hclose s hs hvel
  obtain ⟨e, _, he⟩ := hmatch V hV F hF hclose s hs hvel
  exact ⟨e, he⟩

end LeanGeometry.Ilmanen1995
