module

public import LeanGeometry.Ilmanen1995.AtlasNearestPoint
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Linarith

/-! # Chart radii for connected patches of the regular shrinker atlas

Ilmanen (1995), §4, p. 24. On each window the chart composed with a smooth
sheet projection is locally Lipschitz in the ambient metric. Preconnectedness
keeps the patch on the sheet of its centre, even at self-intersections.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Metric Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)

private theorem exists_plane_window_chart (a : A.manifold) :
    ∃ e : OpenPartialHomeomorph A.manifold E2, a ∈ e.source ∧
      ContMDiffOn IP I2 ∞ e e.source ∧ ContMDiffOn I2 IP ∞ e.symm e.target := by
  let L : Plane ≃L[ℝ] E2 := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let e := (chartAt Plane a).trans L.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨e, ⟨mem_chart_source Plane a, mem_univ _⟩, ?_, ?_⟩
  · have hc : ContMDiffOn IP IP ∞ (chartAt Plane a) (chartAt Plane a).source :=
      contMDiffOn_chart
    have hL : ContMDiff IP I2 ∞ L := L.contDiff.contMDiff
    exact hL.comp_contMDiffOn (hc.mono (fun _ hx ↦ hx.1))
  · have hc : ContMDiffOn IP IP ∞ (chartAt Plane a).symm (chartAt Plane a).target :=
      contMDiffOn_chart_symm
    have hL : ContMDiff I2 IP ∞ L.symm := L.symm.contDiff.contMDiff
    exact hc.comp hL.contMDiffOn (fun _ hz ↦ hz.2)

/-- Shrink the ambient ball until its projection lies in a compact core of `U`.
Then `U` and the complement of the core have no overlap on the patch. -/
private theorem exists_sheet_window (a : A.manifold)
    (e : OpenPartialHomeomorph A.manifold E2) (ha : a ∈ e.source)
    (he : ContMDiffOn IP I2 ∞ e e.source) :
    ∃ (V : Set A.manifold) (L d : ℝ), IsOpen V ∧ a ∈ V ∧ V ⊆ e.source ∧ 0 < d ∧
      ∀ x ∈ V, ∀ r : ℝ, 0 < r → r < d → ∀ W : Set A.manifold, IsPreconnected W → x ∈ W →
        W ⊆ A.immersion ⁻¹' ball (A.immersion x) r →
        W ⊆ e.symm '' closedBall (e x) (L * r) := by
  obtain ⟨U, t, p, _, hU, haU, hUs, ht, him, _, hp, hl, hpt⟩ :=
    A.exists_nearest_projection_on_sheet e.open_source ha
  have hat := ht.mem_nhds (him (mem_image_of_mem _ haU))
  have hc : ContDiffAt ℝ ∞ (e ∘ p) (A.immersion a) := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (he.comp hp (fun z hz ↦ hUs (hpt z hz).1)).contMDiffAt hat
  obtain ⟨L, S, hS, hLip⟩ := (hc.of_le (by simp : 1 ≤ ∞)).exists_lipschitzOnWith
  let : LocallyCompactSpace A.manifold := ChartedSpace.locallyCompactSpace Plane A.manifold
  obtain ⟨C, hC, haC, hCU⟩ := exists_compact_subset hU haU
  have hcore : p ⁻¹' interior C ∈ 𝓝 (A.immersion a) :=
    (hp.continuousOn.continuousAt hat).preimage_mem_nhds (by
      rw [hl a haU]; exact isOpen_interior.mem_nhds haC)
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hcore)
  refine ⟨U ∩ A.immersion ⁻¹' ball (A.immersion a) (b / 2), L, b / 2,
    hU.inter (isOpen_ball.preimage A.continuous_immersion),
    ⟨haU, mem_ball_self (half_pos hb)⟩, fun _ hx ↦ hUs hx.1, half_pos hb, ?_⟩
  intro x hx r _ hr W hW hxW hsub
  have hnear (y) (hy : y ∈ W) : A.immersion y ∈ S ∧ p (A.immersion y) ∈ interior C := by
    apply hball
    apply mem_ball.mpr
    exact (dist_triangle _ (A.immersion x) _).trans_lt (by
      linarith only [mem_ball.mp (hsub hy), mem_ball.mp hx.2, hr])
  have hwU : W ⊆ U := by
    intro y hy
    by_contra hnot
    have hcov : W ⊆ U ∪ Cᶜ := fun z _ ↦ or_iff_not_imp_right.mpr fun h ↦
      hCU (not_not.mp h)
    obtain ⟨z, hz, hzU, hzC⟩ := hW U Cᶜ hU hC.isClosed.isOpen_compl hcov
      ⟨x, hxW, hx.1⟩ ⟨y, hy, fun h ↦ hnot (hCU h)⟩
    have hz' := (hnear z hz).2
    rw [hl z hzU] at hz'
    exact hzC (interior_subset hz')
  intro y hy
  refine ⟨e y, mem_closedBall.mpr ?_, e.left_inv (hUs (hwU hy))⟩
  have hdist := hLip.dist_le_mul _ (hnear y hy).1 _ (hnear x hxW).1
  simp only [Function.comp_apply, hl y (hwU hy), hl x hx.1] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left (mem_ball.mp (hsub hy)).le L.coe_nonneg)

private theorem exists_padded_sheet_window (a : A.manifold) :
    ∃ (e : OpenPartialHomeomorph A.manifold E2) (Z : Set E2) (V : Set A.manifold) (L d : ℝ),
      ContMDiffOn IP I2 ∞ e e.source ∧ ContMDiffOn I2 IP ∞ e.symm e.target ∧
      IsCompact Z ∧ Z ⊆ e.target ∧ IsOpen V ∧ a ∈ V ∧ 0 < d ∧
      ∀ x ∈ V, x ∈ e.source ∧ closedBall (e x) d ⊆ Z ∧
        ∀ r : ℝ, 0 < r → r < d → ∀ W : Set A.manifold, IsPreconnected W → x ∈ W →
          W ⊆ A.immersion ⁻¹' ball (A.immersion x) r →
          W ⊆ e.symm '' closedBall (e x) (L * r) := by
  obtain ⟨e, ha, he, he'⟩ := A.exists_plane_window_chart a
  obtain ⟨V, L, d, hV, haV, hVs, hd, hW⟩ := A.exists_sheet_window a e ha he
  obtain ⟨b, hb, ht⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source ha)
  have hb' := half_pos (half_pos hb)
  refine ⟨e, closedBall (e a) (b / 2), V ∩ e ⁻¹' ball (e a) (b / 2 / 2), L,
    min d (b / 2 / 2), he, he', isCompact_closedBall _ _,
    (closedBall_subset_ball (half_lt_self hb)).trans ht,
    (e.continuousOn.mono hVs).isOpen_inter_preimage hV isOpen_ball,
    ⟨haV, mem_ball_self hb'⟩, lt_min hd hb', ?_⟩
  intro x hx
  refine ⟨hVs hx.1, ?_, fun r hr hrd ↦ hW x hx.1 r hr (lt_min_iff.mp hrd).1⟩
  intro z hz
  have hz' := (mem_closedBall.mp hz).trans (min_le_right _ _)
  exact mem_closedBall.mpr ((dist_triangle z (e x) (e a)).trans (by
    linarith only [hz', mem_ball.mp hx.2]))

/-- A finite smooth chart cover with a common ambient radius threshold. Every
preconnected patch in a sufficiently small ambient ball about its marked point
in `K` fits inside a chart disk of radius at most `H` times the ambient radius.
The entire closed disk lies in a fixed compact subset of the chart target. -/
public theorem exists_connected_chart_cover {K : Set A.manifold} (hK : IsCompact K) :
    ∃ (m : ℕ) (e : Fin m → OpenPartialHomeomorph A.manifold E2) (Z : Fin m → Set E2)
      (H ρ : ℝ), (∀ i, ContMDiffOn IP I2 ∞ (e i) (e i).source) ∧
      (∀ i, ContMDiffOn I2 IP ∞ (e i).symm (e i).target) ∧
      (∀ i, IsCompact (Z i)) ∧ (∀ i, Z i ⊆ (e i).target) ∧ 1 ≤ H ∧ 0 < ρ ∧
      ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < ρ → ∀ W : Set A.manifold, IsPreconnected W → x ∈ W →
        W ⊆ A.immersion ⁻¹' ball (A.immersion x) r →
        ∃ i, x ∈ (e i).source ∧ closedBall (e i x) (H * r) ⊆ Z i ∧
          W ⊆ (e i).symm '' closedBall (e i x) (H * r) := by
  classical
  choose e Z V L d he he' hZ ht hV ha hd hlocal using A.exists_padded_sheet_window
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV (fun x _ ↦ mem_iUnion.mpr ⟨x, ha x⟩)
  have hlarge : ∀ᶠ H : ℝ in atTop, ∀ a ∈ s, L a ≤ H :=
    s.eventually_all.mpr fun a _ ↦ eventually_ge_atTop (L a)
  obtain ⟨H, hH, hL⟩ := ((eventually_ge_atTop 1).and hlarge).exists
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hsmall : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ a ∈ s, b < d a := s.eventually_all.mpr fun a _ ↦
    (eventually_lt_nhds (hd a)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hbd⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
    hsmall).exists
  let f := s.equivFin.symm
  refine ⟨s.card, fun i ↦ e (f i).val, fun i ↦ Z (f i).val, H, b / H,
    fun _ ↦ he _, fun _ ↦ he' _, fun _ ↦ hZ _, fun _ ↦ ht _, hH, div_pos hb hHp, ?_⟩
  intro x hx r hr hrb W hW hxW hsub
  obtain ⟨a, has, hxa⟩ := mem_iUnion₂.mp (hs hx)
  refine ⟨f.symm ⟨a, has⟩, ?_⟩
  simp only [f.apply_symm_apply]
  obtain ⟨hxs, hball, hctrl⟩ := hlocal a x hxa
  have hrd := ((lt_div_iff₀' hHp).mp hrb).trans (hbd a has)
  have hrd' : r < d a := (le_mul_of_one_le_left hr.le hH).trans_lt hrd
  exact ⟨hxs, (closedBall_subset_closedBall hrd.le).trans hball,
    (hctrl r hr hrd' W hW hxW hsub).trans (image_mono
      (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (hL a has) hr.le)))⟩

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
