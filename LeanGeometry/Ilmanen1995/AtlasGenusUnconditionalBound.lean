module

public import LeanGeometry.Ilmanen1995.AtlasGenusKappaDiskGraphs
import LeanGeometry.Ilmanen1995.AtlasHighTiltArea
import LeanGeometry.Ilmanen1995.ComponentGaussSeams
import LeanGeometry.Ilmanen1995.NormalLiftDiffeomorph
import LeanGeometry.Ilmanen1995.AmbientSeamBudget
import LeanGeometry.Ilmanen1995.PatchDiskBudget
public import LeanGeometry.Ilmanen1995.AtlasGenusLimitPlaneRetraction
public import LeanGeometry.Ilmanen1995.AtlasGenusPuncturedDiskLift
public import LeanGeometry.Ilmanen1995.AtlasGenusMultiChartExcision
public import LeanGeometry.Ilmanen1995.AtlasGenusTrappedVerticalArea
import all LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
import all LeanGeometry.Ilmanen1995.AtlasGenusPuncturedDiskLift
import all LeanGeometry.Ilmanen1995.AtlasGenusPatchOverlap
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionInverse
import all LeanGeometry.Ilmanen1995.AtlasGenusSingleIndexTransfer
import all LeanGeometry.Ilmanen1995.AtlasGenusBoundaryPush
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1(iii) Unconditional Genus Bound Closure (`AtlasGenusUnconditionalBound`)

Discharges `hSingleK` in `AtlasGenusSingleIndexTransfer.exists_atlas_genus_bound_of_single_k_transfer`
with zero hooks by combining:
1. A finite smooth ambient `E2`-chart cover `(e_j, K_j, K_in_j)` of `K_cl = closure W_pre`
   together with uniform chart-transition distortion `(R_tr, L_tr)` and the `S_good`-independent
   merge constant `L ≥ 2` from
   `AtlasGenusMultiChartExcision.exists_subsurface_avoiding_locally_tiny_seam_balls_uncond`.
2. A finite shrunk limit-plane/normal-retraction cover `{W_inner_q ⊆ W_open_q}` of `K_cl` from
   `AtlasGenusLimitPlaneRetraction.exists_limit_plane_and_normalRetraction_patch`, strengthened
   via the mean value theorem on `D.atlas.immersion ∘ r_ret` to a `(1 / 1000)`-Lipschitz graph
   bound and uniform chart/frame bi-Lipschitz distortion `L_dist`.
3. A finite net at a fixed scale, followed by componentwise Gauss cuts with
   arbitrarily small total size (`ComponentGaussSeams`),
   `Exit`-injection single-sheet degree `1` (`AtlasGenusTrappedVerticalArea`), degree-`1` smooth
   normal lifts (`AtlasGenusPuncturedDiskLift`), connected-overlap gluing via the
   `1.86 > 1.17045` embedded area bound, global injectivity (`injOn_of_glued_normal_lifts`), and
   unconditional multi-chart local-window seam excision (`AtlasGenusMultiChartExcision`).

The same construction gives a normal lift with arbitrarily small total
ambient seam diameter on the entire tail of the chosen diagonal.

Public results include
- `UnconditionalShrinkerAtlasData.exists_controlled_subsurface_lifts`
- `UnconditionalShrinkerAtlasData.eventually_exists_subsurface_lift`
- `unconditional_materialTwiceCappedGenus_atlas_le`
- `unconditional_materialTwiceCappedGenus_punctureFilling_le`
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

/-! ## Section 1: Finite Smooth `E2` Chart Cover & Transition Distortion -/

section AmbientChartCover

/-- Continuous linear equivalence between `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def planeToE2Local : Plane ≃L[ℝ] E2 :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- Given a compact subset `K_cl` of a Hausdorff smooth 2-manifold `Y`, produce a finite
smooth `E2`-chart cover `(e, K, K_in)` with compact `K_in j ⊆ interior (K j)`,
`K j ⊆ (e j).target`, `K_cl ⊆ ⋃ j, (e j).symm '' K_in j`, and uniform transition
distortion constants `(R_tr, L_tr)` satisfying `hDist` for all `r ∈ Ioc 0 R_tr`. -/
private theorem exists_finite_E2_chart_cover_with_distortion
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {K_cl : Set Y} (hK_cl : IsCompact K_cl) :
    ∃ (m : ℕ) (e : Fin m → OpenPartialHomeomorph Y E2)
      (K K_in : Fin m → Set E2) (R_tr L_tr : ℝ),
      (∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target) ∧
      (∀ j, IsCompact (K j) ∧ K j ⊆ (e j).target) ∧
      (∀ j, IsCompact (K_in j) ∧ K_in j ⊆ interior (K j)) ∧
      (K_cl ⊆ ⋃ j, (e j).symm '' K_in j) ∧
      0 < R_tr ∧ 1 ≤ L_tr ∧
      (∀ (r : ℝ), 0 < r → r ≤ R_tr →
        ∀ (j j' : Fin m) (w : E2), w ∈ K j →
          ∃ w' : E2, ∀ z ∈ K j',
            (e j').symm z ∈ (e j).symm '' Metric.closedBall w (4 * r) →
              dist z w' < 4 * L_tr * r) := by
  classical
  have hpt : ∀ y : Y, ∃ (ey : OpenPartialHomeomorph Y E2) (Ky Kiny : Set E2),
      ContMDiffOn IP 𝓘(ℝ, E2) ∞ ey ey.source ∧
      ContMDiffOn 𝓘(ℝ, E2) IP ∞ ey.symm ey.target ∧
      IsCompact Ky ∧ Ky ⊆ ey.target ∧
      IsCompact Kiny ∧ Kiny ⊆ interior Ky ∧
      y ∈ ey.source ∧ ey y ∈ interior Kiny := by
    intro y
    let ey : OpenPartialHomeomorph Y E2 :=
      (chartAt Plane y).trans planeToE2Local.toHomeomorph.toOpenPartialHomeomorph
    have hey_sm : ContMDiffOn IP 𝓘(ℝ, E2) ∞ ey ey.source := by
      have h1 : ContMDiffOn IP IP ∞ (chartAt Plane y) (chartAt Plane y).source :=
        contMDiffOn_chart
      have h2 : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, E2) ∞ planeToE2Local :=
        planeToE2Local.contDiff.contMDiff
      exact h2.comp_contMDiffOn (h1.mono (fun x hx ↦ hx.1))
    have hey_symm_sm : ContMDiffOn 𝓘(ℝ, E2) IP ∞ ey.symm ey.target := by
      have h1 : ContMDiffOn IP IP ∞ (chartAt Plane y).symm (chartAt Plane y).target :=
        contMDiffOn_chart_symm
      have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Plane) ∞ planeToE2Local.symm :=
        planeToE2Local.symm.contDiff.contMDiff
      exact h1.comp h2.contMDiffOn (fun z hz ↦ hz.2)
    have hy_src : y ∈ ey.source := ⟨mem_chart_source Plane y, mem_univ _⟩
    have hy_tgt : ey y ∈ ey.target := ey.map_source hy_src
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp ey.open_target (ey y) hy_tgt
    let Ky : Set E2 := Metric.closedBall (ey y) (ρ / 2)
    let Kiny : Set E2 := Metric.closedBall (ey y) (ρ / 4)
    refine ⟨ey, Ky, Kiny, hey_sm, hey_symm_sm,
      isCompact_closedBall _ _, (Metric.closedBall_subset_ball (by linarith)).trans hρ_sub,
      isCompact_closedBall _ _, ?_, hy_src, ?_⟩
    · exact (Metric.closedBall_subset_ball (by linarith : ρ / 4 < ρ / 2)).trans
        (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
    · exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self (by linarith))
  choose ey Ky Kiny hey_sm hey_symm_sm hKy_c hKy_t hKiny_c hKiny_i hy_src hy_in using hpt
  let U_open (y : Y) : Set Y := (ey y).source ∩ ey y ⁻¹' interior (Kiny y)
  have hU_open : ∀ y, IsOpen (U_open y) :=
    fun y ↦ (ey y).continuousOn.isOpen_inter_preimage (ey y).open_source isOpen_interior
  obtain ⟨s, hs⟩ := hK_cl.elim_finite_subcover U_open hU_open
    (fun y _ ↦ mem_iUnion.mpr ⟨y, hy_src y, hy_in y⟩)
  let eqv := s.equivFin.symm
  let m : ℕ := s.card
  let e : Fin m → OpenPartialHomeomorph Y E2 := fun j ↦ ey (eqv j).val
  let K : Fin m → Set E2 := fun j ↦ Ky (eqv j).val
  let K_in : Fin m → Set E2 := fun j ↦ Kiny (eqv j).val
  have he_sm : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source := fun j ↦ hey_sm _
  have he_symm_sm : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target := fun j ↦ hey_symm_sm _
  have hK : ∀ j, IsCompact (K j) ∧ K j ⊆ (e j).target := fun j ↦ ⟨hKy_c _, hKy_t _⟩
  have hK_in : ∀ j, IsCompact (K_in j) ∧ K_in j ⊆ interior (K j) := fun j ↦ ⟨hKiny_c _, hKiny_i _⟩
  have hcov : K_cl ⊆ ⋃ j, (e j).symm '' K_in j := by
    intro y hy
    obtain ⟨y₀, hy₀s, hy_in0⟩ := mem_iUnion₂.mp (hs hy)
    refine mem_iUnion.mpr ⟨eqv.symm ⟨y₀, hy₀s⟩, ?_⟩
    have h1 : eqv (eqv.symm ⟨y₀, hy₀s⟩) = ⟨y₀, hy₀s⟩ := eqv.apply_symm_apply _
    change y ∈ (ey (eqv (eqv.symm ⟨y₀, hy₀s⟩)).val).symm '' Kiny (eqv (eqv.symm ⟨y₀, hy₀s⟩)).val
    rw [h1]
    exact ⟨ey y₀ y, interior_subset hy_in0.2, (ey y₀).left_inv hy_in0.1⟩
  have hpair : ∀ p : Fin m × Fin m, ∃ (R_p L_p : ℝ), 0 < R_p ∧ 1 ≤ L_p ∧
      ∀ (r : ℝ), 0 < r → r ≤ R_p → ∀ (w : E2), w ∈ K p.1 →
        ∃ w' : E2, ∀ z ∈ K p.2,
          (e p.2).symm z ∈ (e p.1).symm '' Metric.closedBall w (4 * r) →
            dist z w' < 4 * L_p * r := by
    rintro ⟨j, j'⟩
    obtain ⟨δ_pad, hδ_pad_pos, hδ_pad_sub⟩ :=
      (hK j).1.exists_thickening_subset_open (e j).open_target (hK j).2
    let K_pad : Set E2 := Metric.cthickening (δ_pad / 2) (K j)
    have hKpad_comp : IsCompact K_pad := (hK j).1.cthickening
    have hKpad_tgt : K_pad ⊆ (e j).target :=
      (Metric.cthickening_subset_thickening' hδ_pad_pos (half_lt_self hδ_pad_pos) _).trans hδ_pad_sub
    let O : Set Y := ((e j).symm '' K_pad) ∩ ((e j').symm '' K j')
    have hO_comp : IsCompact O :=
      (hKpad_comp.image_of_continuousOn ((e j).continuousOn_symm.mono hKpad_tgt)).inter_right
        ((hK j').1.image_of_continuousOn ((e j').continuousOn_symm.mono (hK j').2)).isClosed
    have hloc_p : ∀ y : O, ∃ (δ_y L_y : ℝ), 0 < δ_y ∧ 1 ≤ L_y ∧
        Metric.ball (e j y.val) δ_y ⊆ (e j).target ∩ (e j).symm ⁻¹' (e j').source ∧
        ∀ x₁ ∈ Metric.ball (e j y.val) δ_y, ∀ x₂ ∈ Metric.ball (e j y.val) δ_y,
          dist (e j' ((e j).symm x₁)) (e j' ((e j).symm x₂)) ≤ L_y * dist x₁ x₂ := by
      intro y
      have hy_src1 : y.val ∈ (e j).source := by
        obtain ⟨x, hx, heq⟩ := y.property.1; rw [← heq]; exact (e j).map_target (hKpad_tgt hx)
      have hy_src2 : y.val ∈ (e j').source := by
        obtain ⟨x, hx, heq⟩ := y.property.2; rw [← heq]; exact (e j').map_target ((hK j').2 hx)
      let T : E2 → E2 := e j' ∘ (e j).symm
      have hT_dom_open : IsOpen ((e j).target ∩ (e j).symm ⁻¹' (e j').source) :=
        (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target (e j').open_source
      have hmem_dom : e j y.val ∈ (e j).target ∩ (e j).symm ⁻¹' (e j').source :=
        ⟨(e j).map_source hy_src1, by
          change (e j).symm (e j y.val) ∈ (e j').source
          rwa [(e j).left_inv hy_src1]⟩
      have hT_sm : ContDiffAt ℝ ∞ T (e j y.val) := by
        have h1 : ContMDiffAt 𝓘(ℝ, E2) IP ∞ (e j).symm (e j y.val) :=
          (he_symm_sm j).contMDiffAt ((e j).open_target.mem_nhds hmem_dom.1)
        have h2 : ContMDiffAt IP 𝓘(ℝ, E2) ∞ (e j') ((e j).symm (e j y.val)) :=
          (he_sm j').contMDiffAt ((e j').open_source.mem_nhds hmem_dom.2)
        exact (h2.comp (e j y.val) h1).contDiffAt
      have hT_fderiv_cont : ContinuousAt (fderiv ℝ T) (e j y.val) :=
        (hT_sm).continuousAt_fderiv (by simp)
      let L_y : ℝ := max 1 (‖fderiv ℝ T (e j y.val)‖ + 1)
      have h1 : ∀ᶠ x in 𝓝 (e j y.val), x ∈ (e j).target ∩ (e j).symm ⁻¹' (e j').source :=
        hT_dom_open.mem_nhds hmem_dom
      have h2 : ∀ᶠ x in 𝓝 (e j y.val), ‖fderiv ℝ T x‖ ≤ L_y := by
        filter_upwards [hT_fderiv_cont.eventually (Metric.ball_mem_nhds _ one_pos)] with x hx
        have hd : ‖fderiv ℝ T x - fderiv ℝ T (e j y.val)‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hx
        have htri : ‖fderiv ℝ T x‖ ≤ ‖fderiv ℝ T (e j y.val)‖ + 1 := by
          have := norm_sub_norm_le (fderiv ℝ T x) (fderiv ℝ T (e j y.val)); linarith
        exact htri.trans (le_max_right _ _)
      have h3 : ∀ᶠ x in 𝓝 (e j y.val), DifferentiableAt ℝ T x := by
        filter_upwards [hT_dom_open.mem_nhds hmem_dom] with x hx
        have hx1 : ContMDiffAt 𝓘(ℝ, E2) IP ∞ (e j).symm x :=
          (he_symm_sm j).contMDiffAt ((e j).open_target.mem_nhds hx.1)
        have hx2 : ContMDiffAt IP 𝓘(ℝ, E2) ∞ (e j') ((e j).symm x) :=
          (he_sm j').contMDiffAt ((e j').open_source.mem_nhds hx.2)
        exact (hx2.comp x hx1).contDiffAt.differentiableAt (by simp)
      obtain ⟨δ_y, hδ_y_pos, hδ_y⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
      refine ⟨δ_y, L_y, hδ_y_pos, le_max_left _ _, fun x hx ↦ (hδ_y (Metric.mem_ball.mp hx)).1,
        fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
      have hmv := (convex_ball (e j y.val) δ_y).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := T) (f' := fderiv ℝ T) (C := L_y)
        (fun x hx ↦ (hδ_y (Metric.mem_ball.mp hx)).2.2.hasFDerivAt.hasFDerivWithinAt)
        (fun x hx ↦ (hδ_y (Metric.mem_ball.mp hx)).2.1)
        hx₂ hx₁
      simpa only [dist_eq_norm, T, Function.comp_apply] using hmv
    choose δ_y L_y hδ_y_pos hL_y_ge _ hδ_lip using hloc_p
    let V_y (y : O) : Set Y := (e j).source ∩ (e j) ⁻¹' Metric.ball (e j y.val) (δ_y y / 2)
    have hV_y_open : ∀ y : O, IsOpen (V_y y) :=
      fun y ↦ (e j).continuousOn.isOpen_inter_preimage (e j).open_source Metric.isOpen_ball
    obtain ⟨t_o, ht_o⟩ := hO_comp.elim_finite_subcover V_y hV_y_open (fun y hy ↦ by
      refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_, Metric.mem_ball_self (half_pos (hδ_y_pos ⟨y, hy⟩))⟩
      obtain ⟨x, hx, rfl⟩ := hy.1; exact (e j).map_target (hKpad_tgt hx))
    have hsub_pad : ∀ (r : ℝ), r ≤ δ_pad / 8 → ∀ w ∈ K j,
        Metric.closedBall w (4 * r) ⊆ K_pad := fun r hr w hw x hx ↦
      Metric.mem_cthickening_of_dist_le x w (δ_pad / 2) (K j) hw (by
        have := Metric.mem_closedBall.mp hx; linarith)
    by_cases ht_empty : t_o.Nonempty
    · let R_p : ℝ := min (δ_pad / 8) ((t_o.image (fun y ↦ δ_y y / 16)).min' (ht_empty.image _))
      let L_p : ℝ := (t_o.image (fun y ↦ 2 * L_y y + 1)).max' (ht_empty.image _)
      have hRp_pos : 0 < R_p := lt_min (by positivity) (by
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.min'_mem (t_o.image (fun y ↦ δ_y y / 16)) (ht_empty.image _))
        rw [← hy]; linarith [hδ_y_pos y])
      have hLp_ge : 1 ≤ L_p := by
        obtain ⟨y, hy⟩ := ht_empty
        have hle := Finset.le_max' (t_o.image (fun y ↦ 2 * L_y y + 1)) (2 * L_y y + 1)
          (Finset.mem_image_of_mem _ hy)
        linarith [hL_y_ge y]
      refine ⟨R_p, L_p, hRp_pos, hLp_ge, fun r hr hr_le w hw ↦ ?_⟩
      by_cases hne : ∃ z₀ ∈ K j', (e j').symm z₀ ∈ (e j).symm '' Metric.closedBall w (4 * r)
      · obtain ⟨z₀, hz₀_K, ⟨x₀, hx₀_cb, hx₀_eq⟩⟩ := hne
        have hpad_sub := hsub_pad r (hr_le.trans (min_le_left _ _)) w hw
        have hx₀_pad : x₀ ∈ K_pad := hpad_sub hx₀_cb
        have hy₀_O : (e j').symm z₀ ∈ O := ⟨⟨x₀, hx₀_pad, hx₀_eq⟩, ⟨z₀, hz₀_K, rfl⟩⟩
        obtain ⟨y, hy_t, hy_V⟩ := mem_iUnion₂.mp (ht_o hy₀_O)
        have hRp_le : R_p ≤ δ_y y / 16 :=
          (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy_t))
        have hLp_ge_y : 2 * L_y y + 1 ≤ L_p :=
          Finset.le_max' (t_o.image (fun y ↦ 2 * L_y y + 1)) (2 * L_y y + 1) (Finset.mem_image_of_mem _ hy_t)
        have hx₀_ej : e j ((e j').symm z₀) = x₀ := by
          rw [← hx₀_eq, (e j).right_inv (hKpad_tgt hx₀_pad)]
        have hdx₀ : dist x₀ (e j y.val) < δ_y y / 2 :=
          Metric.mem_ball.mp (by simpa only [V_y, mem_inter_iff, mem_preimage, hx₀_ej] using hy_V.2)
        refine ⟨z₀, fun z hz_K ⟨x, hx_cb, hx_eq⟩ ↦ ?_⟩
        have hxx₀ : dist x x₀ ≤ 8 * r := by
          have h1 := Metric.mem_closedBall.mp hx_cb
          have h2 := Metric.mem_closedBall.mp hx₀_cb
          have ht := dist_triangle x w x₀
          rw [dist_comm w x₀] at ht; linarith
        have hx_b : x ∈ Metric.ball (e j y.val) (δ_y y) :=
          Metric.mem_ball.mpr (by linarith [dist_triangle x x₀ (e j y.val)])
        have hx₀_b : x₀ ∈ Metric.ball (e j y.val) (δ_y y) :=
          Metric.mem_ball.mpr (by linarith [hδ_y_pos y])
        have hlip := hδ_lip y x hx_b x₀ hx₀_b
        rw [hx_eq, (e j').right_inv ((hK j').2 hz_K), hx₀_eq,
          (e j').right_inv ((hK j').2 hz₀_K)] at hlip
        have hLy_pos : 0 < L_y y := by linarith [hL_y_ge y]
        calc dist z z₀ ≤ L_y y * dist x x₀ := hlip
          _ ≤ L_y y * (8 * r) := by gcongr
          _ < 4 * (2 * L_y y + 1) * r := by nlinarith
          _ ≤ 4 * L_p * r := by gcongr
      · push Not at hne
        exact ⟨0, fun z hz hmem ↦ (hne z hz hmem).elim⟩
    · refine ⟨δ_pad / 8, 1, by positivity, le_rfl, fun r _ hr_le w hw ↦
        ⟨0, fun z hz ⟨x, hx_cb, hx_eq⟩ ↦ ?_⟩⟩
      have hx_pad : x ∈ K_pad := hsub_pad r hr_le w hw hx_cb
      have hy_O : (e j').symm z ∈ O := ⟨⟨x, hx_pad, hx_eq⟩, ⟨z, hz, rfl⟩⟩
      obtain ⟨y', hy', _⟩ := mem_iUnion₂.mp (ht_o hy_O)
      exact (ht_empty ⟨y', hy'⟩).elim
  choose R_p L_p hRp_pos hLp_ge hpair_prop using hpair
  by_cases hm : m = 0
  · refine ⟨m, e, K, K_in, 1, 1, he_sm, he_symm_sm, hK, hK_in, hcov, one_pos, le_rfl,
      fun _ _ _ j ↦ False.elim (by have := j.isLt; omega)⟩
  · have _ : Nonempty (Fin m × Fin m) := ⟨(⟨0, Nat.pos_of_ne_zero hm⟩, ⟨0, Nat.pos_of_ne_zero hm⟩)⟩
    let R_tr : ℝ := (Finset.univ.image R_p).min' (Finset.univ_nonempty.image _)
    let L_tr : ℝ := (Finset.univ.image L_p).max' (Finset.univ_nonempty.image _)
    have hRtr_pos : 0 < R_tr := by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image R_p) (Finset.univ_nonempty.image _))
      dsimp [R_tr]; rw [← hp]; exact hRp_pos p
    have hLtr_ge : 1 ≤ L_tr := by
      obtain ⟨p⟩ := ‹Nonempty (Fin m × Fin m)›
      exact (hLp_ge p).trans (Finset.le_max' (Finset.univ.image L_p) (L_p p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
    refine ⟨m, e, K, K_in, R_tr, L_tr, he_sm, he_symm_sm, hK, hK_in, hcov, hRtr_pos, hLtr_ge,
      fun r hr hr_le j j' w hw ↦ ?_⟩
    have hr_p : r ≤ R_p (j, j') :=
      hr_le.trans (Finset.min'_le (Finset.univ.image R_p) (R_p (j, j')) (Finset.mem_image_of_mem _ (Finset.mem_univ (j, j'))))
    have hL_p_le : L_p (j, j') ≤ L_tr :=
      Finset.le_max' (Finset.univ.image L_p) (L_p (j, j')) (Finset.mem_image_of_mem _ (Finset.mem_univ (j, j')))
    obtain ⟨w', hw'⟩ := hpair_prop (j, j') r hr hr_p w hw
    exact ⟨w', fun z hz hmem ↦ (hw' z hz hmem).trans_le (by gcongr)⟩

end AmbientChartCover

/-! ## Section 2: Fine Limit-Plane & Bi-Lipschitz Chart Cover -/

section FineLimitPlaneCover

variable {M : Type} {E : Type*}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Strengthened per-point patch datum covering `W_inner ⊆ closure W_inner ⊆ W_open`
with tight `(1 / 1000)`-Lipschitz graph control and uniform chart/frame bi-Lipschitz
distortion `L_q`. -/
private structure FineLimitPlanePatch
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph D.atlas.manifold E2)
    (K_in : Fin m → Set E2) (τ : ℝ := 1 / 128) where
  y₀ : D.atlas.manifold
  i₀ : D.atlas.ι
  U_ret : Set D.atlas.manifold
  t_ret : Set E
  r_ret : E → D.atlas.manifold
  T₀ : SurfacePlane E
  e₀ : Fin 2 → E
  b_iso : Submodule.span ℝ (range e₀) ≃ₗᵢ[ℝ] ℂ
  coord : Submodule.span ℝ (range e₀) ≃ₗᵢ[ℝ] E2
  e_φ₀ : OpenPartialHomeomorph D.atlas.manifold (Submodule.span ℝ (range e₀))
  ρ₀ : ℝ
  L_q : ℝ
  W_open : Set D.atlas.manifold
  W_inner : Set D.atlas.manifold
  hU_ret_open : IsOpen U_ret
  ht_ret_open : IsOpen t_ret
  hr_ret_sm : ContMDiffOn 𝓘(ℝ, E) IP ∞ r_ret t_ret
  hr_ret_left : ∀ y ∈ U_ret, r_ret (D.atlas.immersion y) = y
  hr_ret_norm : ∀ z ∈ t_ret, r_ret z ∈ U_ret ∧
    z - D.atlas.immersion (r_ret z) ∈ TauCeti.normalSubspace IP D.atlas.immersion (r_ret z)
  himg_sub : D.atlas.immersion '' U_ret ⊆ t_ret
  he₀_ortho : Orthonormal ℝ e₀
  hproj_eq : (Submodule.span ℝ (range e₀)).starProjection = T₀.val
  hρ_pos : 0 < ρ₀
  hLq_ge : 1 ≤ L_q
  hW_open : IsOpen W_open
  hW_in_open : IsOpen W_inner
  hW_in_cl_sub : closure W_inner ⊆ W_open
  hW_cl_sub : closure W_open ⊆ U_ret ∩ range (D.atlas.ιMap i₀)
  hW_sub_e : W_open ⊆ e_φ₀.source
  hW_img_ball : D.atlas.immersion '' W_open ⊆ Metric.ball (D.atlas.immersion y₀) (2 * ρ₀)
  hball_tU : Metric.ball (D.atlas.immersion y₀) (4 * ρ₀) ⊆ t_ret ∩ D.atlas.U i₀
  htight_lip : ∀ z₁ ∈ D.atlas.D i₀ ∩ Metric.ball (D.atlas.immersion y₀) (4 * ρ₀),
    ∀ z₂ ∈ D.atlas.D i₀ ∩ Metric.ball (D.atlas.immersion y₀) (4 * ρ₀),
      ‖z₁ - z₂‖ ≤ (1001 / 1000 : ℝ) * ‖(Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (z₁ - z₂)‖
  hRet_deriv : ∀ z ∈ Metric.ball (D.atlas.immersion y₀) (4 * ρ₀),
    ‖fderiv ℝ (D.atlas.immersion ∘ r_ret) z - (Submodule.span ℝ (range e₀)).starProjection‖ ≤ 1 / 32
  hNorm_tilt : ∀ z ∈ Metric.ball (D.atlas.immersion y₀) (4 * ρ₀),
    ∀ n ∈ TauCeti.normalSubspace IP D.atlas.immersion (r_ret z),
      ‖(Submodule.span ℝ (range e₀)).orthogonalProjectionOnto n‖ ≤ (1 / 16 : ℝ) * ‖n‖
  hRet_lip : ∀ z₁ ∈ Metric.ball (D.atlas.immersion y₀) (3 * ρ₀),
    ∀ z₂ ∈ Metric.ball (D.atlas.immersion y₀) (3 * ρ₀),
      dist ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion (r_ret z₁)))
        ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion (r_ret z₂))) ≤
        (33 / 32 : ℝ) * dist z₁ z₂
  he_src : e_φ₀.source ⊆ U_ret ∩ range (D.atlas.ιMap i₀)
  he_tgt : Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion y₀)) (2 * ρ₀) ⊆ e_φ₀.target
  he_eq : EqOn e_φ₀ ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ D.atlas.immersion) e_φ₀.source
  he_sm : ContMDiffOn IP 𝓘(ℝ, Submodule.span ℝ (range e₀)) ∞ e_φ₀ e_φ₀.source
  he_symm_sm : ContMDiffOn 𝓘(ℝ, Submodule.span ℝ (range e₀)) IP ∞ e_φ₀.symm e_φ₀.target
  he_symm_lip : ∀ u₁ ∈ Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion y₀)) (2 * ρ₀),
    ∀ u₂ ∈ Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion y₀)) (2 * ρ₀),
      ‖D.atlas.immersion (e_φ₀.symm u₁) - D.atlas.immersion (e_φ₀.symm u₂)‖ ≤ 2 * ‖u₁ - u₂‖
  hball_in_W : ∀ y_c ∈ W_inner,
    e_φ₀.symm '' Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion y_c)) (ρ₀ / 2) ⊆
      W_open
  hW_in_e_ball : ∀ y_c ∈ W_inner,
    e_φ₀ y_c ∈ Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion y₀)) (ρ₀ / 4)
  hchart_bilip : ∀ (j : Fin m) (y_c : D.atlas.manifold),
    y_c ∈ W_inner → y_c ∈ (e j).symm '' K_in j →
      y_c ∈ (e j).source ∧
      Metric.ball (e j y_c) ρ₀ ⊆ (e j).target ∩ (e j).symm ⁻¹' e_φ₀.source ∧
      (∀ u₁ ∈ Metric.ball (e j y_c) ρ₀, ∀ u₂ ∈ Metric.ball (e j y_c) ρ₀,
        dist (e_φ₀ ((e j).symm u₁)) (e_φ₀ ((e j).symm u₂)) ≤ L_q * dist u₁ u₂) ∧
      Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion y_c)) ρ₀ ⊆
        e_φ₀.target ∩ e_φ₀.symm ⁻¹' (e j).source ∧
      (∀ v₁ ∈ Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion y_c)) ρ₀,
        ∀ v₂ ∈ Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto (D.atlas.immersion y_c)) ρ₀,
          dist (e j (e_φ₀.symm v₁)) (e j (e_φ₀.symm v₂)) ≤ L_q * dist v₁ v₂)
  hprecision : ∀ z ∈ Metric.ball (D.atlas.immersion y₀) (4 * ρ₀),
    ‖fderiv ℝ (D.atlas.immersion ∘ r_ret) z - (Submodule.span ℝ (range e₀)).starProjection‖ ≤ τ ∧
    DifferentiableAt ℝ (D.atlas.immersion ∘ r_ret) z
  hHighTilt : ∀ (y : E) (r : ℝ),
    Metric.closedBall y (2 * r) ⊆ Metric.ball (D.atlas.immersion y₀) (4 * ρ₀) →
    ∀ η > 0, ∀ᶠ k in atTop, (S (D.diag k)).area
      (D.compSet i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball y (2 * r) ∩
        {z | τ ≤ (S (D.diag k)).gaussTilt e₀ (1 / 256) z}) ≤ ENNReal.ofReal η
  hUnif : ∀ y_c ∈ W_inner, ∀ r ∈ Ioc (0 : ℝ) ρ₀,
    let x_c := D.atlas.immersion y_c
    Metric.closedBall x_c (3 * r) ⊆ Metric.ball (D.atlas.immersion y₀) (4 * ρ₀) ∧
    Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x_c) r ⊆ e_φ₀.target ∧
    (∀ z ∈ Metric.closedBall x_c (3 * r), r_ret z ∈ e_φ₀.source) ∧
    (∀ᶠ k in atTop,
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * (r / 4) ^ 2) ≤
        (S (D.diag k)).area
          (D.compSet i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x_c (r / 4) ∩
            {z | (S (D.diag k)).gaussTilt e₀ (1 / 256) z < τ})) ∧
    (∀ η > 0, ∀ᶠ k in atTop, ∀ m' ∈ D.compSet i₀ k,
      (S (D.diag k)).position m' ∈ Metric.closedBall x_c (3 * r) →
      ∃ z ∈ D.atlas.D i₀, dist ((S (D.diag k)).position m') z < η) ∧
    (∀ᶠ k in atTop, ∀ y ∈ Metric.ball x_c (r / 4), ∀ u ∈ Ioo (1 : ℝ) 2,
      ∀ m' ∈ D.compSet i₀ k,
        (S (D.diag k)).position m' ∈ Metric.sphere y (r * u) →
        r / 2 < dist ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ((S (D.diag k)).position m'))
          ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x_c)) ∧
    (∀ ε' > 0, ∀ᶠ k in atTop, ∀ m' ∈ D.compSet i₀ k,
      (S (D.diag k)).position m' ∈ Metric.closedBall x_c (3 * r) →
      dist (D.atlas.immersion (r_ret ((S (D.diag k)).position m')))
        ((S (D.diag k)).position m') < ε')

private abbrev FineLimitPlanePatch.P₀
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {D : UnconditionalShrinkerAtlasData M E S W ν θ Q}
    {m : ℕ} {e : Fin m → OpenPartialHomeomorph D.atlas.manifold E2}
    {K_in : Fin m → Set E2} {τ : ℝ} (p : FineLimitPlanePatch D e K_in τ) : Submodule ℝ E :=
  Submodule.span ℝ (range p.e₀)

omit [Nonempty M] in
/-- Build a `FineLimitPlanePatch` at any point `y₀ ∈ range (D.atlas.ιMap i₀)` with
`Λ {D.atlas.immersion y₀} < ENNReal.ofReal (1 / 16)`. -/
private theorem exists_fine_limit_plane_patch
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (Λ : Measure E) [Λ.Regular]
    (hΛ_vague : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph D.atlas.manifold E2)
    (he_sm : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_sm : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K_in : Fin m → Set E2) (hK_in_c : ∀ j, IsCompact (K_in j))
    (hK_in_tgt : ∀ j, K_in j ⊆ (e j).target)
    (y₀ : D.atlas.manifold) (i₀ : D.atlas.ι) (hy₀ : y₀ ∈ range (D.atlas.ιMap i₀))
    (hSmall : Λ {D.atlas.immersion y₀} < ENNReal.ofReal (1 / 16))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ p : FineLimitPlanePatch D e K_in τ, p.i₀ = i₀ ∧ y₀ ∈ p.W_inner := by
  classical
  let _ : LocallyCompactSpace D.atlas.manifold :=
    ChartedSpace.locallyCompactSpace Plane D.atlas.manifold
  let x₀ : E := D.atlas.immersion y₀
  have hSmall4 : Λ {x₀} < ENNReal.ofReal (1 / 4) :=
    hSmall.trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  obtain ⟨U_ret, t_ret, r_ret, T₀, e₀, P₀, b_iso, coord, e_φ₀, ρ₀, W_y₀,
    hU_open, hy₀_U, ht_open, hx₀_t, himg_sub, hr_sm, hr_left, hr_norm,
    he₀_ortho, hspan, hproj_eq, _, _, hρ₀_pos, hWy_open, hy₀_Wy, hWy_sub_e, _,
    hball_tU, _, hfderiv_eq, hRet_deriv, hNorm_tilt, hRet_lip,
    hy₀_e, he_src, he_tgt, he_eq, he_sm_φ, he_symm_sm_φ, he_symm_lip, _, hUnif⟩ :=
    exists_limit_plane_and_normalRetraction_patch_of_pos D Λ hΛ_vague y₀ i₀ hy₀ hSmall4 hτ
  subst hspan
  let P₀ : Submodule ℝ E := Submodule.span ℝ (range e₀)
  have he_y₀_val : e_φ₀ y₀ = P₀.orthogonalProjectionOnto x₀ := he_eq hy₀_e
  -- Step A: Shrink `ρ₁ ≤ ρ₀` so `‖fderiv (ι ∘ r_ret) z - P₀.starProjection‖ ≤ 1 / 2000`
  -- on `ball x₀ (4 * ρ₁)` and `D.atlas.D i₀ ∩ ball x₀ (4 * ρ₁) ⊆ D.atlas.immersion '' U_ret`.
  have hq_sm : ContDiffOn ℝ ∞ (D.atlas.immersion ∘ r_ret) t_ret :=
    (D.atlas.contMDiff_immersion.comp_contMDiffOn hr_sm).contDiffOn
  have hd_ret : HasFDerivAt (D.atlas.immersion ∘ r_ret)
      (Submodule.span ℝ (range e₀)).starProjection x₀ := by
    rw [hproj_eq, ← hfderiv_eq]
    exact ((hq_sm.contDiffAt (ht_open.mem_nhds hx₀_t)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨σ, hσ, hhigh⟩ := D.exists_highTilt_area_radius_of_pos i₀ hy₀ e₀ he₀_ortho
    (r_ret := r_ret) ((hU_open.eventually_mem hy₀_U).mono hr_left) hd_ret hτ
  have hq_fderiv_cont : ContinuousAt (fderiv ℝ (D.atlas.immersion ∘ r_ret)) x₀ :=
    ((hq_sm.contDiffAt (ht_open.mem_nhds hx₀_t))).continuousAt_fderiv (by simp)
  have htight_ev : ∀ᶠ z in 𝓝 x₀,
      ‖fderiv ℝ (D.atlas.immersion ∘ r_ret) z - P₀.starProjection‖ ≤ min τ (1 / 2000) ∧
      DifferentiableAt ℝ (D.atlas.immersion ∘ r_ret) z := by
    have h1 : ∀ᶠ z in 𝓝 x₀,
        ‖fderiv ℝ (D.atlas.immersion ∘ r_ret) z - P₀.starProjection‖ < min τ (1 / 2000) := by
      have hm : Metric.ball (P₀.starProjection) (min τ (1 / 2000)) ∈
          𝓝 (fderiv ℝ (D.atlas.immersion ∘ r_ret) x₀) := by
        rw [hfderiv_eq, ← hproj_eq]; exact Metric.ball_mem_nhds _ (lt_min hτ (by norm_num))
      filter_upwards [hq_fderiv_cont.eventually hm] with z hz
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h2 : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ (D.atlas.immersion ∘ r_ret) z := by
      filter_upwards [ht_open.mem_nhds hx₀_t] with z hz
      exact (hq_sm.contDiffAt (ht_open.mem_nhds hz)).differentiableAt (by simp)
    exact (h1.and h2).mono fun z ⟨a, b⟩ ↦ ⟨a.le, b⟩
  obtain ⟨δ_tight, hδ_tight_pos, hδ_tight⟩ := Metric.eventually_nhds_iff.mp htight_ev
  -- Ensure `D.atlas.D i₀ ∩ ball x₀ δ_D ⊆ D.atlas.immersion '' U_ret`.
  obtain ⟨a₀, ha₀_eq⟩ := hy₀
  have hx₀_G : D.atlas.G i₀ a₀.val = x₀ := by
    change D.atlas.G i₀ a₀.val = D.atlas.immersion y₀
    rw [← ha₀_eq, D.atlas.immersion_comp_ιMap]
  have hpre_U : D.atlas.ιMap i₀ ⁻¹' U_ret ∈ 𝓝 a₀ :=
    (D.atlas.ιMap_isOpenEmbedding i₀).continuous.continuousAt.preimage_mem_nhds
      (hU_open.mem_nhds (ha₀_eq.symm ▸ hy₀_U))
  have hG_inv_cont : ContinuousAt (fun z : E ↦ D.atlas.p i₀ z) x₀ :=
    (D.atlas.p i₀).continuous.continuousAt
  have hp_x₀ : D.atlas.p i₀ x₀ = a₀.val := by
    rw [← hx₀_G]; exact (D.atlas.chart i₀).2.2.2.1 a₀.val a₀.property
  have hU_in_p : ∃ O_p : Set Plane, IsOpen O_p ∧ a₀.val ∈ O_p ∧
      ∀ a ∈ O_p, ∃ ha : a ∈ D.atlas.V i₀, D.atlas.ιMap i₀ ⟨a, ha⟩ ∈ U_ret := by
    obtain ⟨O, hO_sub, hO_open, ha₀_O⟩ := mem_nhds_iff.mp hpre_U
    have h1 : IsOpen (Subtype.val '' O : Set Plane) :=
      (D.atlas.isOpen_V i₀).isOpenEmbedding_subtypeVal.isOpenMap O hO_open
    refine ⟨Subtype.val '' O, h1, ⟨a₀, ha₀_O, rfl⟩, ?_⟩
    rintro _ ⟨a, haO, rfl⟩
    exact ⟨a.property, hO_sub haO⟩
  obtain ⟨O_p, hO_p_open, ha₀_Op, hO_p_sub⟩ := hU_in_p
  obtain ⟨δ_D, hδ_D_pos, hδ_D⟩ := Metric.eventually_nhds_iff.mp
    (hG_inv_cont.preimage_mem_nhds (hp_x₀.symm ▸ hO_p_open.mem_nhds ha₀_Op))
  -- Step B: For each `j : Fin m` with `y₀ ∈ (e j).source`, obtain local bi-Lipschitz constants
  -- for `e_φ₀ ∘ (e j).symm` and `(e j) ∘ e_φ₀.symm`.
  have hbilip_j : ∀ j : Fin m, ∃ (δ_j L_j : ℝ), 0 < δ_j ∧ 1 ≤ L_j ∧
      (y₀ ∈ (e j).source →
        Metric.ball (e j y₀) (2 * δ_j) ⊆ (e j).target ∩ (e j).symm ⁻¹' e_φ₀.source ∧
        (∀ u₁ ∈ Metric.ball (e j y₀) (2 * δ_j), ∀ u₂ ∈ Metric.ball (e j y₀) (2 * δ_j),
          dist (e_φ₀ ((e j).symm u₁)) (e_φ₀ ((e j).symm u₂)) ≤ L_j * dist u₁ u₂) ∧
        Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * δ_j) ⊆
          e_φ₀.target ∩ e_φ₀.symm ⁻¹' (e j).source ∧
        (∀ v₁ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * δ_j),
          ∀ v₂ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * δ_j),
            dist (e j (e_φ₀.symm v₁)) (e j (e_φ₀.symm v₂)) ≤ L_j * dist v₁ v₂)) := by
    intro j
    by_cases hy_j : y₀ ∈ (e j).source
    · let f₁ : E2 → P₀ := e_φ₀ ∘ (e j).symm
      let f₂ : P₀ → E2 := e j ∘ e_φ₀.symm
      have hf₁_dom : IsOpen ((e j).target ∩ (e j).symm ⁻¹' e_φ₀.source) :=
        (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target e_φ₀.open_source
      have hf₁_mem : e j y₀ ∈ (e j).target ∩ (e j).symm ⁻¹' e_φ₀.source :=
        ⟨(e j).map_source hy_j, by
          change (e j).symm (e j y₀) ∈ e_φ₀.source; rwa [(e j).left_inv hy_j]⟩
      have hf₁_sm : ContDiffAt ℝ ∞ f₁ (e j y₀) := by
        have h1 : ContMDiffAt 𝓘(ℝ, E2) IP ∞ (e j).symm (e j y₀) :=
          (he_symm_sm j).contMDiffAt ((e j).open_target.mem_nhds hf₁_mem.1)
        have h2 : ContMDiffAt IP 𝓘(ℝ, P₀) ∞ e_φ₀ ((e j).symm (e j y₀)) :=
          he_sm_φ.contMDiffAt (e_φ₀.open_source.mem_nhds hf₁_mem.2)
        exact (h2.comp (e j y₀) h1).contDiffAt
      have hf₂_dom : IsOpen (e_φ₀.target ∩ e_φ₀.symm ⁻¹' (e j).source) :=
        e_φ₀.continuousOn_symm.isOpen_inter_preimage e_φ₀.open_target (e j).open_source
      have he_y₀ : e_φ₀ y₀ = P₀.orthogonalProjectionOnto x₀ := he_eq hy₀_e
      have hf₂_mem : P₀.orthogonalProjectionOnto x₀ ∈ e_φ₀.target ∩ e_φ₀.symm ⁻¹' (e j).source := by
        rw [← he_y₀]
        exact ⟨e_φ₀.map_source hy₀_e, by
          change e_φ₀.symm (e_φ₀ y₀) ∈ (e j).source; rwa [e_φ₀.left_inv hy₀_e]⟩
      have hf₂_sm : ContDiffAt ℝ ∞ f₂ (P₀.orthogonalProjectionOnto x₀) := by
        have h1 : ContMDiffAt 𝓘(ℝ, P₀) IP ∞ e_φ₀.symm (P₀.orthogonalProjectionOnto x₀) :=
          he_symm_sm_φ.contMDiffAt (e_φ₀.open_target.mem_nhds hf₂_mem.1)
        have h2 : ContMDiffAt IP 𝓘(ℝ, E2) ∞ (e j) (e_φ₀.symm (P₀.orthogonalProjectionOnto x₀)) :=
          (he_sm j).contMDiffAt ((e j).open_source.mem_nhds hf₂_mem.2)
        exact (h2.comp (P₀.orthogonalProjectionOnto x₀) h1).contDiffAt
      let L_j : ℝ := max 1 (max (‖fderiv ℝ f₁ (e j y₀)‖ + 1) (‖fderiv ℝ f₂ (P₀.orthogonalProjectionOnto x₀)‖ + 1))
      have hc₁ : ContinuousAt (fderiv ℝ f₁) (e j y₀) :=
        (hf₁_sm).continuousAt_fderiv (by simp)
      have hc₂ : ContinuousAt (fderiv ℝ f₂) (P₀.orthogonalProjectionOnto x₀) :=
        (hf₂_sm).continuousAt_fderiv (by simp)
      have hc₁_n : ContinuousAt (fun u ↦ ‖fderiv ℝ f₁ u‖) (e j y₀) := by
        let : NormedAddCommGroup (E2 →L[ℝ] ↥P₀) := ContinuousLinearMap.toNormedAddCommGroup
        exact continuous_norm.continuousAt.comp hc₁
      have h1_ev : ∀ᶠ u in 𝓝 (e j y₀), u ∈ (e j).target ∩ (e j).symm ⁻¹' e_φ₀.source ∧
          ‖fderiv ℝ f₁ u‖ ≤ L_j ∧ DifferentiableAt ℝ f₁ u := by
        filter_upwards [hf₁_dom.mem_nhds hf₁_mem,
          hc₁_n.eventually_mem (Iio_mem_nhds (lt_add_one ‖fderiv ℝ f₁ (e j y₀)‖)),
          hf₁_dom.mem_nhds hf₁_mem] with u hu hd hdu
        have hnorm : ‖fderiv ℝ f₁ u‖ ≤ ‖fderiv ℝ f₁ (e j y₀)‖ + 1 := le_of_lt hd
        have hsm₁ : ContDiffAt ℝ ∞ f₁ u := by
          have h1' : ContMDiffAt 𝓘(ℝ, E2) IP ∞ (e j).symm u :=
            (he_symm_sm j).contMDiffAt ((e j).open_target.mem_nhds hdu.1)
          have h2' : ContMDiffAt IP 𝓘(ℝ, P₀) ∞ e_φ₀ ((e j).symm u) :=
            he_sm_φ.contMDiffAt (e_φ₀.open_source.mem_nhds hdu.2)
          exact (h2'.comp u h1').contDiffAt
        exact ⟨hu, hnorm.trans ((le_max_left _ _).trans (le_max_right _ _)),
          hsm₁.differentiableAt (by simp)⟩
      have hc₂_n : ContinuousAt (fun v ↦ ‖fderiv ℝ f₂ v‖) (P₀.orthogonalProjectionOnto x₀) := by
        let : NormedAddCommGroup (↥P₀ →L[ℝ] E2) := ContinuousLinearMap.toNormedAddCommGroup
        exact continuous_norm.continuousAt.comp hc₂
      have h2_ev : ∀ᶠ v in 𝓝 (P₀.orthogonalProjectionOnto x₀),
          v ∈ e_φ₀.target ∩ e_φ₀.symm ⁻¹' (e j).source ∧
          ‖fderiv ℝ f₂ v‖ ≤ L_j ∧ DifferentiableAt ℝ f₂ v := by
        filter_upwards [hf₂_dom.mem_nhds hf₂_mem,
          hc₂_n.eventually_mem (Iio_mem_nhds (lt_add_one ‖fderiv ℝ f₂ (P₀.orthogonalProjectionOnto x₀)‖)),
          hf₂_dom.mem_nhds hf₂_mem] with v hv hd hdv
        have hnorm : ‖fderiv ℝ f₂ v‖ ≤ ‖fderiv ℝ f₂ (P₀.orthogonalProjectionOnto x₀)‖ + 1 := le_of_lt hd
        have hsm₂ : ContDiffAt ℝ ∞ f₂ v := by
          have h1' : ContMDiffAt 𝓘(ℝ, P₀) IP ∞ e_φ₀.symm v :=
            he_symm_sm_φ.contMDiffAt (e_φ₀.open_target.mem_nhds hdv.1)
          have h2' : ContMDiffAt IP 𝓘(ℝ, E2) ∞ (e j) (e_φ₀.symm v) :=
            (he_sm j).contMDiffAt ((e j).open_source.mem_nhds hdv.2)
          exact (h2'.comp v h1').contDiffAt
        exact ⟨hv, hnorm.trans ((le_max_right _ _).trans (le_max_right _ _)),
          hsm₂.differentiableAt (by simp)⟩
      obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.mp h1_ev
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.mp h2_ev
      let δ_j : ℝ := min δ₁ δ₂ / 2
      have hδ_j : 0 < δ_j := half_pos (lt_min hδ₁ hδ₂)
      refine ⟨δ_j, L_j, hδ_j, le_max_left _ _, fun _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
      · exact fun u hu ↦ (h₁ ((Metric.mem_ball.mp hu).trans_le (by dsimp [δ_j]; linarith [min_le_left δ₁ δ₂]))).1
      · intro u₁ hu₁ u₂ hu₂
        have hmv := (convex_ball (e j y₀) (2 * δ_j)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := f₁) (f' := fderiv ℝ f₁) (C := L_j)
          (fun u hu ↦ (h₁ ((Metric.mem_ball.mp hu).trans_le
            (by dsimp [δ_j]; linarith [min_le_left δ₁ δ₂]))).2.2.hasFDerivAt.hasFDerivWithinAt)
          (fun u hu ↦ (h₁ ((Metric.mem_ball.mp hu).trans_le
            (by dsimp [δ_j]; linarith [min_le_left δ₁ δ₂]))).2.1)
          hu₂ hu₁
        simpa only [dist_eq_norm, f₁, Function.comp_apply] using hmv
      · exact fun v hv ↦ (h₂ ((Metric.mem_ball.mp hv).trans_le (by dsimp [δ_j]; linarith [min_le_right δ₁ δ₂]))).1
      · intro v₁ hv₁ v₂ hv₂
        have hmv := (convex_ball (P₀.orthogonalProjectionOnto x₀) (2 * δ_j)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := f₂) (f' := fderiv ℝ f₂) (C := L_j)
          (fun v hv ↦ (h₂ ((Metric.mem_ball.mp hv).trans_le
            (by dsimp [δ_j]; linarith [min_le_right δ₁ δ₂]))).2.2.hasFDerivAt.hasFDerivWithinAt)
          (fun v hv ↦ (h₂ ((Metric.mem_ball.mp hv).trans_le
            (by dsimp [δ_j]; linarith [min_le_right δ₁ δ₂]))).2.1)
          hv₂ hv₁
        simpa only [dist_eq_norm, f₂, Function.comp_apply] using hmv
    · exact ⟨1, 1, one_pos, le_rfl, fun h ↦ absurd h hy_j⟩
  choose δ_j L_j hδ_j_pos hL_j_ge hbilip_prop using hbilip_j
  let δ_chart : ℝ := if hm : (Finset.univ : Finset (Fin m)).Nonempty then
    (Finset.univ.image δ_j).min' (hm.image _) else 1
  let L_q : ℝ := if hm : (Finset.univ : Finset (Fin m)).Nonempty then
    (Finset.univ.image L_j).max' (hm.image _) else 1
  have hδ_chart_pos : 0 < δ_chart := by
    dsimp [δ_chart]; split_ifs with hm
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image δ_j) (hm.image _))
      rw [← hj]; exact hδ_j_pos j
    · exact one_pos
  have hLq_ge : 1 ≤ L_q := by
    dsimp [L_q]; split_ifs with hm
    · obtain ⟨j, _⟩ := hm
      exact (hL_j_ge j).trans (Finset.le_max' (Finset.univ.image L_j) (L_j j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · exact le_rfl
  let ρ₁ : ℝ := min ρ₀ (min (δ_tight / 4) (min (δ_D / 4) δ_chart))
  have hρ₁_pos : 0 < ρ₁ :=
    lt_min hρ₀_pos (lt_min (by positivity) (lt_min (by positivity) hδ_chart_pos))
  have hρ₁_le_ρ₀ : ρ₁ ≤ ρ₀ := min_le_left _ _
  have h4ρ₁_tight : 4 * ρ₁ ≤ δ_tight := by
    linarith [min_le_right ρ₀ (min (δ_tight / 4) (min (δ_D / 4) δ_chart)),
      min_le_left (δ_tight / 4) (min (δ_D / 4) δ_chart)]
  have h4ρ₁_D : 4 * ρ₁ ≤ δ_D := by
    linarith [min_le_right ρ₀ (min (δ_tight / 4) (min (δ_D / 4) δ_chart)),
      min_le_right (δ_tight / 4) (min (δ_D / 4) δ_chart),
      min_le_left (δ_D / 4) δ_chart]
  have hρ₁_chart : ∀ j : Fin m, ρ₁ ≤ δ_j j := fun j ↦ by
    have h1 : ρ₁ ≤ δ_chart := by
      dsimp [ρ₁, δ_chart]
      rw [dite_eq_left ⟨j, Finset.mem_univ j⟩]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : δ_chart ≤ δ_j j := by
      dsimp [δ_chart]; rw [dite_eq_left ⟨j, Finset.mem_univ j⟩]
      exact Finset.min'_le (Finset.univ.image δ_j) (δ_j j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact h1.trans h2
  have hLj_le : ∀ j : Fin m, L_j j ≤ L_q := fun j ↦ by
    dsimp [L_q]; rw [dite_eq_left ⟨j, Finset.mem_univ j⟩]
    exact Finset.le_max' (Finset.univ.image L_j) (L_j j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  -- Step C: Choose open `W_open` and `W_inner` with `closure W_inner ⊆ W_open` and
  -- `closure W_open ⊆ U_ret ∩ range ιMap i₀`.
  let O_miss : Set D.atlas.manifold :=
    ⋂ (j : Fin m) (_ : y₀ ∉ (e j).source), ((e j).symm '' K_in j)ᶜ
  have hO_miss_open : IsOpen O_miss :=
    isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
      ((hK_in_c j).image_of_continuousOn ((e j).continuousOn_symm.mono (hK_in_tgt j))).isClosed.isOpen_compl
  have hy₀_miss : y₀ ∈ O_miss := by
    refine mem_iInter₂.mpr fun j hj ⟨x, hx, heq⟩ ↦ hj ?_
    rw [← heq]; exact (e j).map_target (hK_in_tgt j hx)
  let O_in : Set D.atlas.manifold :=
    ⋂ (j : Fin m) (_ : y₀ ∈ (e j).source), ((e j).source ∩ e j ⁻¹' Metric.ball (e j y₀) ρ₁)
  have hO_in_open : IsOpen O_in :=
    isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
      (e j).continuousOn.isOpen_inter_preimage (e j).open_source Metric.isOpen_ball
  have hy₀_in_O : y₀ ∈ O_in :=
    mem_iInter₂.mpr fun j hj ↦ ⟨hj, Metric.mem_ball_self hρ₁_pos⟩
  let W_base : Set D.atlas.manifold :=
    W_y₀ ∩ (U_ret ∩ range (D.atlas.ιMap i₀)) ∩
      (D.atlas.immersion ⁻¹' Metric.ball x₀ (ρ₁ / 4)) ∩
      (e_φ₀.source ∩ e_φ₀ ⁻¹' Metric.ball (P₀.orthogonalProjectionOnto x₀) (ρ₁ / 2))
  have hW_base_open : IsOpen W_base :=
    (((hWy_open.inter (hU_open.inter (D.atlas.ιMap_isOpenEmbedding i₀).isOpen_range)).inter
      (Metric.isOpen_ball.preimage D.atlas.contMDiff_immersion.continuous)).inter
      (e_φ₀.continuousOn.isOpen_inter_preimage e_φ₀.open_source Metric.isOpen_ball))
  have hy₀_base : y₀ ∈ W_base :=
    ⟨⟨⟨hy₀_Wy, hy₀_U, ha₀_eq ▸ mem_range_self a₀⟩, Metric.mem_ball_self (by positivity)⟩,
      hy₀_e, show e_φ₀ y₀ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (ρ₁ / 2) by rw [he_y₀_val]; exact Metric.mem_ball_self (by positivity)⟩
  -- Choose ρ₂ ≤ ρ₁ so `e_φ₀.symm '' ball (π₀ x₀) (2 * ρ₂) ⊆ W_base` and every radius matches `ρ₂`.
  have he0_symm : e_φ₀.symm (P₀.orthogonalProjectionOnto x₀) = y₀ := by
    rw [← he_y₀_val]; exact e_φ₀.left_inv hy₀_e
  have hcont_s : ContinuousAt e_φ₀.symm (P₀.orthogonalProjectionOnto x₀) :=
    e_φ₀.continuousOn_symm.continuousAt
      (e_φ₀.open_target.mem_nhds (he_tgt (Metric.mem_ball_self (by positivity))))
  obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := Metric.eventually_nhds_iff.mp
    (hcont_s.preimage_mem_nhds (he0_symm.symm ▸ hW_base_open.mem_nhds hy₀_base))
  let ρ₂ : ℝ := min ρ₁ (min (r_b / 2) (σ / 4))
  have hρ₂_pos : 0 < ρ₂ := lt_min hρ₁_pos (lt_min (half_pos hr_b_pos) (by positivity))
  have hρ₂b : ρ₂ ≤ r_b / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₂σ : ρ₂ ≤ σ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hρ₂_le_ρ₁ : ρ₂ ≤ ρ₁ := min_le_left _ _
  have hρ₂_le_ρ₀ : ρ₂ ≤ ρ₀ := hρ₂_le_ρ₁.trans hρ₁_le_ρ₀
  let W_open' : Set D.atlas.manifold :=
    e_φ₀.source ∩ e_φ₀ ⁻¹' Metric.ball (P₀.orthogonalProjectionOnto x₀) ρ₂
  let W_inner' : Set D.atlas.manifold :=
    e_φ₀.source ∩ e_φ₀ ⁻¹' Metric.ball (P₀.orthogonalProjectionOnto x₀) (ρ₂ / 4) ∩
      O_miss ∩ O_in
  have hW'_sub_base : W_open' ⊆ W_base := fun y ⟨hy_s, hy_b⟩ ↦ by
    have h1 : e_φ₀ y ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) r_b :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hy_b).trans_le
        (by linarith [hρ₂b]))
    have h2 := hr_b_sub h1
    rwa [e_φ₀.left_inv hy_s] at h2
  refine ⟨{
    y₀ := y₀
    i₀ := i₀
    U_ret := U_ret
    t_ret := t_ret
    r_ret := r_ret
    T₀ := T₀
    e₀ := e₀
    b_iso := b_iso
    coord := coord
    e_φ₀ := e_φ₀
    ρ₀ := ρ₂
    L_q := L_q
    W_open := W_open'
    W_inner := W_inner'
    hU_ret_open := hU_open
    ht_ret_open := ht_open
    hr_ret_sm := hr_sm
    hr_ret_left := hr_left
    hr_ret_norm := hr_norm
    himg_sub := himg_sub
    he₀_ortho := he₀_ortho
    hproj_eq := hproj_eq
    hρ_pos := hρ₂_pos
    hLq_ge := hLq_ge
    hW_open := e_φ₀.continuousOn.isOpen_inter_preimage e_φ₀.open_source Metric.isOpen_ball
    hW_in_open := ((e_φ₀.continuousOn.isOpen_inter_preimage e_φ₀.open_source Metric.isOpen_ball).inter
      hO_miss_open).inter hO_in_open
    hW_in_cl_sub := by
      dsimp only [W_inner', W_open']
      have hcomp : IsCompact (e_φ₀.symm '' Metric.closedBall (P₀.orthogonalProjectionOnto x₀) (ρ₂ / 4)) :=
        (isCompact_closedBall _ _).image_of_continuousOn
          (e_φ₀.continuousOn_symm.mono ((Metric.closedBall_subset_ball (by linarith)).trans he_tgt))
      refine (closure_minimal (s := W_inner') (fun y (hy : y ∈ W_inner') ↦ by
        obtain ⟨⟨⟨hy_s, hy_b⟩, _⟩, _⟩ := hy
        exact ⟨e_φ₀ y, Metric.ball_subset_closedBall hy_b, e_φ₀.left_inv hy_s⟩) hcomp.isClosed).trans ?_
      rintro _ ⟨v, hv_cb, rfl⟩
      have hv_ρ₂ : v ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) ρ₂ :=
        Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv_cb).trans_lt (by linarith))
      have hv_tgt : v ∈ e_φ₀.target :=
        he_tgt (Metric.mem_ball.mpr ((Metric.mem_ball.mp hv_ρ₂).trans_le (by linarith)))
      exact ⟨e_φ₀.map_target hv_tgt,
        show e_φ₀ (e_φ₀.symm v) ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) ρ₂ by
          rwa [e_φ₀.right_inv hv_tgt]⟩
    hW_cl_sub := by
      dsimp only [W_open']
      have hcomp : IsCompact (e_φ₀.symm '' Metric.closedBall (P₀.orthogonalProjectionOnto x₀) ρ₂) :=
        (isCompact_closedBall _ _).image_of_continuousOn
          (e_φ₀.continuousOn_symm.mono ((Metric.closedBall_subset_ball (by linarith)).trans he_tgt))
      refine (closure_minimal (s := W_open') (fun y (hy : y ∈ W_open') ↦ by
        obtain ⟨hy_s, hy_b⟩ := hy
        exact ⟨e_φ₀ y, Metric.ball_subset_closedBall hy_b, e_φ₀.left_inv hy_s⟩) hcomp.isClosed).trans ?_
      rintro _ ⟨v, hv_cb, rfl⟩
      have hv_rb : v ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) r_b :=
        Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv_cb).trans_lt
          (by linarith [hρ₂b]))
      exact (hr_b_sub hv_rb).1.1.2
    hW_sub_e := fun _ hy ↦ hy.1
    hW_img_ball := by
      rintro _ ⟨y, ⟨hy_s, hy_b⟩, rfl⟩
      have hu₁ : e_φ₀ y ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀) :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hy_b).trans_le (by linarith))
      have hu₂ : P₀.orthogonalProjectionOnto x₀ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀) :=
        Metric.mem_ball_self (by positivity)
      have hlip := he_symm_lip (e_φ₀ y) hu₁ (P₀.orthogonalProjectionOnto x₀) hu₂
      rw [e_φ₀.left_inv hy_s, he0_symm] at hlip
      rw [Metric.mem_ball, dist_eq_norm]
      have hb : ‖e_φ₀ y - P₀.orthogonalProjectionOnto x₀‖ < ρ₂ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy_b
      linarith
    hball_tU := (Metric.ball_subset_ball (by linarith)).trans hball_tU
    htight_lip := by
      intro z₁ hz₁ z₂ hz₂
      have hmem_ret : ∀ z ∈ D.atlas.D i₀ ∩ Metric.ball x₀ (4 * ρ₂),
          D.atlas.immersion (r_ret z) = z := fun z ⟨hzD, hzb⟩ ↦ by
        have h1 : D.atlas.p i₀ z ∈ O_p := hδ_D ((Metric.mem_ball.mp hzb).trans_le (by linarith))
        obtain ⟨ha, hιU⟩ := hO_p_sub _ h1
        have hGz : D.atlas.G i₀ (D.atlas.p i₀ z) = z :=
          ((D.atlas.chart i₀).regular.1 z ⟨hzD, (hball_tU (Metric.ball_subset_ball (by linarith) hzb)).2⟩).2
        have hι_eq : D.atlas.immersion (D.atlas.ιMap i₀ ⟨D.atlas.p i₀ z, ha⟩) = z := by
          rw [D.atlas.immersion_comp_ιMap]; exact hGz
        rw [← hι_eq, hr_left _ hιU]
      let g : E → E := fun z ↦ D.atlas.immersion (r_ret z) - P₀.starProjection z
      have hmv := (convex_ball x₀ (4 * ρ₂)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := g) (f' := fun z ↦ fderiv ℝ (D.atlas.immersion ∘ r_ret) z - P₀.starProjection)
        (C := 1 / 2000)
        (fun z hz ↦ by
          have hd := (hδ_tight ((Metric.mem_ball.mp hz).trans_le (by linarith))).2
          exact (hd.hasFDerivAt.sub P₀.starProjection.hasFDerivAt).hasFDerivWithinAt)
        (fun z hz ↦ (hδ_tight ((Metric.mem_ball.mp hz).trans_le (by linarith))).1.trans (min_le_right _ _))
        hz₂.2 hz₁.2
      have hgeq : g z₁ - g z₂ = (z₁ - z₂) - P₀.starProjection (z₁ - z₂) := by
        dsimp [g]
        rw [hmem_ret z₁ hz₁, hmem_ret z₂ hz₂, map_sub]
        abel
      rw [hgeq] at hmv
      have htri : ‖z₁ - z₂‖ - ‖P₀.starProjection (z₁ - z₂)‖ ≤
          ‖(z₁ - z₂) - P₀.starProjection (z₁ - z₂)‖ := norm_sub_norm_le _ _
      have hpn : ‖P₀.starProjection (z₁ - z₂)‖ = ‖P₀.orthogonalProjectionOnto (z₁ - z₂)‖ := rfl
      change ‖z₁ - z₂‖ ≤ (1001 / 1000 : ℝ) * ‖P₀.orthogonalProjectionOnto (z₁ - z₂)‖
      have hnorm_nn : 0 ≤ ‖z₁ - z₂‖ := norm_nonneg _
      have hp_nn : 0 ≤ ‖P₀.orthogonalProjectionOnto (z₁ - z₂)‖ := norm_nonneg _
      linarith
    hRet_deriv := fun z hz ↦ hproj_eq ▸ hRet_deriv z (Metric.ball_subset_ball (by linarith) hz)
    hNorm_tilt := fun z hz ↦ hNorm_tilt z (Metric.ball_subset_ball (by linarith) hz)
    hRet_lip := fun z₁ hz₁ z₂ hz₂ ↦
      hRet_lip z₁ (Metric.ball_subset_ball (by linarith) hz₁)
        z₂ (Metric.ball_subset_ball (by linarith) hz₂)
    he_src := he_src.trans inter_subset_left
    he_tgt := (Metric.ball_subset_ball (by linarith)).trans he_tgt
    he_eq := he_eq
    he_sm := he_sm_φ
    he_symm_sm := he_symm_sm_φ
    he_symm_lip := fun u₁ hu₁ u₂ hu₂ ↦
      he_symm_lip u₁ (Metric.ball_subset_ball (by linarith) hu₁)
        u₂ (Metric.ball_subset_ball (by linarith) hu₂)
    hball_in_W := by
      dsimp only [W_inner', W_open']
      rintro y_c hy_c _ ⟨v, hv_b, rfl⟩
      have h1 : dist (P₀.orthogonalProjectionOnto (D.atlas.immersion y_c))
          (P₀.orthogonalProjectionOnto x₀) < ρ₂ / 4 := by
        have := Metric.mem_ball.mp hy_c.1.1.2; rwa [he_eq hy_c.1.1.1] at this
      have h2 : dist v (P₀.orthogonalProjectionOnto (D.atlas.immersion y_c)) < ρ₂ / 2 :=
        Metric.mem_ball.mp hv_b
      have htri := dist_triangle v (P₀.orthogonalProjectionOnto (D.atlas.immersion y_c))
        (P₀.orthogonalProjectionOnto x₀)
      have hv_ρ₂ : v ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) ρ₂ :=
        Metric.mem_ball.mpr (by linarith)
      have hv_tgt : v ∈ e_φ₀.target :=
        he_tgt (Metric.mem_ball.mpr ((Metric.mem_ball.mp hv_ρ₂).trans_le (by linarith)))
      exact ⟨e_φ₀.map_target hv_tgt,
        show e_φ₀ (e_φ₀.symm v) ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) ρ₂ by
          rwa [e_φ₀.right_inv hv_tgt]⟩
    hW_in_e_ball := fun _ hy_c ↦ hy_c.1.1.2
    hchart_bilip := fun j y_c hy_c hy_K ↦ by
      have hy_j : y₀ ∈ (e j).source := by
        by_contra hnot
        exact (mem_iInter₂.mp hy_c.1.2 j hnot) hy_K
      have hpr := hbilip_prop j hy_j
      have hyc_in := mem_iInter₂.mp hy_c.2 j hy_j
      have hball_e : Metric.ball (e j y_c) ρ₂ ⊆ Metric.ball (e j y₀) (2 * δ_j j) :=
        fun u hu ↦ Metric.mem_ball.mpr (by
          have h1 := Metric.mem_ball.mp hu
          have h2 := Metric.mem_ball.mp hyc_in.2
          have htri := dist_triangle u (e j y_c) (e j y₀)
          have h3 : ρ₂ ≤ δ_j j := hρ₂_le_ρ₁.trans (hρ₁_chart j)
          have h4 : ρ₁ ≤ δ_j j := hρ₁_chart j
          linarith)
      have hball_φ : Metric.ball (P₀.orthogonalProjectionOnto (D.atlas.immersion y_c)) ρ₂ ⊆
          Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * δ_j j) :=
        fun v hv ↦ Metric.mem_ball.mpr (by
          have h1 := Metric.mem_ball.mp hv
          have h2 : dist (P₀.orthogonalProjectionOnto (D.atlas.immersion y_c))
              (P₀.orthogonalProjectionOnto x₀) < ρ₂ / 4 := by
            have := Metric.mem_ball.mp hy_c.1.1.2; rwa [he_eq hy_c.1.1.1] at this
          have htri := dist_triangle v (P₀.orthogonalProjectionOnto (D.atlas.immersion y_c))
            (P₀.orthogonalProjectionOnto x₀)
          have h3 : ρ₂ ≤ δ_j j := hρ₂_le_ρ₁.trans (hρ₁_chart j)
          linarith)
      refine ⟨hyc_in.1, hball_e.trans hpr.1,
        fun u₁ hu₁ u₂ hu₂ ↦ (hpr.2.1 u₁ (hball_e hu₁) u₂ (hball_e hu₂)).trans
          (mul_le_mul_of_nonneg_right (hLj_le j) dist_nonneg),
        hball_φ.trans hpr.2.2.1,
        fun v₁ hv₁ v₂ hv₂ ↦ (hpr.2.2.2 v₁ (hball_φ hv₁) v₂ (hball_φ hv₂)).trans
          (mul_le_mul_of_nonneg_right (hLj_le j) dist_nonneg)⟩
    hprecision := fun z hz ↦ by
      have h := hδ_tight ((Metric.mem_ball.mp hz).trans_le (by linarith))
      exact ⟨h.1.trans (min_le_left _ _), h.2⟩
    hHighTilt := fun y r h ↦ hhigh y r
      (h.trans (Metric.ball_subset_ball (by linarith [hρ₂σ])))
    hUnif := fun y_c hy_c r hr ↦ by
      have hy_Wy : y_c ∈ W_y₀ := (hW'_sub_base ⟨hy_c.1.1.1,
        Metric.ball_subset_ball (by linarith) hy_c.1.1.2⟩).1.1.1
      have hU := hUnif y_c hy_Wy r ⟨hr.1, hr.2.trans hρ₂_le_ρ₀⟩
      refine ⟨?_, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2⟩
      intro z hz
      have h1 : dist z (D.atlas.immersion y_c) ≤ 3 * r := Metric.mem_closedBall.mp hz
      have hu₁ : e_φ₀ y_c ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀) :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hy_c.1.1.2).trans_le (by linarith))
      have hu₂ : P₀.orthogonalProjectionOnto x₀ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀) :=
        Metric.mem_ball_self (by positivity)
      have hlip := he_symm_lip (e_φ₀ y_c) hu₁ (P₀.orthogonalProjectionOnto x₀) hu₂
      rw [e_φ₀.left_inv hy_c.1.1.1, he0_symm] at hlip
      have hb : ‖e_φ₀ y_c - P₀.orthogonalProjectionOnto x₀‖ < ρ₂ / 4 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy_c.1.1.2
      have h2 : dist (D.atlas.immersion y_c) x₀ < ρ₂ / 2 := by
        rw [dist_eq_norm]; linarith
      exact Metric.mem_ball.mpr (by linarith [dist_triangle z (D.atlas.immersion y_c) x₀, hr.2])
  }, rfl, ⟨⟨⟨hy₀_e, show e_φ₀ y₀ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (ρ₂ / 4) by rw [he_y₀_val]; exact Metric.mem_ball_self (by positivity)⟩, hy₀_miss⟩, hy₀_in_O⟩⟩

end FineLimitPlaneCover

/-! ## Section 3: Unconditional Single-`k` Local-Lift Gluing & Genus Bound -/

section UnconditionalGenusTransfer

/-- If a closed ball in a pseudometric space meets `Metric.ball c R` and is disjoint from
`Metric.sphere c R`, then it lies entirely inside `Metric.ball c R`. -/
private lemma closedBall_subset_ball_of_meets_of_disjoint_sphere
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {c p : P} {R d : ℝ} (_hd : 0 ≤ d)
    (hmeet : (Metric.closedBall p d ∩ Metric.ball c R).Nonempty)
    (hdisj : Disjoint (Metric.sphere c R) (Metric.closedBall p d)) :
    Metric.closedBall p d ⊆ Metric.ball c R := by
  intro x hx
  by_contra hx_not
  have hge : R ≤ dist x c := by
    simpa [Metric.mem_ball, not_lt] using hx_not
  obtain ⟨y, hy_cb, hy_b⟩ := hmeet
  have hlt : dist y c < R := Metric.mem_ball.mp hy_b
  have hconn : IsConnected (Metric.closedBall p d) :=
    ⟨⟨y, hy_cb⟩, (convex_closedBall p d).isPreconnected⟩
  have hcont : ContinuousOn (fun z : P ↦ dist z c) (Metric.closedBall p d) :=
    (continuous_id.dist continuous_const).continuousOn
  have hR_mem : R ∈ (fun z : P ↦ dist z c) '' Metric.closedBall p d :=
    hconn.isPreconnected.intermediate_value hy_cb hx hcont ⟨hlt.le, hge⟩
  obtain ⟨z, hz_cb, hz_eq⟩ := hR_mem
  have hz_sph : z ∈ Metric.sphere c R := by
    rwa [Metric.mem_sphere]
  exact Set.disjoint_left.mp hdisj hz_sph hz_cb

/-- Volume lower bound for a 2D ball minus finitely many closed balls of total radius
at most `R / 100`. -/
private lemma volume_ball_sdiff_tiny_closedBalls
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P₀ : Submodule ℝ E) (b_iso : P₀ ≃ₗᵢ[ℝ] ℂ)
    (c₀ : P₀) {R : ℝ} (hR : 0 < R)
    (t : Finset ι) (p : ι → P₀) (d : ι → ℝ)
    (hd : ∀ v ∈ t, 0 ≤ d v) (hsum : (∑ v ∈ t, d v) ≤ R / 100) :
    ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R ^ 2) ≤
      volume (b_iso '' (Metric.ball c₀ R \ ⋃ v ∈ t, Metric.closedBall (p v) (d v))) := by
  classical
  have hpi_coe : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
  have hvol_ball : volume (b_iso '' Metric.ball c₀ R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
    have himg : b_iso '' Metric.ball c₀ R = Metric.ball (b_iso c₀) R := by
      ext z; simp only [mem_image]
      refine ⟨?_, fun hz ↦ ⟨b_iso.symm z, ?_, b_iso.apply_symm_apply z⟩⟩
      · rintro ⟨u, hu, rfl⟩
        simpa [Metric.mem_ball, b_iso.isometry.dist_eq] using hu
      · rw [Metric.mem_ball, ← b_iso.isometry.dist_eq, b_iso.apply_symm_apply]
        exact Metric.mem_ball.mp hz
    rw [himg, Complex.volume_ball, hpi_coe, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hR.le, mul_comm]
  have hvol_holes : volume (b_iso '' ⋃ v ∈ t, Metric.closedBall (p v) (d v)) ≤
      ENNReal.ofReal (Real.pi * (R / 100) ^ 2) := by
    have himg : b_iso '' ⋃ v ∈ t, Metric.closedBall (p v) (d v) =
        ⋃ v ∈ t, Metric.closedBall (b_iso (p v)) (d v) := by
      ext z; simp only [mem_image, mem_iUnion₂]
      refine ⟨?_, fun ⟨v, hv, hzv⟩ ↦ ⟨b_iso.symm z, ⟨v, hv, ?_⟩, b_iso.apply_symm_apply z⟩⟩
      · rintro ⟨u, ⟨v, hv, huv⟩, rfl⟩
        exact ⟨v, hv, by simpa [Metric.mem_closedBall, b_iso.isometry.dist_eq] using huv⟩
      · rw [Metric.mem_closedBall, ← b_iso.isometry.dist_eq, b_iso.apply_symm_apply]
        exact Metric.mem_closedBall.mp hzv
    rw [himg]
    have hsq_sum : ∑ v ∈ t, d v ^ 2 ≤ (∑ v ∈ t, d v) ^ 2 := by
      revert hd
      refine Finset.induction_on t (by simp) fun a s ha ih hnn ↦ ?_
      have hnn_a : 0 ≤ d a := hnn a (Finset.mem_insert_self a s)
      have hnn_s : ∀ v ∈ s, 0 ≤ d v := fun v hv ↦ hnn v (Finset.mem_insert_of_mem hv)
      have hsum_s : 0 ≤ ∑ v ∈ s, d v := Finset.sum_nonneg hnn_s
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      nlinarith [ih hnn_s]
    calc volume (⋃ v ∈ t, Metric.closedBall (b_iso (p v)) (d v))
        ≤ ∑ v ∈ t, volume (Metric.closedBall (b_iso (p v)) (d v)) := measure_biUnion_finset_le t _
      _ = ∑ v ∈ t, ENNReal.ofReal (Real.pi * d v ^ 2) :=
          Finset.sum_congr rfl fun v hv ↦ by
            rw [Complex.volume_closedBall, hpi_coe, ENNReal.ofReal_mul Real.pi_pos.le,
              ENNReal.ofReal_pow (hd v hv), mul_comm]
      _ = ENNReal.ofReal (∑ v ∈ t, Real.pi * d v ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun v _ ↦ by positivity]
      _ = ENNReal.ofReal (Real.pi * ∑ v ∈ t, d v ^ 2) := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (Real.pi * (R / 100) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hnn : 0 ≤ ∑ v ∈ t, d v := Finset.sum_nonneg hd
          exact mul_le_mul_of_nonneg_left (hsq_sum.trans (by nlinarith)) Real.pi_pos.le
  rw [Set.image_sdiff b_iso.injective]
  let A_set := b_iso '' Metric.ball c₀ R
  let H_set := b_iso '' ⋃ v ∈ t, Metric.closedBall (p v) (d v)
  have hsub_vol : volume A_set ≤ volume (A_set \ H_set) + volume H_set :=
    (measure_mono fun x hx ↦ by by_cases h : x ∈ H_set; exact Or.inr h; exact Or.inl ⟨hx, h⟩).trans
      (measure_union_le _ _)
  have hadd_eq : ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R ^ 2) +
      ENNReal.ofReal (Real.pi * (R / 100) ^ 2) = ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hfin_h : volume H_set ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_holes
  have hle2 : ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R ^ 2) + volume H_set ≤
      volume (A_set \ H_set) + volume H_set :=
    (add_le_add_right hvol_holes _).trans ((hadd_eq.trans hvol_ball.symm).le.trans hsub_vol)
  exact (ENNReal.add_le_add_iff_right hfin_h).mp hle2

/-- Helper turning a real `area.real` upper bound on a ball into an `area` `ENNReal` bound. -/
private lemma area_le_of_area_real_lt
    {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : ProperImmersedSurfaceSlice M E) (comp : Set M) (x : E) {s b : ℝ}
    (hfin_lt : S.area.real (comp ∩ S.position ⁻¹' Metric.ball x s) < b) :
    S.area (comp ∩ S.position ⁻¹' Metric.ball x s) ≤ ENNReal.ofReal b := by
  let _ := S.isFiniteMeasureOnCompacts_varifold
  let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass S.varifold
  have hlt : surfaceVarifoldMass S.varifold (Metric.closedBall x s) < ⊤ :=
    (isCompact_closedBall x s).measure_lt_top
  rw [S.surfaceVarifoldMass_eq,
    Measure.map_apply S.proper.continuous.measurable Metric.isClosed_closedBall.measurableSet]
    at hlt
  have hne : S.area (comp ∩ S.position ⁻¹' Metric.ball x s) ≠ ⊤ :=
    ne_of_lt ((measure_mono (inter_subset_right.trans
      (preimage_mono Metric.ball_subset_closedBall))).trans_lt hlt)
  calc S.area (comp ∩ S.position ⁻¹' Metric.ball x s)
      = ENNReal.ofReal (S.area.real (comp ∩ S.position ⁻¹' Metric.ball x s)) :=
        (ENNReal.ofReal_toReal hne).symm
    _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hfin_lt.le

/-- Any `C^∞` map `ρ : M → Y` between 2-manifolds that has a local smooth right inverse `e`
at `y = ρ x` with `e y = x` has surjective, hence injective, differential `mfderiv ρ x`. -/
private lemma injective_mfderiv_of_local_right_inverse
    {M Y : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [TopologicalSpace Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {ρ : M → Y} {e : OpenPartialHomeomorph Y M} {x : M} {y : Y}
    (hρ_at : ContMDiffAt IP IP ∞ ρ x)
    (he_src : y ∈ e.source) (he_eq : e y = x)
    (he_sm : ContMDiffOn IP IP ∞ e e.source)
    (hcomp : ∀ᶠ w in 𝓝 y, ρ (e w) = w) :
    Injective (mfderiv IP IP ρ x) := by
  subst he_eq
  have hρ_md : MDifferentiableAt IP IP ρ (e y) := hρ_at.mdifferentiableAt (by decide)
  have he_md : MDifferentiableAt IP IP e y :=
    (he_sm.contMDiffAt (e.open_source.mem_nhds he_src)).mdifferentiableAt (by decide)
  have h1 := mfderiv_comp y hρ_md he_md
  have h2 : mfderiv IP IP (ρ ∘ e) y = mfderiv IP IP (id : Y → Y) y :=
    Filter.EventuallyEq.mfderiv_eq hcomp
  rw [mfderiv_id] at h2
  have hchain := h1.symm.trans h2
  have hsurj : Surjective (mfderiv IP IP ρ (e y)) := by
    intro v
    let v' : TangentSpace IP y := v
    refine ⟨mfderiv IP IP e y v', ?_⟩
    have hv := congrArg (fun L : Plane →L[ℝ] Plane ↦ L v') hchain
    exact hv
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (TangentSpace IP (e y)) =
      Module.finrank ℝ (TangentSpace IP (ρ (e y))) from rfl)).mpr hsurj


private lemma exists_lift_tilt_cutoff {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ τ ∈ Ioc (0 : ℝ) (1 / 128),
      τ + Real.sqrt ((2 * τ) ^ 2 + 2 * (1 / 256) * (2 * τ)) < ρ := by
  let f (τ : ℝ) := τ + Real.sqrt ((2 * τ) ^ 2 + 2 * (1 / 256) * (2 * τ))
  have hc : Continuous f := by unfold f; fun_prop
  have he : ∀ᶠ τ in 𝓝[>] (0 : ℝ), f τ < ρ :=
    (hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa [f] using hρ : f 0 < ρ)))
  obtain ⟨τ, hτ, ht⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi 0).and he |>.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 128)))).exists
  exact ⟨τ, ⟨hτ.1, ht.le⟩, hτ.2⟩

set_option maxHeartbeats 6000000 in
/-- First fix the precision of the local normal projections, then the
finite charts and component labels. Arbitrarily small displacement and
two simultaneous seam covers are available on the resulting tail. The
second cover consists of disjoint chart disks with a common target margin.
Only the open image of the lift is identified here. -/
public theorem UnconditionalShrinkerAtlasData.exists_controlled_subsurface_lifts
    {M : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F_flow : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C : ℝ} {B_fn : ℝ → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hsel : HasGaussianBlowupSelection F_flow μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (F : Finset D.atlas.ι) (S_good : CompactSmoothSubsurface D.atlas.manifold ∞)
    (hF : S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i))
    (hsmall16 : ∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (I : Finset D.atlas.ι) (m : ℕ) (e : Fin m → OpenPartialHomeomorph D.atlas.manifold E2)
      (K : Fin m → Set E2) (R : ℝ), 0 < R ∧
      (∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target) ∧
      (∀ j, IsCompact (K j) ∧ Metric.cthickening (2 * R) (K j) ⊆ (e j).target) ∧
      ∃ (n : ℕ) (O : Fin n → Set D.atlas.manifold) (label : Fin n → D.atlas.ι),
        (∀ j, IsOpen (O j)) ∧ S_good.carrier ⊆ ⋃ j, O j ∧
        (∀ j, O j ⊆ range (D.atlas.ιMap (label j))) ∧
        ∀ {ζ η : ℝ}, 0 < ζ → 0 < η → ∀ᶠ k in atTop,
      ∃ (S_p : CompactSmoothSubsurface D.atlas.manifold ∞) (V : Set D.atlas.manifold)
        (Φ : D.atlas.manifold → M) (hV : IsOpen V),
        S_p.carrier ⊆ V ∧ S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect ∧
        ContMDiffOn IP IP ∞ Φ V ∧ InjOn Φ V ∧
        (∀ y ∈ V, ∃ g : OpenPartialHomeomorph D.atlas.manifold M,
          y ∈ g.source ∧ g.source ⊆ V ∧ EqOn g Φ g.source) ∧
        ∃ (t : Finset ℕ) (c : ℕ → E) (s : ℕ → ℝ),
          (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i < η) ∧
          S_good.carrier \ D.atlas.immersion ⁻¹' (⋃ i ∈ t, Metric.closedBall (c i) (s i)) ⊆ V ∧
          (∀ y ∈ V, dist ((S (D.diag k)).position (Φ y)) (D.atlas.immersion y) < ζ ∧
            ∃ i ∈ I, y ∈ range (D.atlas.ιMap i) ∧ Φ y ∈ D.compSet i k) ∧
          (∀ j, ∀ y ∈ V ∩ O j, Φ y ∈ D.compSet (label j) k) ∧
          (∀ y ∈ V, ∃ A : E → E,
            DifferentiableAt ℝ A ((S (D.diag k)).position (Φ y)) ∧
            (∀ᶠ w in 𝓝 y, A ((S (D.diag k)).position (Φ w)) = D.atlas.immersion w) ∧
            ‖fderiv ℝ A ((S (D.diag k)).position (Φ y)) -
              ((S (D.diag k)).tangentPlane (Φ y)).val‖ ≤ ρ) ∧
          (∃ l : List (Fin m × E2 × ℝ),
            (∀ p ∈ l, 0 < p.2.2 ∧ p.2.2 < R ∧
              (Metric.closedBall p.2.1 p.2.2 ∩ K p.1).Nonempty ∧
              Metric.closedBall p.2.1 R ⊆ (e p.1).target) ∧
            l.Pairwise (fun p q ↦ Disjoint ((e p.1).symm '' Metric.closedBall p.2.1 p.2.2)
              ((e q.1).symm '' Metric.closedBall q.2.1 q.2.2)) ∧
            S_good.carrier \ (⋃ p ∈ l, (e p.1).symm '' Metric.closedBall p.2.1 p.2.2) ⊆ V ∧
            (l.map (fun p ↦ p.2.2)).sum < η) ∧
          ∃ hI : IsOpen (Φ '' V),
            ∃ e : Diffeomorph IP IP (⟨V, hV⟩ : TopologicalSpace.Opens D.atlas.manifold)
                (⟨Φ '' V, hI⟩ : TopologicalSpace.Opens M) ∞,
              (∀ y, (e y).val = Φ y.val) ∧
              ∀ z, (S (D.diag k)).position z.val - D.atlas.immersion (e.symm z).val ∈
                TauCeti.normalSubspace IP D.atlas.immersion (e.symm z).val := by
  classical
  let _ : LocallyCompactSpace D.atlas.manifold :=
    ChartedSpace.locallyCompactSpace Plane D.atlas.manifold
  have hΛ_vague : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ :=
    hsel.1.2.2.2.2.2.2.1.comp D.strictMono_diag.tendsto_atTop
  have hSmooth_k : ∀ k, ContMDiff IP 𝓘(ℝ, E) ∞ (S (D.diag k)).position :=
    fun k ↦ (hsel.1.2.2.2.1 (D.diag k)).2.2.2.2.1
  have hC3_k : ∀ k i, ContDiffOn ℝ 3
      ((S (D.diag k)).position ∘ (S (D.diag k)).inverse i) ((S (D.diag k)).charts i).target :=
    fun k ↦ (hsel.1.2.2.2.1 (D.diag k)).2.2.2.2.2.1
  -- Handle empty `S_good` immediately.
  by_cases hS_ne : S_good.carrier.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hS_ne
    let f : D.atlas.manifold → M := fun _ ↦ Classical.arbitrary M
    have hloc : ∀ y ∈ (∅ : Set D.atlas.manifold), ∃ g : OpenPartialHomeomorph D.atlas.manifold M,
        y ∈ g.source ∧ g.source ⊆ ∅ ∧ EqOn g f g.source := fun _ h ↦ h.elim
    obtain ⟨hI, e, he, _⟩ := exists_diffeomorph_image_of_local_left_inverse
      isOpen_empty (Φ := f) contMDiffOn_empty (injOn_empty _) hloc
      (fun _ : Empty ↦ univ) (fun _ ↦ isOpen_univ) (empty_subset _)
      (fun i ↦ nomatch i) (fun _ _ hy ↦ hy.1.elim)
    refine ⟨∅, 0, Fin.elim0, Fin.elim0, 1, zero_lt_one, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, 0, Fin.elim0, Fin.elim0,
      fun j ↦ Fin.elim0 j, hS_ne.subset.trans (empty_subset _), fun j ↦ Fin.elim0 j, ?_⟩
    intro ζ η _ hη
    refine Eventually.of_forall fun k ↦ ⟨S_good, ∅, f, isOpen_empty, hS_ne.subset,
      le_rfl, contMDiffOn_empty, injOn_empty _, hloc, ∅, fun _ ↦ 0, fun _ ↦ 0, ?_,
      by simpa using hη, sdiff_subset.trans hS_ne.subset, fun _ hy ↦ hy.elim,
      fun j ↦ Fin.elim0 j, fun _ hy ↦ hy.elim, ⟨[], by simp, .nil, sdiff_subset.trans hS_ne.subset, by simpa using hη⟩,
      hI, e, he, ?_⟩
    · simp
    · intro z
      exact (e.symm z).property.elim
  -- Step 1: Compact neighborhood `K_cl := closure W_pre` inside `⋃ i ∈ F, range (ιMap i)` with atoms `< 1/16`.
  obtain ⟨W_pre, hW_pre_open, hS_W_pre, hK_cl_comp, hK_cl_F, hK_cl_small16⟩ :=
    exists_compact_nhd_in_atom_and_atlas D Λ hΛ_vague S_good hF hsmall16
  let K_cl : Set D.atlas.manifold := closure W_pre
  have hK_cl_ne : K_cl.Nonempty := hS_ne.mono (hS_W_pre.trans subset_closure)
  -- Step 2: Finite smooth ambient `E2`-chart cover `(m, e, K, K_in, R_tr, L_tr)` of `K_cl`.
  obtain ⟨m, e, K, K_in, R_tr, L_tr, he_sm, he_symm_sm, hK_prop, hK_in_prop, hK_cl_cov,
    hR_tr_pos, hL_tr_ge, hDist_tr⟩ :=
    exists_finite_E2_chart_cover_with_distortion hK_cl_comp
  have hm_pos : 0 < m := by
    obtain ⟨y, hy⟩ := hK_cl_ne
    obtain ⟨j, _⟩ := mem_iUnion.mp (hK_cl_cov hy)
    exact Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j
  -- Step 3: `S_good`-independent merge constant `L ≥ 2` for `(e, K)`.
  obtain ⟨L, hL_ge2, hExcise⟩ :=
    exists_subsurface_avoiding_locally_tiny_seam_balls_uncond e he_sm he_symm_sm K
      (fun j ↦ (hK_prop j).1) (fun j ↦ (hK_prop j).2)
  -- Step 4: Finite `FineLimitPlanePatch` cover `{p q}_{q : Fin M_cov}` of `K_cl`.
  obtain ⟨τ, ⟨hτ, hτle⟩, hcutoff⟩ := exists_lift_tilt_cutoff hρ
  have hτ₂ : 2 * τ ≤ 1 / 64 := by linarith
  have hex_patch : ∀ y : K_cl, ∃ p : FineLimitPlanePatch D e K_in τ,
      y.val ∈ p.W_inner := fun y ↦ by
    obtain ⟨i₀, _, hi₀⟩ := mem_iUnion₂.mp (hK_cl_F y.2)
    obtain ⟨p, _, hyp⟩ := exists_fine_limit_plane_patch D Λ hΛ_vague e he_sm he_symm_sm K_in
      (fun j ↦ (hK_in_prop j).1)
      (fun j ↦ (hK_in_prop j).2.trans (interior_subset.trans (hK_prop j).2))
      y.val i₀ hi₀ (hK_cl_small16 y.val y.2) hτ
    exact ⟨p, hyp⟩
  choose patch_of hpatch_mem using hex_patch
  obtain ⟨t_cov, ht_cov⟩ := hK_cl_comp.elim_finite_subcover
    (fun y : K_cl ↦ (patch_of y).W_inner)
    (fun y ↦ (patch_of y).hW_in_open)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hpatch_mem ⟨y, hy⟩⟩)
  let M_cov : ℕ := t_cov.card
  let eqv_cov : Fin M_cov ≃ t_cov := t_cov.equivFin.symm
  let p : Fin M_cov → FineLimitPlanePatch D e K_in τ := fun q ↦ patch_of (eqv_cov q).val
  have hp_cov : K_cl ⊆ ⋃ q : Fin M_cov, (p q).W_inner := by
    intro y hy
    obtain ⟨y₀, hy₀t, hy_in⟩ := mem_iUnion₂.mp (ht_cov hy)
    refine mem_iUnion.mpr ⟨eqv_cov.symm ⟨y₀, hy₀t⟩, ?_⟩
    have heq : eqv_cov (eqv_cov.symm ⟨y₀, hy₀t⟩) = ⟨y₀, hy₀t⟩ := eqv_cov.apply_symm_apply _
    change y ∈ (patch_of (eqv_cov (eqv_cov.symm ⟨y₀, hy₀t⟩)).val).W_inner
    rwa [heq]
  have hMcov_ne : (Finset.univ : Finset (Fin M_cov)).Nonempty := by
    obtain ⟨y, hy⟩ := hK_cl_ne
    obtain ⟨q, _⟩ := mem_iUnion.mp (hp_cov hy)
    exact ⟨q, Finset.mem_univ q⟩
  -- Overlap retraction/compSet agreement and global injectivity thresholds on `{p_q.W_open}`.
  obtain ⟨ε_ov, K_ov, hε_ov_pos, hOv_eq⟩ :=
    exists_overlap_retraction_and_compSet_eq D hK_cl_comp
      (fun q ↦ (p q).W_open) (fun q ↦ (p q).U_ret) (fun q ↦ (p q).t_ret)
      (fun q ↦ (p q).ht_ret_open) (fun q ↦ (p q).r_ret) (fun q ↦ (p q).hr_ret_sm)
      (fun q ↦ (p q).hr_ret_left) (fun q ↦ (p q).hr_ret_norm) (fun q ↦ (p q).himg_sub)
      (fun q ↦ (p q).i₀) (fun q ↦ (p q).hW_cl_sub)
  have hcov_open : K_cl ⊆ ⋃ q, (p q).W_open := fun y hy ↦ by
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hp_cov hy)
    exact mem_iUnion.mpr ⟨q, (p q).hW_in_cl_sub (subset_closure hq)⟩
  obtain ⟨ε_glob, K_glob, hε_glob_pos, hGlob⟩ :=
    D.exists_normal_lift_diffeomorph hK_cl_comp
      (fun q ↦ (p q).W_open) (fun q ↦ (p q).U_ret) (fun q ↦ (p q).hW_open) hcov_open
      (fun q ↦ (p q).t_ret) (fun q ↦ (p q).ht_ret_open) (fun q ↦ (p q).r_ret)
      (fun q ↦ (p q).hr_ret_sm) (fun q ↦ (p q).hr_ret_left)
      (fun q ↦ (p q).hr_ret_norm) (fun q ↦ (p q).himg_sub)
      (fun q ↦ (p q).i₀) (fun q ↦ (p q).hW_cl_sub)
  -- The coarse cover, including its material labels, is independent of k.
  obtain ⟨R_disk, hR_disk, hpad, hmerge⟩ := exists_patch_disk_budget e he_sm he_symm_sm K
    (fun j ↦ (hK_prop j).1) (fun j ↦ (hK_prop j).2)
  refine ⟨Finset.univ.image fun q : Fin M_cov ↦ (p q).i₀, m, e, K, R_disk, hR_disk, he_sm,
    he_symm_sm, fun j ↦ ⟨(hK_prop j).1, hpad j⟩, M_cov, fun j ↦ (p j).W_open,
    fun j ↦ (p j).i₀, fun j ↦ (p j).hW_open, (hS_W_pre.trans subset_closure).trans hcov_open,
    fun j ↦ subset_closure.trans ((p j).hW_cl_sub.trans inter_subset_right), ?_⟩
  intro ζ η hζ hη
  let L_dist : ℝ := max 1 (max L_tr ((Finset.univ.image fun q : Fin M_cov ↦ (p q).L_q).max'
    (hMcov_ne.image _)))
  have hL_dist_ge1 : 1 ≤ L_dist := le_max_left _ _
  have hL_tr_le : L_tr ≤ L_dist := (le_max_left _ _).trans (le_max_right _ _)
  have hLq_le : ∀ q : Fin M_cov, (p q).L_q ≤ L_dist := fun q ↦
    (Finset.le_max' (Finset.univ.image fun q : Fin M_cov ↦ (p q).L_q) (p q).L_q
      (Finset.mem_image_of_mem _ (Finset.mem_univ q))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  let L_dist' : ℝ := L_dist ^ 2
  have hL_dist'_ge1 : 1 ≤ L_dist' := by nlinarith
  have hL_dist_le_sq : L_dist ≤ L_dist' := by nlinarith
  let N_ov : ℝ := ((m : ℝ) + 1) * (16 * L_dist ^ 3 + 1) ^ 2
  have hN_ov_ge1 : 1 ≤ N_ov := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hL3 : (0 : ℝ) ≤ L_dist ^ 3 := by positivity
    have h2 : (1 : ℝ) ≤ (16 * L_dist ^ 3 + 1) ^ 2 := by nlinarith
    nlinarith
  let C_comb : ℝ := 15 * N_ov * L_dist
  have hC_comb_pos : 0 < C_comb := by positivity
  let C_seam : ℝ := 2 * L_dist * C_comb
  have hC_seam_pos : 0 < C_seam := by positivity
  -- Steps 5–6. Keep the whole subsurface. A fixed finite net suffices
  -- because the high-tilt area vanishes separately on each chosen sheet.
  obtain ⟨W'_pre, hW'_pre_open, hS₁_W', hK'_cl_sub_W, hK'_cl_comp⟩ :=
    exists_open_between_and_isCompact_closure S_good.isCompact_carrier hW_pre_open hS_W_pre
  let K'_cl : Set D.atlas.manifold := closure W'_pre
  have hK'_cl_sub_K : K'_cl ⊆ K_cl := hK'_cl_sub_W.trans subset_closure
  obtain ⟨R_max, hR_max_pos, hExcise_S₁⟩ := hExcise S_good hW'_pre_open hS₁_W'
  have hρ_K_j : ∀ j : Fin m, ∃ ρ > 0, Metric.thickening ρ (K_in j) ⊆ interior (K j) :=
    fun j ↦ (hK_in_prop j).1.exists_thickening_subset_open isOpen_interior (hK_in_prop j).2
  choose ρ_K_fn hρ_K_pos hρ_K_sub using hρ_K_j
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let ρ_K : ℝ := (Finset.univ.image ρ_K_fn).min' (hm_ne.image _)
  have hρ_K_min_pos : 0 < ρ_K := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image ρ_K_fn) (hm_ne.image _))
    dsimp [ρ_K]; rw [← hj]; exact hρ_K_pos j
  have hball_K : ∀ j : Fin m, ∀ c ∈ K_in j, Metric.ball c ρ_K ⊆ K j := fun j c hc u hu ↦ by
    have hle : ρ_K ≤ ρ_K_fn j :=
      Finset.min'_le (Finset.univ.image ρ_K_fn) (ρ_K_fn j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact interior_subset (hρ_K_sub j (Metric.mem_thickening_iff.mpr
      ⟨c, hc, (Metric.mem_ball.mp hu).trans_le hle⟩))
  have hEmb_q : ∀ q : Fin M_cov, ∃ R_q > 0, ∀ᶠ k in atTop,
      IsClosed (D.compSet (p q).i₀ k) ∧
      IsOpen (D.compSet (p q).i₀ k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U (p q).i₀) ∧
      Topology.IsClosedEmbedding ((D.compSet (p q).i₀ k).domRestrict (S (D.diag k)).position) ∧
      ∀ z ∈ D.atlas.U (p q).i₀, ∀ s ∈ Ioc (0 : ℝ) R_q,
        (S (D.diag k)).area.real (D.compSet (p q).i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z s) <
          Real.pi * (1 + 1 / 8) * s ^ 2 :=
    fun q ↦ D.eventually_embedded_compSet (p q).i₀
  choose R_i_fn hR_i_pos hEmb_ev using hEmb_q
  let R_i_min : ℝ := (Finset.univ.image R_i_fn).min' (hMcov_ne.image _)
  have hR_i_min_pos : 0 < R_i_min := by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image R_i_fn) (hMcov_ne.image _))
    dsimp [R_i_min]; rw [← hq]; exact hR_i_pos q
  have hR_i_le : ∀ q : Fin M_cov, R_i_min ≤ R_i_fn q := fun q ↦
    Finset.min'_le (Finset.univ.image R_i_fn) (R_i_fn q) (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  let ρ_min : ℝ := (Finset.univ.image fun q : Fin M_cov ↦ (p q).ρ₀).min' (hMcov_ne.image _)
  have hρ_min_pos : 0 < ρ_min := by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image fun q : Fin M_cov ↦ (p q).ρ₀) (hMcov_ne.image _))
    dsimp [ρ_min]; rw [← hq]; exact (p q).hρ_pos
  have hρ_min_le : ∀ q : Fin M_cov, ρ_min ≤ (p q).ρ₀ := fun q ↦
    Finset.min'_le (Finset.univ.image fun q : Fin M_cov ↦ (p q).ρ₀) (p q).ρ₀ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  -- Step 7: Pick global scale `r > 0` with `R_win := 4 * r` and `r_patch := L_dist * r`.
  let r_cap_patch : ℝ := min ζ (min (ρ_min / 16) (min (R_i_min / 2)
    (min (ε_ov / 10) (ε_glob / 10))))
  have hr_cap_patch_pos : 0 < r_cap_patch :=
    lt_min hζ (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  let r : ℝ := min (R_max / 4) (min R_tr (min (R_tr / L_dist ^ 2)
    (min (ρ_K / (12 * L_dist')) (min ρ_min (r_cap_patch / L_dist)))))
  have hr_pos : 0 < r :=
    lt_min (by positivity) (lt_min hR_tr_pos (lt_min (by positivity)
      (lt_min (by positivity) (lt_min hρ_min_pos (by positivity)))))
  let r_patch : ℝ := L_dist * r
  have hr_patch_pos : 0 < r_patch := by positivity
  have h4r_Rmax : 4 * r ≤ R_max := by
    have := min_le_left (R_max / 4) (min R_tr (min (R_tr / L_dist ^ 2)
      (min (ρ_K / (12 * L_dist')) (min ρ_min (r_cap_patch / L_dist)))))
    linarith
  have hr_Rtr : r ≤ R_tr :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hrov_Rtr : (1 / 4 : ℝ) * L_dist ^ 2 * r ≤ R_tr := by
    have h1 : r ≤ R_tr / L_dist ^ 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : L_dist ^ 2 * r ≤ R_tr := by
      rwa [le_div_iff₀ (by positivity : 0 < L_dist ^ 2), mul_comm] at h1
    linarith
  have h12_ρK : 12 * L_dist' * r ≤ ρ_K := by
    have h1 : r ≤ ρ_K / (12 * L_dist') :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [le_div_iff₀ (by positivity : 0 < 12 * L_dist'), mul_comm] at h1
  have hr4_ρmin : r / 4 < ρ_min := by
    have h1 : r ≤ ρ_min :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  have hrp_cap : r_patch ≤ r_cap_patch := by
    have h1 : r ≤ r_cap_patch / L_dist :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    dsimp [r_patch]
    rwa [le_div_iff₀ (by positivity : 0 < L_dist), mul_comm] at h1
  have hrp_ζ : r_patch ≤ ζ := hrp_cap.trans (min_le_left _ _)
  have hrp_ρmin : r_patch ≤ ρ_min / 16 := hrp_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrp_Ri : r_patch ≤ R_i_min / 2 :=
    hrp_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrp_εov : r_patch ≤ ε_ov / 10 :=
    hrp_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hrp_εglob : r_patch ≤ ε_glob / 10 :=
    hrp_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  -- Step 8: Maximal `(r / 4)`-separated net `T_j` in each chart `j : Fin m`.
  have hnet_ex : ∀ j : Fin m, ∃ T : Finset E2,
      (∀ c ∈ T, c ∈ e j '' (K'_cl ∩ (e j).symm '' K_in j)) ∧
      (∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → r / 4 ≤ dist c₁ c₂) ∧
      (∀ x ∈ e j '' (K'_cl ∩ (e j).symm '' K_in j), ∃ c ∈ T, dist x c < r / 4) := by
    intro j
    have hKin_comp : IsCompact ((e j).symm '' K_in j) :=
      (hK_in_prop j).1.image_of_continuousOn
        ((e j).continuousOn_symm.mono ((hK_in_prop j).2.trans (interior_subset.trans (hK_prop j).2)))
    have hset_comp : IsCompact (K'_cl ∩ (e j).symm '' K_in j) :=
      hK'_cl_comp.inter_right hKin_comp.isClosed
    have hset_src : K'_cl ∩ (e j).symm '' K_in j ⊆ (e j).source := by
      rintro y ⟨_, ⟨u, hu, rfl⟩⟩
      exact (e j).map_target ((hK_in_prop j).2.trans (interior_subset.trans (hK_prop j).2) hu)
    exact exists_maximal_separated_net_of_isCompact
      (hset_comp.image_of_continuousOn ((e j).continuousOn.mono hset_src)) (by positivity)
  choose T_net hT_sub hT_sep hT_cov using hnet_ex
  let n_j : Fin m → ℕ := fun j ↦ (T_net j).card
  let eqv_j (j : Fin m) : Fin (n_j j) ≃ T_net j := (T_net j).equivFin.symm
  let c_pat (j : Fin m) (idx : Fin (n_j j)) : E2 := (eqv_j j idx).val
  have hc_sep : ∀ j (a b : Fin (n_j j)), a ≠ b → r / 4 ≤ dist (c_pat j a) (c_pat j b) := by
    intro j a b hab
    exact hT_sep j _ (eqv_j j a).2 _ (eqv_j j b).2 fun heq ↦
      hab ((eqv_j j).injective (Subtype.ext heq))
  let Pat := Σ j : Fin m, Fin (n_j j)
  let eqv_pat : Fin (Fintype.card Pat) ≃ Pat := (Fintype.equivFin Pat).symm
  let n_pat : ℕ := Fintype.card Pat
  have hy_pat_info : ∀ α : Pat, ∃ (y : D.atlas.manifold) (q : Fin M_cov),
      y = (e α.1).symm (c_pat α.1 α.2) ∧
      y ∈ K'_cl ∧
      c_pat α.1 α.2 ∈ K_in α.1 ∧
      y ∈ (e α.1).symm '' K_in α.1 ∧
      y ∈ (p q).W_inner := by
    intro α
    obtain ⟨y, ⟨hyK', ⟨u, huK, rfl⟩⟩, heq⟩ := hT_sub α.1 _ (eqv_j α.1 α.2).2
    have hu_tgt : u ∈ (e α.1).target :=
      (hK_in_prop α.1).2.trans (interior_subset.trans (hK_prop α.1).2) huK
    have he_eq_u : c_pat α.1 α.2 = u := by
      dsimp [c_pat]; rw [← heq, (e α.1).right_inv hu_tgt]
    have hy_eq : (e α.1).symm u = (e α.1).symm (c_pat α.1 α.2) := by rw [he_eq_u]
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hp_cov (hK'_cl_sub_K hyK'))
    exact ⟨(e α.1).symm u, q, hy_eq, hyK', he_eq_u.symm ▸ huK, ⟨u, huK, rfl⟩, hq⟩
  choose y_of q_of hy_eq_c hy_K' hc_Kin hy_eKin hy_Win using hy_pat_info
  -- Choose the per-patch allowance only after fixing the entire net.
  obtain ⟨b_disk, hb_disk, hdisks⟩ := hmerge η hη n_j
  obtain ⟨b_amb, hb_amb, hbudget⟩ := exists_ambient_seam_budget e K hK_prop D.atlas.immersion
    (fun j ↦ (D.atlas.contMDiff_immersion.comp_contMDiffOn (he_symm_sm j)).contDiffOn) n_j hη
  let b_seam := min b_disk b_amb
  have hb_seam : 0 < b_seam := lt_min hb_disk hb_amb
  let κ₀ : ℝ := min (1 / 10 ^ 6 : ℝ)
    (min (1 / (10 ^ 6 * C_comb)) (multiChartKappaBound m L L_dist' C_seam))
  have hκ₀ : 0 < κ₀ :=
    lt_min (by norm_num) (lt_min (by positivity)
      (multiChartKappaBound_pos hL_ge2 hL_dist'_ge1 hC_seam_pos))
  let κ := min κ₀ (b_seam / (C_seam * r))
  have hκ_pos : 0 < κ := lt_min hκ₀ (by positivity)
  have hκ₀le : κ ≤ κ₀ := min_le_left _ _
  have hκ_budget : C_seam * κ * r ≤ b_seam := by
    rw [mul_comm C_seam, mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < C_seam * r)).mp (min_le_right _ _)
  have hκ_le_micro : κ ≤ 1 / 10 ^ 6 := hκ₀le.trans (min_le_left _ _)
  have hκ_le_comb : κ ≤ 1 / (10 ^ 6 * C_comb) := hκ₀le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_le_multi : κ ≤ multiChartKappaBound m L L_dist' C_seam :=
    hκ₀le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCcomb_κ : C_comb * κ ≤ 1 / 10 ^ 6 := by
    calc C_comb * κ ≤ C_comb * (1 / (10 ^ 6 * C_comb)) :=
          mul_le_mul_of_nonneg_left hκ_le_comb hC_comb_pos.le
      _ = 1 / 10 ^ 6 := by field_simp [hC_comb_pos.ne']
  -- Step 9. Pass to the common tail on which all patch estimates hold.
  have hUnif_α : ∀ α : Pat,
      let q := q_of α
      let x_c := D.atlas.immersion (y_of α)
      Metric.closedBall x_c (3 * r_patch) ⊆ Metric.ball (D.atlas.immersion (p q).y₀) (4 * (p q).ρ₀) ∧
      Metric.ball ((p q).P₀.orthogonalProjectionOnto x_c) r_patch ⊆ (p q).e_φ₀.target ∧
      (∀ z ∈ Metric.closedBall x_c (3 * r_patch), (p q).r_ret z ∈ (p q).e_φ₀.source) ∧
      (∀ᶠ k in atTop,
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * (r_patch / 4) ^ 2) ≤
          (S (D.diag k)).area
            (D.compSet (p q).i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x_c (r_patch / 4) ∩
              {z | (S (D.diag k)).gaussTilt (p q).e₀ (1 / 256) z < τ})) ∧
      (∀ᶠ k in atTop, ∀ m' ∈ D.compSet (p q).i₀ k,
        (S (D.diag k)).position m' ∈ Metric.closedBall x_c (3 * r_patch) →
        ∃ z ∈ D.atlas.D (p q).i₀, dist ((S (D.diag k)).position m') z < r_patch / 1000) ∧
      (∀ᶠ k in atTop, ∀ y ∈ Metric.ball x_c (r_patch / 4), ∀ u ∈ Ioo (1 : ℝ) 2,
        ∀ m' ∈ D.compSet (p q).i₀ k,
          (S (D.diag k)).position m' ∈ Metric.sphere y (r_patch * u) →
          r_patch / 2 < dist ((p q).P₀.orthogonalProjectionOnto ((S (D.diag k)).position m'))
            ((p q).P₀.orthogonalProjectionOnto x_c)) ∧
      (∀ᶠ k in atTop, ∀ m' ∈ D.compSet (p q).i₀ k,
        (S (D.diag k)).position m' ∈ Metric.closedBall x_c (3 * r_patch) →
        dist (D.atlas.immersion ((p q).r_ret ((S (D.diag k)).position m')))
          ((S (D.diag k)).position m') < r_patch / 10 ^ 6) := fun α ↦ by
    have hU := (p (q_of α)).hUnif (y_of α) (hy_Win α) r_patch
      ⟨hr_patch_pos, hrp_ρmin.trans (by linarith [hρ_min_le (q_of α)])⟩
    exact ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1,
      hU.2.2.2.2.1 (r_patch / 1000) (by positivity),
      hU.2.2.2.2.2.1,
      hU.2.2.2.2.2.2 (r_patch / 10 ^ 6) (by positivity)⟩
  have hEv_all : ∀ᶠ k in atTop,
      max K_ov K_glob ≤ k ∧
      (∀ q : Fin M_cov,
        IsClosed (D.compSet (p q).i₀ k) ∧
        IsOpen (D.compSet (p q).i₀ k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U (p q).i₀) ∧
        Topology.IsClosedEmbedding ((D.compSet (p q).i₀ k).domRestrict (S (D.diag k)).position) ∧
        ∀ z ∈ D.atlas.U (p q).i₀, ∀ s ∈ Ioc (0 : ℝ) (R_i_fn q),
          (S (D.diag k)).area.real
            (D.compSet (p q).i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z s) <
            Real.pi * (1 + 1 / 8) * s ^ 2) ∧
      (∀ α : Pat,
        let q := q_of α
        let x_c := D.atlas.immersion (y_of α)
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * (r_patch / 4) ^ 2) ≤
          (S (D.diag k)).area
            (D.compSet (p q).i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x_c (r_patch / 4) ∩
              {z | (S (D.diag k)).gaussTilt (p q).e₀ (1 / 256) z < τ}) ∧
        (∀ m' ∈ D.compSet (p q).i₀ k,
          (S (D.diag k)).position m' ∈ Metric.closedBall x_c (3 * r_patch) →
          ∃ z ∈ D.atlas.D (p q).i₀, dist ((S (D.diag k)).position m') z < r_patch / 1000) ∧
        (∀ y ∈ Metric.ball x_c (r_patch / 4), ∀ u ∈ Ioo (1 : ℝ) 2,
          ∀ m' ∈ D.compSet (p q).i₀ k,
            (S (D.diag k)).position m' ∈ Metric.sphere y (r_patch * u) →
            r_patch / 2 < dist ((p q).P₀.orthogonalProjectionOnto ((S (D.diag k)).position m'))
              ((p q).P₀.orthogonalProjectionOnto x_c)) ∧
        (∀ m' ∈ D.compSet (p q).i₀ k,
          (S (D.diag k)).position m' ∈ Metric.closedBall x_c (3 * r_patch) →
          dist (D.atlas.immersion ((p q).r_ret ((S (D.diag k)).position m')))
            ((S (D.diag k)).position m') < r_patch / 10 ^ 6)) := by
    filter_upwards [Filter.eventually_ge_atTop (max K_ov K_glob),
      Filter.eventually_all.mpr hEmb_ev,
      Filter.eventually_all.mpr fun α : Pat ↦
        ((hUnif_α α).2.2.2.1.and ((hUnif_α α).2.2.2.2.1.and
          ((hUnif_α α).2.2.2.2.2.1.and (hUnif_α α).2.2.2.2.2.2)))] with k hk hE hU
    exact ⟨hk, hE, hU⟩
  have hball₂ (α : Pat) : Metric.closedBall (D.atlas.immersion (y_of α)) (2 * r_patch) ⊆
      Metric.ball (D.atlas.immersion (p (q_of α)).y₀) (4 * (p (q_of α)).ρ₀) :=
    (Metric.closedBall_subset_closedBall (by linarith : 2 * r_patch ≤ 3 * r_patch)).trans
      (hUnif_α α).1
  have hseams := eventually_exists_projectedGaussSeams_of_lt (S ∘ D.diag) hC3_k hΛ_vague
    (e := fun α : Pat ↦ (p (q_of α)).e₀) (fun α ↦ (p (q_of α)).he₀_ortho)
    (show τ < 2 * τ by linarith) (comp := fun α ↦ D.compSet (p (q_of α)).i₀) (U := fun α ↦ D.atlas.U (p (q_of α)).i₀)
    (y := fun α ↦ D.atlas.immersion (y_of α)) hr_patch_pos hκ_pos
    (fun α ↦ (hball₂ α).trans ((p (q_of α)).hball_tU.trans inter_subset_right))
    (fun α ↦ (hEmb_ev (q_of α)).mono fun _ hk ↦ ⟨hk.1, hk.2.1⟩)
    (fun α ↦ (p (q_of α)).hHighTilt _ _ (hball₂ α))
    (fun α ↦ (p (q_of α)).P₀.orthogonalProjectionOnto ∘
      D.atlas.immersion ∘ (p (q_of α)).r_ret)
    (fun α ↦ by
      let pq := p (q_of α)
      have sub : Metric.ball (D.atlas.immersion (y_of α)) (2 * r_patch) ⊆
          Metric.ball (D.atlas.immersion pq.y₀) (3 * pq.ρ₀) := by
        apply Metric.ball_subset_ball'
        have h2 := Metric.mem_ball.mp (pq.hW_img_ball
          ⟨y_of α, pq.hW_in_cl_sub (subset_closure (hy_Win α)), rfl⟩)
        have h3 : ρ_min ≤ pq.ρ₀ := hρ_min_le _
        linarith
      exact fun a ha b hb ↦ pq.hRet_lip a (sub ha) b (sub hb)) hη
  filter_upwards [hEv_all, hseams] with k hk hs
  obtain ⟨hk_ge, hEmb_k, hPatch_k⟩ := hk
  obtain ⟨cut, _⟩ := hs
  have hk_ov : K_ov ≤ k := (le_max_left _ _).trans hk_ge
  have hk_glob : K_glob ≤ k := (le_max_right _ _).trans hk_ge
  let Sk := S (D.diag k)
  -- Step 10: Construct per-patch punctured-disk lifts `Φ_α` and shrunk inner windows `W_α_inner`.
  have hpatch_lift : ∀ α : Pat,
      let q := q_of α
      let pq := p q
      let c₀ := pq.P₀.orthogonalProjectionOnto (D.atlas.immersion (y_of α))
      ∃ (R' : ℝ) (n₀ : ℕ) (t_in : Finset (Fin n₀ ⊕ Fin n₀))
        (p_both : Fin n₀ ⊕ Fin n₀ → pq.P₀) (d_both : Fin n₀ ⊕ Fin n₀ → ℝ)
        (Φ_α : D.atlas.manifold → M),
        R' ∈ Ioo ((19 / 60 : ℝ) * r_patch) ((19 / 40 : ℝ) * r_patch) ∧
        (∀ v ∈ t_in, 0 ≤ d_both v) ∧
        (∀ v ∈ t_in, ∀ w ∈ t_in, v ≠ w →
          Disjoint (Metric.closedBall (p_both v) (d_both v))
            (Metric.closedBall (p_both w) (d_both w))) ∧
        (∀ v ∈ t_in, Metric.closedBall (p_both v) (d_both v) ⊆ Metric.ball c₀ R') ∧
        (∑ v ∈ t_in, d_both v) ≤ 3 * κ * r_patch ∧
        let W_α : Set D.atlas.manifold := pq.e_φ₀.source ∩ pq.e_φ₀ ⁻¹' Metric.ball c₀ R'
        let B_set_α : Set D.atlas.manifold :=
          pq.e_φ₀.symm '' (⋃ v ∈ t_in, Metric.closedBall (p_both v) (d_both v))
        IsOpen W_α ∧ IsClosed B_set_α ∧ B_set_α ⊆ W_α ∧
        (∀ y ∈ W_α \ B_set_α,
          Φ_α y ∈ D.compSet pq.i₀ k ∧
          pq.r_ret (Sk.position (Φ_α y)) = y ∧
          Sk.position (Φ_α y) ∈ Metric.closedBall (D.atlas.immersion (y_of α)) (3 * r_patch)) ∧
        (∀ y ∈ W_α \ B_set_α, Sk.gaussTilt pq.e₀ (1 / 256) (Φ_α y) < 2 * τ) ∧
        ContMDiffOn IP IP ∞ Φ_α (W_α \ B_set_α) ∧
        InjOn Φ_α (W_α \ B_set_α) ∧
        (∀ y ∈ W_α \ B_set_α, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
          y ∈ e_y.source ∧ e_y.source ⊆ W_α \ B_set_α ∧
          EqOn e_y Φ_α e_y.source ∧ ContMDiffOn IP IP ∞ e_y e_y.source) := by
    intro α q pq c₀
    let x_c : E := D.atlas.immersion (y_of α)
    let π₀ : E →L[ℝ] pq.P₀ := pq.P₀.orthogonalProjectionOnto
    let g₀ : M → pq.P₀ := π₀ ∘ Sk.position
    let q_ret : E → E := D.atlas.immersion ∘ pq.r_ret
    let h_k : M → pq.P₀ := π₀ ∘ q_ret ∘ Sk.position
    have hU := hUnif_α α
    have hP := hPatch_k α
    have hE := hEmb_k q
    have hcb_3r_in_4ρ : Metric.closedBall x_c (3 * r_patch) ⊆
        Metric.ball (D.atlas.immersion pq.y₀) (4 * pq.ρ₀) := hU.1
    have hcb_3r_in_3ρ : Metric.closedBall x_c (3 * r_patch) ⊆
        Metric.ball (D.atlas.immersion pq.y₀) (3 * pq.ρ₀) := by
      intro z hz
      have h1 : dist z x_c ≤ 3 * r_patch := Metric.mem_closedBall.mp hz
      have h2 : dist x_c (D.atlas.immersion pq.y₀) < 2 * pq.ρ₀ :=
        Metric.mem_ball.mp (pq.hW_img_ball ⟨y_of α, pq.hW_in_cl_sub (subset_closure (hy_Win α)), rfl⟩)
      have htri := dist_triangle z x_c (D.atlas.immersion pq.y₀)
      have hρ_q := hρ_min_le q
      exact Metric.mem_ball.mpr (by linarith)
    have hcb_3r_tU : Metric.closedBall x_c (3 * r_patch) ⊆ pq.t_ret ∩ D.atlas.U pq.i₀ :=
      hcb_3r_in_4ρ.trans pq.hball_tU
    -- 10a–b. The two projected seam covers are on the same clipped component.
    obtain ⟨u_α, L₀_α, n₀, K_cut, t_all, p_both, d_both, hu_α, hL₀_val, _, hArclen,
      _, _, hK_union, _, hd_all, hpw_all, hcov_all, hsum_all⟩ := cut α
    have hcb_u_sub : Metric.closedBall x_c (r_patch * u_α) ⊆ Metric.closedBall x_c (3 * r_patch) :=
      Metric.closedBall_subset_closedBall (by nlinarith [hu_α.2])
    have hsum_3 : (∑ v ∈ t_all, d_both v) ≤ 3 * κ * r_patch :=
      hsum_all.trans (by nlinarith [mul_pos hκ_pos hr_patch_pos])
    -- 10c: Choose `R' ∈ Ioo ((19/60) * r_patch) ((19/40) * r_patch)` avoiding all seam balls.
    obtain ⟨R', hR'_mem, hR'_avoid⟩ :=
      exists_radius_avoiding_closedBalls c₀ (by positivity : 0 < (19 / 20 : ℝ) * r_patch)
        t_all p_both d_both hd_all (by nlinarith [hκ_le_micro, hr_patch_pos])
    have hR'_lo : (19 / 60 : ℝ) * r_patch < R' := by linarith [hR'_mem.1]
    have hR'_hi : R' < (19 / 40 : ℝ) * r_patch := by linarith [hR'_mem.2]
    have hR'_pos : 0 < R' := by linarith
    have hr4_R' : r_patch / 4 ≤ R' := by linarith
    have h51_R' : (51 / 50 : ℝ) * R' ≤ r_patch := by linarith
    let t_in : Finset (Fin n₀ ⊕ Fin n₀) :=
      t_all.filter fun v ↦ Metric.closedBall (p_both v) (d_both v) ⊆ Metric.ball c₀ R'
    have hd_in : ∀ v ∈ t_in, 0 ≤ d_both v := fun v hv ↦ hd_all v (Finset.mem_of_mem_filter v hv)
    have hpw_in : ∀ v ∈ t_in, ∀ w ∈ t_in, v ≠ w →
        Disjoint (Metric.closedBall (p_both v) (d_both v))
          (Metric.closedBall (p_both w) (d_both w)) :=
      fun v hv w hw hne ↦ hpw_all v (Finset.mem_of_mem_filter v hv) w (Finset.mem_of_mem_filter w hw) hne
    have hball_in : ∀ v ∈ t_in, Metric.closedBall (p_both v) (d_both v) ⊆ Metric.ball c₀ R' :=
      fun _ hv ↦ (Finset.mem_filter.mp hv).2
    have hsum_in : (∑ v ∈ t_in, d_both v) ≤ 3 * κ * r_patch :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v hv _ ↦ hd_all v hv).trans
        hsum_3
    have hsum_R' : (∑ v ∈ t_in, d_both v) ≤ R' / 100 := by
      nlinarith [hκ_le_micro, hR'_lo, hr_patch_pos]
    -- Every seam ball point in `ball c₀ R'` is covered by `t_in`.
    have hcov_in_ball : ∀ w ∈ ((⋃ j, g₀ '' K_cut j) ∪ (⋃ j, h_k '' K_cut j)),
        w ∈ Metric.ball c₀ R' → w ∈ ⋃ v ∈ t_in, Metric.closedBall (p_both v) (d_both v) := by
      intro w hw hwb
      obtain ⟨v, hv, hvw⟩ := mem_iUnion₂.mp (hcov_all hw)
      refine mem_iUnion₂.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, ?_⟩, hvw⟩
      exact closedBall_subset_ball_of_meets_of_disjoint_sphere (hd_all v hv)
        ⟨w, hvw, hwb⟩ (hR'_avoid v hv)
    -- `hInBall` and `hInBall_h` from `pq.htight_lip` + Hausdorff closeness + retraction closeness.
    have hx_c_in_D : x_c ∈ D.atlas.D pq.i₀ ∩ Metric.ball (D.atlas.immersion pq.y₀) (4 * pq.ρ₀) := by
      refine ⟨?_, Metric.ball_subset_ball (by linarith [pq.hρ_pos])
        (pq.hW_img_ball ⟨y_of α, pq.hW_in_cl_sub (subset_closure (hy_Win α)), rfl⟩)⟩
      obtain ⟨a, ha⟩ := (pq.hW_cl_sub (subset_closure (pq.hW_in_cl_sub (subset_closure (hy_Win α))))).2
      change D.atlas.immersion (y_of α) ∈ D.atlas.D pq.i₀
      rw [← ha, D.atlas.immersion_comp_ιMap]
      exact ((D.atlas.chart pq.i₀).regular.2.2 a.val a.property).1.1
    have hInBall_common : ∀ m' ∈ D.compSet pq.i₀ k,
        Sk.position m' ∈ Metric.closedBall x_c (3 * r_patch) →
        dist (g₀ m') c₀ < R' →
        Sk.position m' ∈ Metric.ball x_c ((51 / 50 : ℝ) * R') := by
      intro m' hm' hcb hdg
      obtain ⟨z, hzD, hdz⟩ := hP.2.1 m' hm' hcb
      have hz_ball : z ∈ Metric.ball (D.atlas.immersion pq.y₀) (4 * pq.ρ₀) := by
        have h1 : dist (Sk.position m') (D.atlas.immersion pq.y₀) < 3 * pq.ρ₀ :=
          Metric.mem_ball.mp (hcb_3r_in_3ρ hcb)
        exact Metric.mem_ball.mpr (by
          have htri := dist_triangle z (Sk.position m') (D.atlas.immersion pq.y₀)
          rw [dist_comm z (Sk.position m')] at htri
          have hρ_q := hρ_min_le q
          linarith)
      have hlip := pq.htight_lip z ⟨hzD, hz_ball⟩ x_c hx_c_in_D
      have hproj_z : dist (π₀ z) c₀ < R' + r_patch / 1000 := by
        have hpz : dist (π₀ z) (g₀ m') ≤ dist z (Sk.position m') := by
          change dist (π₀ z) (π₀ (Sk.position m')) ≤ dist z (Sk.position m')
          rw [dist_eq_norm, ← map_sub, dist_eq_norm]
          exact pq.P₀.norm_orthogonalProjectionOnto_apply_le _
        rw [dist_comm] at hdz
        linarith [dist_triangle (π₀ z) (g₀ m') c₀]
      have hnorm_zx : ‖z - x_c‖ < (1001 / 1000 : ℝ) * (R' + r_patch / 1000) := by
        have hpz' : ‖π₀ (z - x_c)‖ = dist (π₀ z) c₀ := by
          rw [map_sub, dist_eq_norm]
        linarith
      rw [Metric.mem_ball]
      have hdist_m : dist (Sk.position m') x_c ≤ dist (Sk.position m') z + ‖z - x_c‖ := by
        rw [← dist_eq_norm]; exact dist_triangle _ _ _
      linarith [hR'_lo, hr_patch_pos]
    have hInBall_g : ∀ m' ∈ D.compSet pq.i₀ k ∩ Sk.position ⁻¹' Metric.ball x_c (r_patch * u_α) ∩
        {z | Sk.gaussTilt pq.e₀ (1 / 256) z < L₀_α.value},
        g₀ m' ∈ Metric.ball c₀ R' \ ⋃ v ∈ t_in, Metric.closedBall (p_both v) (d_both v) →
        Sk.position m' ∈ Metric.ball x_c ((51 / 50 : ℝ) * R') :=
      fun m' hm' hg ↦ hInBall_common m' hm'.1.1 (hcb_u_sub (Metric.ball_subset_closedBall hm'.1.2))
        (Metric.mem_ball.mp hg.1)
    have hInBall_h : ∀ m' ∈ D.compSet pq.i₀ k ∩ Sk.position ⁻¹' Metric.ball x_c (r_patch * u_α) ∩
        {z | Sk.gaussTilt pq.e₀ (1 / 256) z < L₀_α.value},
        h_k m' ∈ Metric.ball c₀ R' \ ⋃ v ∈ t_in, Metric.closedBall (p_both v) (d_both v) →
        Sk.position m' ∈ Metric.ball x_c ((51 / 50 : ℝ) * R') := by
      intro m' hm' hh
      have hcb := hcb_u_sub (Metric.ball_subset_closedBall hm'.1.2)
      have hret_cl := hP.2.2.2 m' hm'.1.1 hcb
      have hshift : dist (h_k m') (g₀ m') < r_patch / 10 ^ 6 := by
        change dist (π₀ (q_ret (Sk.position m'))) (π₀ (Sk.position m')) < r_patch / 10 ^ 6
        rw [dist_eq_norm, ← map_sub]
        exact (pq.P₀.norm_orthogonalProjectionOnto_apply_le _).trans_lt
          (by simpa [dist_eq_norm, q_ret] using hret_cl)
      obtain ⟨z, hzD, hdz⟩ := hP.2.1 m' hm'.1.1 hcb
      have hz_ball : z ∈ Metric.ball (D.atlas.immersion pq.y₀) (4 * pq.ρ₀) := by
        have h1 : dist (Sk.position m') (D.atlas.immersion pq.y₀) < 3 * pq.ρ₀ :=
          Metric.mem_ball.mp (hcb_3r_in_3ρ hcb)
        exact Metric.mem_ball.mpr (by
          have htri := dist_triangle z (Sk.position m') (D.atlas.immersion pq.y₀)
          rw [dist_comm z (Sk.position m')] at htri
          have hρ_q := hρ_min_le q
          linarith)
      have hlip := pq.htight_lip z ⟨hzD, hz_ball⟩ x_c hx_c_in_D
      have hdg : dist (g₀ m') c₀ < R' + r_patch / 10 ^ 6 := by
        rw [dist_comm] at hshift
        linarith [dist_triangle (g₀ m') (h_k m') c₀, Metric.mem_ball.mp hh.1]
      have hproj_z : dist (π₀ z) c₀ < R' + r_patch / 10 ^ 6 + r_patch / 1000 := by
        have hpz : dist (π₀ z) (g₀ m') ≤ dist z (Sk.position m') := by
          change dist (π₀ z) (π₀ (Sk.position m')) ≤ dist z (Sk.position m')
          rw [dist_eq_norm, ← map_sub, dist_eq_norm]
          exact pq.P₀.norm_orthogonalProjectionOnto_apply_le _
        rw [dist_comm] at hdz
        linarith [dist_triangle (π₀ z) (g₀ m') c₀]
      have hpz' : ‖π₀ (z - x_c)‖ = dist (π₀ z) c₀ := by rw [map_sub, dist_eq_norm]
      have hdist_m : dist (Sk.position m') x_c ≤ dist (Sk.position m') z + ‖z - x_c‖ := by
        rw [← dist_eq_norm]; exact dist_triangle _ _ _
      rw [Metric.mem_ball]
      linarith [hR'_lo, hr_patch_pos]
    let U_low : Set M := D.compSet pq.i₀ k ∩ Sk.position ⁻¹' Metric.ball x_c (r_patch * u_α) ∩
      {z | Sk.gaussTilt pq.e₀ (1 / 256) z < L₀_α.value}
    let B_in : Set pq.P₀ := Metric.ball c₀ R' \ ⋃ v ∈ t_in, Metric.closedBall (p_both v) (d_both v)
    have hArea_lo_u : ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * (r_patch / 4) ^ 2) ≤
        Sk.area (U_low ∩ Sk.position ⁻¹' Metric.ball x_c (r_patch / 4)) := by
      refine hP.1.trans (measure_mono fun m' ⟨⟨hmC, hmB⟩, hmT⟩ ↦ ⟨⟨⟨hmC, ?_⟩, ?_⟩, hmB⟩)
      · exact Metric.ball_subset_ball (by nlinarith [hu_α.1, hr_patch_pos]) hmB
      · exact lt_trans hmT hL₀_val.1
    have hSph_g : ∀ m' ∈ D.compSet pq.i₀ k, Sk.position m' ∈ Metric.sphere x_c (r_patch * u_α) →
        g₀ m' ∉ Metric.ball c₀ R' := fun m' hm' hsp hmem ↦ by
      have hsep : r_patch / 2 < dist (g₀ m') c₀ :=
        hP.2.2.1 x_c (Metric.mem_ball_self (by positivity)) u_α hu_α m' hm' hsp
      have hmem' : dist (g₀ m') c₀ < R' := Metric.mem_ball.mp hmem
      linarith [hsep, hmem', hR'_hi]
    have hSeam_in_ball : (g₀ '' (D.compSet pq.i₀ k ∩ Sk.position ⁻¹' Metric.closedBall x_c (r_patch * u_α) ∩
        Sk.gaussTilt pq.e₀ (1 / 256) ⁻¹' {L₀_α.value})) ∩ Metric.ball c₀ R' ⊆
        ⋃ v ∈ t_in, Metric.closedBall (p_both v) (d_both v) := by
      rintro w ⟨⟨m', hm', rfl⟩, hwb⟩
      have hmU : m' ∈ ⋃ j, K_cut j := by rw [hK_union]; exact hm'
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmU
      exact hcov_in_ball (g₀ m') (Or.inl (mem_iUnion.mpr ⟨j, ⟨m', hj, rfl⟩⟩)) hwb
    have hTrap_lt : 8 * (3 * κ * r_patch) * (κ * r_patch) < (1 / 2) * Real.pi * (r_patch / 4) ^ 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hκ_sq : κ ^ 2 ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by nlinarith [hκ_pos, hκ_le_micro]
      have hr2 : 0 < r_patch ^ 2 := sq_pos_of_pos hr_patch_pos
      have hlhs : 8 * (3 * κ * r_patch) * (κ * r_patch) = 24 * κ ^ 2 * r_patch ^ 2 := by ring
      have hrhs : (1 / 2 : ℝ) * Real.pi * (r_patch / 4) ^ 2 = (Real.pi / 32) * r_patch ^ 2 := by ring
      rw [hlhs, hrhs]
      nlinarith [mul_le_mul_of_nonneg_right hκ_sq hr2.le]
    have hCov_and_Card :
        (∀ w ∈ B_in, (U_low ∩ g₀ ⁻¹' {w}).Finite ∧ Nat.card ↥(U_low ∩ g₀ ⁻¹' {w}) = 1) ∧
        IsCoveringMapOn (U_low.domRestrict g₀) B_in := by
      have hres := card_eq_one_on_U_low_of_area_lower_in_of_lt Sk pq.he₀_ortho L₀_α
        (hL₀_val.2.trans_le hτ₂)
        (D.compSet pq.i₀ k) (D.atlas.U pq.i₀) hE.1 hE.2.1 x_c x_c
        (by nlinarith [hu_α.1, hr_patch_pos] : 0 < r_patch * u_α) hr_patch_pos hR'_pos
        (by positivity : 0 ≤ 3 * κ * r_patch)
        (hcb_u_sub.trans (hcb_3r_tU.trans inter_subset_right))
        hr4_R' (h51_R'.trans (hrp_Ri.trans (by linarith [hR_i_le q])))
        (fun s hs ↦ hE.2.2.2 x_c (hcb_3r_tU (Metric.mem_closedBall_self (by positivity))).2 s hs)
        t_in p_both d_both hd_in hpw_in hsum_in hsum_R' hball_in hSph_g hSeam_in_ball
        hArclen hArea_lo_u hTrap_lt hInBall_g
      exact ⟨hres.1, hres.2.1⟩
    have hU_low_open : IsOpen U_low := by
      have h1 : IsOpen (D.compSet pq.i₀ k ∩ Sk.position ⁻¹' D.atlas.U pq.i₀) := hE.2.1
      have h2 : IsOpen (Sk.position ⁻¹' Metric.ball x_c (r_patch * u_α)) :=
        Metric.isOpen_ball.preimage (hSmooth_k k).continuous
      have h3 : IsOpen {z | Sk.gaussTilt pq.e₀ (1 / 256) z < L₀_α.value} :=
        isOpen_lt ((contDiff_gaussTiltScore pq.e₀ (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
          (continuous_subtype_val.comp Sk.continuous_tangentPlane)) continuous_const
      have h_eq : ((D.compSet pq.i₀ k ∩ Sk.position ⁻¹' D.atlas.U pq.i₀) ∩
          Sk.position ⁻¹' Metric.ball x_c (r_patch * u_α)) ∩
          {z | Sk.gaussTilt pq.e₀ (1 / 256) z < L₀_α.value} = U_low := by
        ext m'; simp only [U_low, mem_inter_iff]
        refine ⟨fun ⟨⟨⟨hmC, _⟩, hmB⟩, hmT⟩ ↦ ⟨⟨hmC, hmB⟩, hmT⟩,
          fun ⟨⟨hmC, hmB⟩, hmT⟩ ↦ ⟨⟨⟨hmC,
            (hcb_u_sub.trans (hcb_3r_tU.trans inter_subset_right)) (Metric.ball_subset_closedBall hmB)⟩,
            hmB⟩, hmT⟩⟩
      rw [← h_eq]; exact (h1.inter h2).inter h3
    have hCl_comp : IsCompact (closure U_low) :=
      (Sk.proper.isCompact_preimage (isCompact_closedBall x_c (r_patch * u_α))).of_isClosed_subset
        isClosed_closure
        (closure_minimal (fun _ hz ↦ Metric.ball_subset_closedBall hz.1.2)
          (Metric.isClosed_closedBall.preimage (hSmooth_k k).continuous))
    have hCl_sub_t : closure U_low ⊆ Sk.position ⁻¹' pq.t_ret :=
      (closure_minimal (s := U_low) (fun _ (hz : _ ∈ U_low) ↦
        show Sk.position _ ∈ Metric.closedBall x_c (r_patch * u_α) from Metric.ball_subset_closedBall hz.1.2)
        (Metric.isClosed_closedBall.preimage (hSmooth_k k).continuous)).trans
        (preimage_mono (hcb_u_sub.trans (hcb_3r_tU.trans inter_subset_left)))
    have hTilt_low : ∀ m' ∈ U_low, Sk.gaussTilt pq.e₀ (1 / 256) m' < 1 / 64 :=
      fun _ hz ↦ lt_trans hz.2 (hL₀_val.2.trans_le hτ₂)
    have hShift : ∀ m' ∈ U_low, g₀ m' ∈ B_in →
        ‖h_k m' - g₀ m'‖ < R' / 8 := fun m' hm' _ ↦ by
      have hcb := hcb_u_sub (Metric.ball_subset_closedBall hm'.1.2)
      have hret_cl := hP.2.2.2 m' hm'.1.1 hcb
      change ‖π₀ (q_ret (Sk.position m')) - π₀ (Sk.position m')‖ < R' / 8
      rw [← map_sub]
      calc ‖π₀ (q_ret (Sk.position m') - Sk.position m')‖
          ≤ ‖q_ret (Sk.position m') - Sk.position m'‖ :=
            pq.P₀.norm_orthogonalProjectionOnto_apply_le _
        _ = dist (D.atlas.immersion (pq.r_ret (Sk.position m'))) (Sk.position m') := by
            rw [dist_eq_norm]; rfl
        _ < r_patch / 10 ^ 6 := hret_cl
        _ < R' / 8 := by linarith [hR'_lo, hr_patch_pos]
    have hDisj_fr_h : Disjoint (h_k '' frontier U_low) B_in := by
      refine Set.disjoint_left.mpr ?_
      rintro w ⟨m', hm_fr, rfl⟩ hwB
      have hm_cl : m' ∈ closure U_low := hm_fr.1
      have hm_comp : m' ∈ D.compSet pq.i₀ k :=
        (closure_minimal (s := U_low) (fun _ (hz : _ ∈ U_low) ↦ hz.1.1) hE.1) hm_cl
      have hm_cb : Sk.position m' ∈ Metric.closedBall x_c (r_patch * u_α) :=
        (closure_minimal (s := U_low) (fun _ (hz : _ ∈ U_low) ↦
          show Sk.position _ ∈ Metric.closedBall x_c (r_patch * u_α) from Metric.ball_subset_closedBall hz.1.2)
          (Metric.isClosed_closedBall.preimage (hSmooth_k k).continuous)) hm_cl
      have hm_tilt_le : Sk.gaussTilt pq.e₀ (1 / 256) m' ≤ L₀_α.value := by
        have hcont_t : Continuous (Sk.gaussTilt pq.e₀ (1 / 256)) :=
          (contDiff_gaussTiltScore pq.e₀ (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
            (continuous_subtype_val.comp Sk.continuous_tangentPlane)
        exact (closure_minimal (s := U_low) (fun _ (hz : _ ∈ U_low) ↦ le_of_lt hz.2)
          (isClosed_le hcont_t continuous_const)) hm_cl
      by_cases hsp : Sk.position m' ∈ Metric.sphere x_c (r_patch * u_α)
      · have hsep : r_patch / 2 < dist (g₀ m') c₀ :=
          hP.2.2.1 x_c (Metric.mem_ball_self (by positivity)) u_α hu_α m' hm_comp hsp
        have hret_cl := hP.2.2.2 m' hm_comp (hcb_u_sub hm_cb)
        have hshift : dist (h_k m') (g₀ m') < r_patch / 10 ^ 6 := by
          change dist (π₀ (q_ret (Sk.position m'))) (π₀ (Sk.position m')) < r_patch / 10 ^ 6
          rw [dist_eq_norm, ← map_sub]
          exact (pq.P₀.norm_orthogonalProjectionOnto_apply_le _).trans_lt
            (by simpa [dist_eq_norm, q_ret] using hret_cl)
        have htri := dist_triangle (g₀ m') (h_k m') c₀
        rw [dist_comm (g₀ m') (h_k m')] at htri
        linarith [hsep, hshift, htri, Metric.mem_ball.mp hwB.1, hR'_hi]
      · have hlt_ball : Sk.position m' ∈ Metric.ball x_c (r_patch * u_α) :=
          Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hm_cb)
            fun heq ↦ hsp (Metric.mem_sphere.mpr heq))
        have htilt_eq : Sk.gaussTilt pq.e₀ (1 / 256) m' = L₀_α.value := by
          refine le_antisymm hm_tilt_le (le_of_not_gt fun hlt_t ↦ hm_fr.2 ?_)
          exact hU_low_open.interior_eq.symm ▸ ⟨⟨hm_comp, hlt_ball⟩, hlt_t⟩
        have hm_union : m' ∈ ⋃ j, K_cut j := by
          rw [hK_union]; exact ⟨⟨hm_comp, hm_cb⟩, htilt_eq⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp hm_union
        exact hwB.2 (hcov_in_ball (h_k m') (Or.inr (mem_iUnion.mpr ⟨j, ⟨m', hj, rfl⟩⟩)) hwB.1)
    have hball_tgt : Metric.ball c₀ R' ⊆ pq.e_φ₀.target :=
      (Metric.ball_subset_ball (by linarith [hR'_hi])).trans hU.2.1
    obtain ⟨Φ_α, hW_α_o, hB_α_c, hB_α_s, hΦ_props, hΦ_sm, hΦ_inj, hΦ_loc⟩ :=
      exists_smooth_normal_lift_on_punctured_ball D k pq.i₀ pq.e₀ pq.he₀_ortho pq.b_iso
        (hSmooth_k k) pq.ht_ret_open pq.hr_ret_sm pq.hr_ret_norm hR'_pos pq.e_φ₀
        (pq.he_src.trans inter_subset_left) pq.he_eq hball_tgt hU_low_open
        (fun _ hz ↦ hz.1.1) hCl_comp hCl_sub_t hTilt_low
        (fun _ hz ↦ hU.2.2.1 _ (hcb_u_sub (Metric.ball_subset_closedBall hz.1.2)))
        (fun _ hz ↦ pq.hNorm_tilt _ (hcb_3r_in_4ρ (hcb_u_sub (Metric.ball_subset_closedBall hz.1.2))))
        (fun _ hz ↦ pq.hRet_deriv _ (hcb_3r_in_4ρ (hcb_u_sub (Metric.ball_subset_closedBall hz.1.2))))
        t_in p_both d_both hd_in hpw_in hball_in hsum_R' hCov_and_Card.2 hCov_and_Card.1
        hShift hDisj_fr_h hInBall_h
        (fun s hs ↦ hE.2.2.2 x_c (hcb_3r_tU (Metric.mem_closedBall_self (by positivity))).2 s
          ⟨hs.1, hs.2.trans (h51_R'.trans (hrp_Ri.trans (by linarith [hR_i_le q])))⟩)
    exact ⟨R', n₀, t_in, p_both, d_both, Φ_α, ⟨hR'_lo, hR'_hi⟩, hd_in, hpw_in, hball_in, hsum_in,
      hW_α_o, hB_α_c, hB_α_s,
      fun y hy ↦ ⟨(hΦ_props y hy).2.1, (hΦ_props y hy).2.2,
        hcb_u_sub (Metric.ball_subset_closedBall (hΦ_props y hy).1.1.2)⟩,
      fun y hy ↦ (hΦ_props y hy).1.2.trans hL₀_val.2, hΦ_sm, hΦ_inj, hΦ_loc⟩
  choose R'_α n₀_α t_in_α p_both_α d_both_α Φ_α
    hR'_mem_α hd_in_α hpw_in_α hball_in_α hsum_in_α
    hW_o_α hB_c_α hB_s_α hΦ_props_α hΦ_tilt_α hΦ_sm_α hΦ_inj_α hΦ_loc_α using hpatch_lift
  let c₀_α (α : Pat) : (p (q_of α)).P₀ :=
    (p (q_of α)).P₀.orthogonalProjectionOnto (D.atlas.immersion (y_of α))
  let W_α (α : Pat) : Set D.atlas.manifold :=
    (p (q_of α)).e_φ₀.source ∩ (p (q_of α)).e_φ₀ ⁻¹' Metric.ball (c₀_α α) (R'_α α)
  let B_set_α (α : Pat) : Set D.atlas.manifold :=
    (p (q_of α)).e_φ₀.symm '' (⋃ v ∈ t_in_α α, Metric.closedBall (p_both_α α v) (d_both_α α v))
  let W_inner_α (α : Pat) : Set D.atlas.manifold :=
    (p (q_of α)).e_φ₀.source ∩
      (p (q_of α)).e_φ₀ ⁻¹' Metric.ball (c₀_α α) ((4 / 5 : ℝ) * R'_α α)
  have hW_inner_open : ∀ α : Pat, IsOpen (W_inner_α α) := fun α ↦
    (p (q_of α)).e_φ₀.continuousOn.isOpen_inter_preimage
      (p (q_of α)).e_φ₀.open_source Metric.isOpen_ball
  have hW_inner_sub : ∀ α : Pat, W_inner_α α ⊆ W_α α := fun α y ⟨hys, hyb⟩ ↦
    ⟨hys, Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) hyb⟩
  have hW_inner_cov : K'_cl ⊆ ⋃ α : Pat, W_inner_α α := by
    intro y hy
    obtain ⟨j, ⟨u, huK, rfl⟩⟩ := mem_iUnion.mp (hK_cl_cov (hK'_cl_sub_K hy))
    have hu_tgt : u ∈ (e j).target :=
      (hK_in_prop j).2.trans (interior_subset.trans (hK_prop j).2) huK
    have hu_img : u ∈ e j '' (K'_cl ∩ (e j).symm '' K_in j) :=
      ⟨(e j).symm u, ⟨hy, ⟨u, huK, rfl⟩⟩, (e j).right_inv hu_tgt⟩
    obtain ⟨c, hcT, hdist_uc⟩ := hT_cov j u hu_img
    let idx : Fin (n_j j) := (eqv_j j).symm ⟨c, hcT⟩
    let α : Pat := ⟨j, idx⟩
    have hc_eq : c_pat α.1 α.2 = c := by
      dsimp [c_pat, α, idx]; rw [(eqv_j j).apply_symm_apply]
    have hbil := (p (q_of α)).hchart_bilip α.1 (y_of α) (hy_Win α) (hy_eKin α)
    have he_yα : e α.1 (y_of α) = c_pat α.1 α.2 := by
      rw [hy_eq_c α, (e α.1).right_inv ((hK_in_prop α.1).2.trans (interior_subset.trans (hK_prop α.1).2) (hc_Kin α))]
    have hdist_u_yα : dist u (e α.1 (y_of α)) < r / 4 := by
      rw [he_yα, hc_eq]; exact hdist_uc
    have hu_in_ρ : u ∈ Metric.ball (e α.1 (y_of α)) (p (q_of α)).ρ₀ :=
      Metric.mem_ball.mpr (hdist_u_yα.trans (hr4_ρmin.trans_le (hρ_min_le (q_of α))))
    have hyα_in_ρ : e α.1 (y_of α) ∈ Metric.ball (e α.1 (y_of α)) (p (q_of α)).ρ₀ :=
      Metric.mem_ball_self (p (q_of α)).hρ_pos
    have hsrc : (e α.1).symm u ∈ (p (q_of α)).e_φ₀.source := (hbil.2.1 hu_in_ρ).2
    have hlip := hbil.2.2.1 u hu_in_ρ (e α.1 (y_of α)) hyα_in_ρ
    have h_ey : (p (q_of α)).e_φ₀ (y_of α) = c₀_α α :=
      (p (q_of α)).he_eq ((p (q_of α)).hW_sub_e ((p (q_of α)).hW_in_cl_sub (subset_closure (hy_Win α))))
    have hlip' : dist ((p (q_of α)).e_φ₀ ((e α.1).symm u)) (c₀_α α) ≤
        (p (q_of α)).L_q * dist u (e α.1 (y_of α)) := by
      rw [(e α.1).left_inv hbil.1, h_ey] at hlip
      exact hlip
    refine mem_iUnion.mpr ⟨α, hsrc, ?_⟩
    change dist ((p (q_of α)).e_φ₀ ((e α.1).symm u)) (c₀_α α) < (4 / 5 : ℝ) * R'_α α
    have hL_le : (p (q_of α)).L_q ≤ L_dist := hLq_le (q_of α)
    have hR'_lo : (19 / 60 : ℝ) * r_patch < R'_α α := (hR'_mem_α α).1
    have hstep : dist ((p (q_of α)).e_φ₀ ((e α.1).symm u)) (c₀_α α) < (1 / 4 : ℝ) * r_patch := by
      calc dist ((p (q_of α)).e_φ₀ ((e α.1).symm u)) (c₀_α α)
          ≤ (p (q_of α)).L_q * dist u (e α.1 (y_of α)) := hlip'
        _ ≤ L_dist * dist u (e α.1 (y_of α)) := mul_le_mul_of_nonneg_right hL_le dist_nonneg
        _ < L_dist * (r / 4) := mul_lt_mul_of_pos_left hdist_u_yα (by linarith)
        _ = (1 / 4 : ℝ) * r_patch := by dsimp [r_patch]; ring
    exact Metric.mem_ball.mpr (by linarith)
  -- Step 11: Pocket-free combined seam-ball cover per patch `α` using overlap count `N_ov`.
  have hball_in_ρ₀ : ∀ α : Pat, Metric.ball (c₀_α α) (R'_α α) ⊆
      Metric.ball (c₀_α α) (p (q_of α)).ρ₀ := fun α ↦
    Metric.ball_subset_ball (by linarith [(hR'_mem_α α).2, hrp_ρmin, hρ_min_le (q_of α)])
  have hball_in_2ρ₀ : ∀ α : Pat, Metric.ball (c₀_α α) (R'_α α) ⊆
      Metric.ball ((p (q_of α)).P₀.orthogonalProjectionOnto (D.atlas.immersion (p (q_of α)).y₀))
        (2 * (p (q_of α)).ρ₀) := fun α u hu ↦ by
    have h1 : dist u (c₀_α α) < (p (q_of α)).ρ₀ := Metric.mem_ball.mp (hball_in_ρ₀ α hu)
    have hW_mem := (p (q_of α)).hW_in_cl_sub (subset_closure (hy_Win α))
    have he_y := (p (q_of α)).he_eq ((p (q_of α)).hW_sub_e hW_mem)
    have h2 : dist (c₀_α α)
        ((p (q_of α)).P₀.orthogonalProjectionOnto (D.atlas.immersion (p (q_of α)).y₀)) <
        (p (q_of α)).ρ₀ / 4 := by
      have hm := Metric.mem_ball.mp ((p (q_of α)).hW_in_e_ball (y_of α) (hy_Win α))
      rwa [he_y] at hm
    have htri := dist_triangle u (c₀_α α)
      ((p (q_of α)).P₀.orthogonalProjectionOnto (D.atlas.immersion (p (q_of α)).y₀))
    exact Metric.mem_ball.mpr (by linarith [(p (q_of α)).hρ_pos])
  have hρ_bilip_sub : ∀ α : Pat, Metric.ball (c₀_α α) (R'_α α) ⊆
      (p (q_of α)).e_φ₀.target ∩ (p (q_of α)).e_φ₀.symm ⁻¹' (e α.1).source := fun α ↦
    (hball_in_ρ₀ α).trans ((p (q_of α)).hchart_bilip α.1 (y_of α) (hy_Win α) (hy_eKin α)).2.2.2.1
  let Ov (α : Pat) : Finset Pat :=
    Finset.univ.filter fun β : Pat ↦ (W_inner_α α ∩ W_inner_α β).Nonempty
  have hOv_card : ∀ α : Pat, ((Ov α).card : ℝ) ≤ N_ov := by
    intro α
    let r_ov_tr : ℝ := (1 / 4 : ℝ) * L_dist ^ 2 * r
    have hr_ov_tr_pos : 0 < r_ov_tr := by positivity
    have hcard_j : ∀ j' : Fin m,
        (((Ov α).filter fun β : Pat ↦ β.1 = j').card : ℝ) ≤ (16 * L_dist ^ 3 + 1) ^ 2 := by
      intro j'
      have hα_K : c_pat α.1 α.2 ∈ K α.1 :=
        interior_subset ((hK_in_prop α.1).2 (hc_Kin α))
      obtain ⟨w', hw'⟩ := hDist_tr r_ov_tr hr_ov_tr_pos hrov_Rtr α.1 j' (c_pat α.1 α.2) hα_K
      let S_j : Finset E2 := ((Ov α).filter fun β : Pat ↦ β.1 = j').image fun β ↦ c_pat β.1 β.2
      have hcard_eq : S_j.card = ((Ov α).filter fun β : Pat ↦ β.1 = j').card := by
        refine Finset.card_image_of_injOn ?_
        intro β₁ hβ₁ β₂ hβ₂ heq
        have hj₁ : β₁.1 = j' := (Finset.mem_filter.mp hβ₁).2
        have hj₂ : β₂.1 = j' := (Finset.mem_filter.mp hβ₂).2
        rcases β₁ with ⟨j₁, i₁⟩; rcases β₂ with ⟨j₂, i₂⟩
        dsimp at hj₁ hj₂; subst j₁; subst j₂
        have : i₁ = i₂ := (eqv_j j').injective (Subtype.ext heq)
        subst this; rfl
      have hS_sub : ∀ c ∈ S_j, c ∈ Metric.ball w' (2 * L_dist ^ 3 * r) := by
        intro c hc
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hc
        have hβ_ov : β ∈ Ov α := (Finset.mem_filter.mp hβ).1
        have hβ_j : β.1 = j' := (Finset.mem_filter.mp hβ).2
        obtain ⟨z, hzα, hzβ⟩ := (Finset.mem_filter.mp hβ_ov).2
        have hz_dist_chart : ∀ γ : Pat, z ∈ W_inner_α γ →
            z ∈ (e γ.1).source ∧ e γ.1 z ∈ K γ.1 ∧
            dist (e γ.1 z) (c_pat γ.1 γ.2) < (1 / 2 : ℝ) * L_dist ^ 2 * r := by
          intro γ hzγ
          have hbil := (p (q_of γ)).hchart_bilip γ.1 (y_of γ) (hy_Win γ) (hy_eKin γ)
          have hu_in : (p (q_of γ)).e_φ₀ z ∈ Metric.ball (c₀_α γ) (R'_α γ) :=
            Metric.ball_subset_ball (by linarith [(hR'_mem_α γ).1, hr_patch_pos]) hzγ.2
          have hmem_src : z ∈ (e γ.1).source := by
            have := (hρ_bilip_sub γ hu_in).2
            change (p (q_of γ)).e_φ₀.symm ((p (q_of γ)).e_φ₀ z) ∈ (e γ.1).source at this
            rwa [(p (q_of γ)).e_φ₀.left_inv hzγ.1] at this
          have hlip := hbil.2.2.2.2 ((p (q_of γ)).e_φ₀ z) (hball_in_ρ₀ γ hu_in)
            (c₀_α γ) (Metric.mem_ball_self (p (q_of γ)).hρ_pos)
          have he_yγ : (p (q_of γ)).e_φ₀.symm (c₀_α γ) = y_of γ := by
            have hy_e := (p (q_of γ)).hW_sub_e ((p (q_of γ)).hW_in_cl_sub (subset_closure (hy_Win γ)))
            have he_val : (p (q_of γ)).e_φ₀ (y_of γ) =
                (p (q_of γ)).P₀.orthogonalProjectionOnto (D.atlas.immersion (y_of γ)) :=
              (p (q_of γ)).he_eq hy_e
            dsimp only [c₀_α]
            rw [← he_val, (p (q_of γ)).e_φ₀.left_inv hy_e]
          have he_c : e γ.1 (y_of γ) = c_pat γ.1 γ.2 := by
            rw [hy_eq_c γ, (e γ.1).right_inv ((hK_in_prop γ.1).2.trans
              (interior_subset.trans (hK_prop γ.1).2) (hc_Kin γ))]
          rw [(p (q_of γ)).e_φ₀.left_inv hzγ.1, he_yγ, he_c] at hlip
          have hd_φ : dist ((p (q_of γ)).e_φ₀ z) (c₀_α γ) < r_patch / 2 := by
            linarith [Metric.mem_ball.mp hu_in, (hR'_mem_α γ).2]
          have hd_e : dist (e γ.1 z) (c_pat γ.1 γ.2) < (1 / 2 : ℝ) * L_dist ^ 2 * r := by
            calc dist (e γ.1 z) (c_pat γ.1 γ.2)
                ≤ (p (q_of γ)).L_q * dist ((p (q_of γ)).e_φ₀ z) (c₀_α γ) := hlip
              _ ≤ L_dist * dist ((p (q_of γ)).e_φ₀ z) (c₀_α γ) :=
                  mul_le_mul_of_nonneg_right (hLq_le (q_of γ)) dist_nonneg
              _ < L_dist * (r_patch / 2) := mul_lt_mul_of_pos_left hd_φ (by linarith)
              _ = (1 / 2 : ℝ) * L_dist ^ 2 * r := by dsimp [r_patch]; ring
          refine ⟨hmem_src, hball_K γ.1 (c_pat γ.1 γ.2) (hc_Kin γ)
            (Metric.mem_ball.mpr (by nlinarith [hd_e, hL_dist'_ge1, h12_ρK, hr_pos])), hd_e⟩
        obtain ⟨hzα_s, _, hzα_d⟩ := hz_dist_chart α hzα
        obtain ⟨hzβ_s, hzβ_K, hzβ_d⟩ := hz_dist_chart β hzβ
        have hz_in_α : z ∈ (e α.1).symm '' Metric.closedBall (c_pat α.1 α.2) (4 * r_ov_tr) :=
          ⟨e α.1 z, Metric.mem_closedBall.mpr (by
            have hpos_r : 0 ≤ L_dist ^ 2 * r := by positivity
            dsimp [r_ov_tr]; linarith), (e α.1).left_inv hzα_s⟩
        have hw'_d : dist (e j' z) w' < 4 * L_tr * r_ov_tr :=
          hw' (e j' z) (hβ_j ▸ hzβ_K) (by rw [← hβ_j, (e β.1).left_inv hzβ_s]; exact hz_in_α)
        have htri := dist_triangle (c_pat β.1 β.2) (e j' z) w'
        rw [dist_comm (c_pat β.1 β.2) (e j' z)] at htri
        have hβd' : dist (e j' z) (c_pat β.1 β.2) < (1 / 2 : ℝ) * L_dist ^ 2 * r := by
          subst hβ_j; exact hzβ_d
        exact Metric.mem_ball.mpr (by
          have hL2_pos : 0 ≤ L_dist ^ 2 * r := by positivity
          have hterm1 : 4 * L_tr * r_ov_tr ≤ L_dist ^ 3 * r := by
            have : 4 * L_tr * r_ov_tr = L_tr * (L_dist ^ 2 * r) := by dsimp [r_ov_tr]; ring
            rw [this]
            calc L_tr * (L_dist ^ 2 * r) ≤ L_dist * (L_dist ^ 2 * r) := mul_le_mul_of_nonneg_right hL_tr_le hL2_pos
              _ = L_dist ^ 3 * r := by ring
          have hterm2 : (1 / 2 : ℝ) * L_dist ^ 2 * r ≤ (1 / 2 : ℝ) * L_dist ^ 3 * r := by
            nlinarith [mul_nonneg hL2_pos (sub_nonneg.mpr hL_dist_ge1)]
          linarith [htri, hw'_d, hβd', hterm1, hterm2, mul_pos (pow_pos (by linarith : 0 < L_dist) 3) hr_pos])
      have hS_sep : ∀ c₁ ∈ S_j, ∀ c₂ ∈ S_j, c₁ ≠ c₂ → r / 4 ≤ dist c₁ c₂ := by
        intro c₁ hc₁ c₂ hc₂ hne
        obtain ⟨β₁, hβ₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨β₂, hβ₂, rfl⟩ := Finset.mem_image.mp hc₂
        have hj₁ : β₁.1 = j' := (Finset.mem_filter.mp hβ₁).2
        have hj₂ : β₂.1 = j' := (Finset.mem_filter.mp hβ₂).2
        rcases β₁ with ⟨j₁, i₁⟩; rcases β₂ with ⟨j₂, i₂⟩
        dsimp at hj₁ hj₂; subst j₁; subst j₂
        exact hc_sep j' i₁ i₂ fun hi ↦ hne (by rw [hi])
      have hbound := card_separated_net_in_ball_le w'
        (by positivity : 0 < 2 * L_dist ^ 3 * r) (by positivity : 0 < r / 4) S_j hS_sub hS_sep
      rw [hcard_eq] at hbound
      have heq_r : 2 * (2 * L_dist ^ 3 * r) / (r / 4) + 1 = 16 * L_dist ^ 3 + 1 := by
        field_simp [hr_pos.ne']; ring
      rwa [heq_r] at hbound
    have hsum_ov : (Ov α).card = ∑ j' : Fin m, ((Ov α).filter fun β : Pat ↦ β.1 = j').card := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
          (fun j' ↦ (Ov α).filter fun β : Pat ↦ β.1 = j') := fun j₁ _ j₂ _ hne ↦
        Finset.disjoint_left.mpr fun β h₁ h₂ ↦ hne
          ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext β; simp
    calc ((Ov α).card : ℝ)
        = ∑ j' : Fin m, (((Ov α).filter fun β : Pat ↦ β.1 = j').card : ℝ) := by
          rw [hsum_ov, Nat.cast_sum]
      _ ≤ ∑ _j' : Fin m, (16 * L_dist ^ 3 + 1) ^ 2 := Finset.sum_le_sum fun j' _ ↦ hcard_j j'
      _ = (m : ℝ) * (16 * L_dist ^ 3 + 1) ^ 2 := by simp
      _ ≤ N_ov := by dsimp [N_ov]; nlinarith [sq_nonneg (16 * L_dist ^ 3 + 1)]
  -- Combined pairwise-disjoint ball family in each patch `α`'s tangent plane `P_α`.
  let ι_comb := Σ β : Pat, (Fin (n₀_α β) ⊕ Fin (n₀_α β))
  let A_abw (α β : Pat) (w : Fin (n₀_α β) ⊕ Fin (n₀_α β)) : Set (p (q_of α)).P₀ :=
    {u | u ∈ Metric.ball (c₀_α α) ((9 / 10 : ℝ) * R'_α α) ∧
      (p (q_of α)).e_φ₀.symm u ∈ W_α β ∧
      (p (q_of β)).e_φ₀ ((p (q_of α)).e_φ₀.symm u) ∈
        Metric.closedBall (p_both_α β w) (d_both_α β w)}
  let s_comb (α : Pat) : Finset ι_comb :=
    (insert α (Ov α)).biUnion fun β ↦ (t_in_α β).image fun w ↦ ⟨β, w⟩
  let c_comb (α : Pat) (z : ι_comb) : (p (q_of α)).P₀ :=
    if h : z.1 = α then h ▸ p_both_α z.1 z.2
    else if hn : (A_abw α z.1 z.2).Nonempty then hn.choose else c₀_α α
  let r_comb (α : Pat) (z : ι_comb) : ℝ :=
    if z.1 = α then d_both_α z.1 z.2
    else if (A_abw α z.1 z.2).Nonempty then 4 * d_both_α z.1 z.2 else 0
  have hcomb_ex : ∀ α : Pat,
      ∃ (t_comb : Finset ι_comb) (P_comb : ι_comb → (p (q_of α)).P₀) (D_comb : ι_comb → ℝ),
        (∀ l ∈ t_comb, 0 ≤ D_comb l) ∧
        (∀ l₁ ∈ t_comb, ∀ l₂ ∈ t_comb, l₁ ≠ l₂ →
          Disjoint (Metric.closedBall (P_comb l₁) (D_comb l₁))
            (Metric.closedBall (P_comb l₂) (D_comb l₂))) ∧
        (⋃ z ∈ s_comb α, Metric.closedBall (c_comb α z) (r_comb α z)) ⊆
          ⋃ l ∈ t_comb, Metric.closedBall (P_comb l) (D_comb l) ∧
        (∑ l ∈ t_comb, D_comb l) ≤ C_comb * κ * r := by
    intro α
    have hnn : ∀ z ∈ s_comb α, 0 ≤ r_comb α z := by
      intro z hz
      obtain ⟨β, _, hzβ⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzβ
      dsimp [r_comb]; split_ifs
      · exact hd_in_α β w hw
      · linarith [hd_in_α β w hw]
      · exact le_rfl
    obtain ⟨t_comb, P_comb, D_comb, _, hD_nn, hD_pw, hD_cov, hD_sum⟩ :=
      exists_pairwise_disjoint_closedBall_cover_sum_radii (s_comb α) (c_comb α) (r_comb α) hnn
    refine ⟨t_comb, P_comb, D_comb, hD_nn, hD_pw, hD_cov, ?_⟩
    rw [hD_sum]
    have hpw_bi : Set.PairwiseDisjoint ((insert α (Ov α) : Finset Pat) : Set Pat)
        (fun β ↦ (t_in_α β).image fun w ↦ (⟨β, w⟩ : ι_comb)) := fun β₁ _ β₂ _ hne ↦
      Finset.disjoint_left.mpr fun z h₁ h₂ ↦ by
        obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp h₂
        exact hne (congrArg Sigma.fst heq).symm
    have hsum_bi : ∑ z ∈ s_comb α, r_comb α z =
        ∑ β ∈ insert α (Ov α), ∑ w ∈ t_in_α β, r_comb α ⟨β, w⟩ := by
      rw [Finset.sum_biUnion hpw_bi]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      refine Finset.sum_image fun w₁ _ w₂ _ heq ↦ ?_
      exact eq_of_heq (Sigma.mk.inj heq).2
    rw [hsum_bi]
    have hα_term : ∑ w ∈ t_in_α α, r_comb α ⟨α, w⟩ ≤ 3 * κ * r_patch := by
      have : ∀ w ∈ t_in_α α, r_comb α ⟨α, w⟩ = d_both_α α w := fun _ _ ↦ ite_eq_left rfl
      rw [Finset.sum_congr rfl this]; exact hsum_in_α α
    have hβ_term : ∀ β ∈ (Ov α).erase α, ∑ w ∈ t_in_α β, r_comb α ⟨β, w⟩ ≤ 12 * κ * r_patch := by
      intro β hβ
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      calc ∑ w ∈ t_in_α β, r_comb α ⟨β, w⟩
          ≤ ∑ w ∈ t_in_α β, 4 * d_both_α β w := Finset.sum_le_sum fun w hw ↦ by
            dsimp [r_comb]; rw [ite_eq_right hne]; split_ifs
            · exact le_rfl
            · linarith [hd_in_α β w hw]
        _ = 4 * ∑ w ∈ t_in_α β, d_both_α β w := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (3 * κ * r_patch) := by linarith [hsum_in_α β]
        _ = 12 * κ * r_patch := by ring
    have hsum_split : ∑ β ∈ insert α (Ov α), ∑ w ∈ t_in_α β, r_comb α ⟨β, w⟩ =
        (∑ w ∈ t_in_α α, r_comb α ⟨α, w⟩) +
        ∑ β ∈ (Ov α).erase α, ∑ w ∈ t_in_α β, r_comb α ⟨β, w⟩ := by
      have h_ins : insert α (Ov α) = insert α ((Ov α).erase α) := by
        ext x; by_cases hx : x = α <;> simp [hx]
      rw [h_ins, Finset.sum_insert (Finset.notMem_erase α (Ov α))]
    rw [hsum_split]
    have hcard_er : (((Ov α).erase α).card : ℝ) ≤ N_ov :=
      (Nat.cast_le.mpr (Finset.card_erase_le)).trans (hOv_card α)
    calc (∑ w ∈ t_in_α α, r_comb α ⟨α, w⟩) +
            ∑ β ∈ (Ov α).erase α, ∑ w ∈ t_in_α β, r_comb α ⟨β, w⟩
        ≤ 3 * κ * r_patch + ∑ _β ∈ (Ov α).erase α, (12 * κ * r_patch) :=
          add_le_add hα_term (Finset.sum_le_sum hβ_term)
      _ = 3 * κ * r_patch + (((Ov α).erase α).card : ℝ) * (12 * κ * r_patch) := by simp
      _ ≤ 3 * κ * r_patch + N_ov * (12 * κ * r_patch) := by
          gcongr
      _ ≤ C_comb * κ * r := by
          dsimp [C_comb, r_patch]
          have hLκr : 0 ≤ L_dist * κ * r := by positivity
          nlinarith [mul_nonneg (sub_nonneg.mpr hN_ov_ge1) hLκr]
  choose t_comb_α P_comb_α D_comb_α hD_nn_α hD_pw_α hD_cov_α hD_sum_α using hcomb_ex
  let t_near_α (α : Pat) : Finset ι_comb :=
    (t_comb_α α).filter fun l ↦
      (Metric.closedBall (P_comb_α α l) (D_comb_α α l) ∩
        Metric.ball (c₀_α α) ((9 / 10 : ℝ) * R'_α α)).Nonempty
  have hP_near_in_R' : ∀ α : Pat, ∀ l ∈ t_near_α α,
      Metric.closedBall (P_comb_α α l) (D_comb_α α l) ⊆ Metric.ball (c₀_α α) (R'_α α) := by
    intro α l hl u hu
    obtain ⟨l₀, hl₀_cb, hl₀_b⟩ := (Finset.mem_filter.mp hl).2
    have hD_le : D_comb_α α l ≤ C_comb * κ * r :=
      (Finset.single_le_sum (fun x hx ↦ hD_nn_α α x hx) (Finset.mem_of_mem_filter l hl)).trans
        (hD_sum_α α)
    have hdiam : dist u l₀ ≤ 2 * D_comb_α α l := by
      have h1 := Metric.mem_closedBall.mp hu
      have h2 := Metric.mem_closedBall.mp hl₀_cb
      have ht := dist_triangle u (P_comb_α α l) l₀
      rw [dist_comm (P_comb_α α l) l₀] at ht; linarith
    have hlt := Metric.mem_ball.mp hl₀_b
    have hR'_lo := (hR'_mem_α α).1
    exact Metric.mem_ball.mpr (by
      have := dist_triangle u l₀ (c₀_α α)
      nlinarith [hCcomb_κ, hL_dist_ge1, hr_pos])
  -- Enlarged ambient chart seam-ball lists `B_pat j idx`.
  let B_pat (j : Fin m) (idx : Fin (n_j j)) : List (E2 × ℝ) :=
    let α : Pat := ⟨j, idx⟩
    (t_near_α α).toList.map fun l ↦
      (e j ((p (q_of α)).e_φ₀.symm (P_comb_α α l)), 2 * L_dist * D_comb_α α l)
  -- Step 12: Flatten seam balls via `local_window_seam_budget_of_multiChart_patches` and excise.
  have hB_in : ∀ j idx, ∀ b ∈ B_pat j idx,
      0 ≤ b.2 ∧ Metric.closedBall b.1 b.2 ⊆ K j ∧
        Metric.closedBall b.1 b.2 ⊆ Metric.ball (c_pat j idx) (12 * L_dist' * r) := by
    intro j idx b hb
    let α : Pat := ⟨j, idx⟩
    obtain ⟨l, hl_list, rfl⟩ := List.mem_map.mp hb
    have hl : l ∈ t_near_α α := Finset.mem_toList.mp hl_list
    have hDl_nn : 0 ≤ D_comb_α α l := hD_nn_α α l (Finset.mem_of_mem_filter l hl)
    have hDl_le : D_comb_α α l ≤ C_comb * κ * r :=
      (Finset.single_le_sum (fun x hx ↦ hD_nn_α α x hx) (Finset.mem_of_mem_filter l hl)).trans
        (hD_sum_α α)
    have hPl_in : P_comb_α α l ∈ Metric.ball (c₀_α α) (R'_α α) :=
      hP_near_in_R' α l hl (Metric.mem_closedBall_self hDl_nn)
    have hbil := (p (q_of α)).hchart_bilip α.1 (y_of α) (hy_Win α) (hy_eKin α)
    have hlip := hbil.2.2.2.2 (P_comb_α α l) (hball_in_ρ₀ α hPl_in)
      (c₀_α α) (Metric.mem_ball_self (p (q_of α)).hρ_pos)
    have he_yα : (p (q_of α)).e_φ₀.symm (c₀_α α) = y_of α := by
      have hy_e := (p (q_of α)).hW_sub_e ((p (q_of α)).hW_in_cl_sub (subset_closure (hy_Win α)))
      have he_val : (p (q_of α)).e_φ₀ (y_of α) =
          (p (q_of α)).P₀.orthogonalProjectionOnto (D.atlas.immersion (y_of α)) :=
        (p (q_of α)).he_eq hy_e
      dsimp only [c₀_α]
      rw [← he_val, (p (q_of α)).e_φ₀.left_inv hy_e]
    have he_c : e j (y_of α) = c_pat j idx := by
      rw [hy_eq_c α, (e j).right_inv ((hK_in_prop j).2.trans
        (interior_subset.trans (hK_prop j).2) (hc_Kin α))]
    rw [he_yα, he_c] at hlip
    have hd_Pl : dist (P_comb_α α l) (c₀_α α) < r_patch / 2 := by
      linarith [Metric.mem_ball.mp hPl_in, (hR'_mem_α α).2]
    have hsub_12 : Metric.closedBall (e j ((p (q_of α)).e_φ₀.symm (P_comb_α α l)))
        (2 * L_dist * D_comb_α α l) ⊆ Metric.ball (c_pat j idx) (12 * L_dist' * r) := by
      intro v hv
      have h1 := Metric.mem_closedBall.mp hv
      have htri := dist_triangle v (e j ((p (q_of α)).e_φ₀.symm (P_comb_α α l))) (c_pat j idx)
      exact Metric.mem_ball.mpr (by
        have hLq := hLq_le (q_of α)
        have hD_small : D_comb_α α l ≤ (1 / 10 ^ 6 : ℝ) * r := hDl_le.trans (mul_le_mul_of_nonneg_right hCcomb_κ hr_pos.le)
        have hL_pos : 0 < L_dist := lt_of_lt_of_le zero_lt_one hL_dist_ge1
        have hL2r_pos : 0 < L_dist ^ 2 * r := mul_pos (sq_pos_of_pos hL_pos) hr_pos
        have hterm1 : 2 * L_dist * D_comb_α α l ≤ L_dist ^ 2 * r := by
          calc 2 * L_dist * D_comb_α α l ≤ 2 * L_dist * ((1 / 10 ^ 6 : ℝ) * r) :=
                mul_le_mul_of_nonneg_left hD_small (by linarith)
            _ ≤ L_dist * (1 * r) := by linarith [mul_pos hL_pos hr_pos]
            _ ≤ L_dist * (L_dist * r) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hL_dist_ge1 hr_pos.le) hL_pos.le
            _ = L_dist ^ 2 * r := by ring
        have hterm2 : dist (e j ((p (q_of α)).e_φ₀.symm (P_comb_α α l))) (c_pat j idx) < L_dist ^ 2 * r := by
          calc dist (e j ((p (q_of α)).e_φ₀.symm (P_comb_α α l))) (c_pat j idx)
              ≤ (p (q_of α)).L_q * dist (P_comb_α α l) (c₀_α α) := hlip
            _ ≤ L_dist * dist (P_comb_α α l) (c₀_α α) := mul_le_mul_of_nonneg_right hLq dist_nonneg
            _ < L_dist * (r_patch / 2) := mul_lt_mul_of_pos_left hd_Pl hL_pos
            _ = (1 / 2 : ℝ) * (L_dist ^ 2 * r) := by dsimp [r_patch]; ring
            _ < L_dist ^ 2 * r := by linarith [hL2r_pos]
        dsimp [L_dist']
        linarith [htri, h1, hterm1, hterm2, hL2r_pos])
    refine ⟨by positivity, hsub_12.trans ((Metric.ball_subset_ball h12_ρK).trans
      (hball_K j (c_pat j idx) (hc_Kin α))), hsub_12⟩
  have hB_sum : ∀ j idx, ((B_pat j idx).map Prod.snd).sum ≤ C_seam * κ * r := by
    intro j idx
    let α : Pat := ⟨j, idx⟩
    dsimp only [B_pat]
    rw [List.map_map, Finset.sum_map_toList]
    simp only [Function.comp_def]
    calc ∑ l ∈ t_near_α α, (2 * L_dist * D_comb_α α l)
        = 2 * L_dist * ∑ l ∈ t_near_α α, D_comb_α α l := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * L_dist * ∑ l ∈ t_comb_α α, D_comb_α α l :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l hl _ ↦ hD_nn_α α l hl)
            (by linarith)
      _ ≤ 2 * L_dist * (C_comb * κ * r) := by
          gcongr; exact hD_sum_α α
      _ = C_seam * κ * r := by dsimp [C_seam]; ring
  obtain ⟨balls, hballs_mem, hballs_valid, hballs_win⟩ :=
    local_window_seam_budget_of_multiChart_patches e K hL_ge2 hL_dist'_ge1 hC_seam_pos hr_pos
      ⟨hκ_pos, hκ_le_multi⟩ n_j c_pat hc_sep B_pat hB_in hB_sum
      (fun j j' w hw ↦ by
        obtain ⟨w', hw'⟩ := hDist_tr r hr_pos hr_Rtr j j' w hw
        exact ⟨w', fun z hz hmem ↦ (hw' z hz hmem).trans_le
          (by nlinarith [hL_tr_le, hL_dist_le_sq, hr_pos])⟩)
  have hη_pos : 0 < (4 * r) / (1000 * L ^ (m + 1)) := by
    have : 0 < L := by linarith
    positivity
  obtain ⟨S_p, hSp_W', hSp_disj, hSp_def⟩ :=
    hExcise_S₁ (4 * r) ((4 * r) / (1000 * L ^ (m + 1))) (by positivity) h4r_Rmax hη_pos le_rfl
      balls hballs_valid hballs_win
  -- Step 13: Define `V_open := W'_pre \ ⋃ b ∈ balls, (e b.1).symm '' closedBall b.2.1 b.2.2`.
  let H_all : Set D.atlas.manifold :=
    ⋃ b ∈ balls, (e b.1).symm '' Metric.closedBall b.2.1 b.2.2
  have hH_closed : IsClosed H_all := by
    have hfin : ({b | b ∈ balls} : Set (Fin m × E2 × ℝ)).Finite := balls.finite_toSet
    show IsClosed (⋃ b ∈ ({x | x ∈ balls} : Set (Fin m × E2 × ℝ)),
      (e b.1).symm '' Metric.closedBall b.2.1 b.2.2)
    refine hfin.isClosed_biUnion fun b hb ↦ ?_
    have hsub_tgt : Metric.closedBall b.2.1 b.2.2 ⊆ (e b.1).target :=
      (hballs_valid b hb).2.trans (hK_prop b.1).2
    exact ((isCompact_closedBall b.2.1 b.2.2).image_of_continuousOn
      ((e b.1).continuousOn_symm.mono hsub_tgt)).isClosed
  let V_open : Set D.atlas.manifold := W'_pre \ H_all
  have hV_open : IsOpen V_open := hW'_pre_open.sdiff hH_closed
  have hSp_V : S_p.carrier ⊆ V_open := fun y hy ↦ ⟨hSp_W' hy, fun hyH ↦ by
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hyH
    exact Set.disjoint_left.mp (hSp_disj b hb) hy hyb⟩
  have hV_sub_K' : V_open ⊆ K'_cl := sdiff_subset.trans subset_closure
  -- Every point of `V_open ∩ e_φ₀_α.symm '' ball (c₀_α α) ((9/10) * R'_α α)` misses `t_near_α α`.
  have hV_avoids_near : ∀ α : Pat, ∀ u ∈ Metric.ball (c₀_α α) ((9 / 10 : ℝ) * R'_α α),
      (p (q_of α)).e_φ₀.symm u ∈ V_open →
      ∀ l ∈ t_near_α α, u ∉ Metric.closedBall (P_comb_α α l) (D_comb_α α l) := by
    intro α u hu hwV l hl hu_cb
    have hPl_in : P_comb_α α l ∈ Metric.ball (c₀_α α) (R'_α α) :=
      hP_near_in_R' α l hl (Metric.mem_closedBall_self (hD_nn_α α l (Finset.mem_of_mem_filter l hl)))
    have hu_in : u ∈ Metric.ball (c₀_α α) (R'_α α) :=
      Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) hu
    have hbil := (p (q_of α)).hchart_bilip α.1 (y_of α) (hy_Win α) (hy_eKin α)
    have hlip := hbil.2.2.2.2 u (hball_in_ρ₀ α hu_in) (P_comb_α α l) (hball_in_ρ₀ α hPl_in)
    have he_mem_cb : e α.1 ((p (q_of α)).e_φ₀.symm u) ∈
        Metric.closedBall (e α.1 ((p (q_of α)).e_φ₀.symm (P_comb_α α l)))
          (2 * L_dist * D_comb_α α l) := by
      rw [Metric.mem_closedBall]
      calc dist (e α.1 ((p (q_of α)).e_φ₀.symm u)) (e α.1 ((p (q_of α)).e_φ₀.symm (P_comb_α α l)))
          ≤ (p (q_of α)).L_q * dist u (P_comb_α α l) := hlip
        _ ≤ L_dist * D_comb_α α l := mul_le_mul (hLq_le (q_of α))
            (Metric.mem_closedBall.mp hu_cb) dist_nonneg (by linarith)
        _ ≤ 2 * L_dist * D_comb_α α l := by
            nlinarith [hD_nn_α α l (Finset.mem_of_mem_filter l hl), hL_dist_ge1]
    have hb_mem : (α.1, (e α.1 ((p (q_of α)).e_φ₀.symm (P_comb_α α l)), 2 * L_dist * D_comb_α α l)) ∈ balls :=
      (hballs_mem _).mpr ⟨α.1, α.2, rfl, List.mem_map.mpr ⟨l, Finset.mem_toList.mpr hl, rfl⟩⟩
    exact hwV.2 (mem_iUnion₂.mpr ⟨_, hb_mem,
      ⟨e α.1 ((p (q_of α)).e_φ₀.symm u), he_mem_cb,
        (e α.1).left_inv (hρ_bilip_sub α hu_in).2⟩⟩)
  -- Helper: any point `u ∈ ball c₀_α ((9/10) * R'_α α)` missing `t_near_α α` maps into `W_α \ B_set_α`.
  have hmem_sdiff_self : ∀ α : Pat, ∀ u ∈ Metric.ball (c₀_α α) ((9 / 10 : ℝ) * R'_α α),
      (∀ l ∈ t_near_α α, u ∉ Metric.closedBall (P_comb_α α l) (D_comb_α α l)) →
      (p (q_of α)).e_φ₀.symm u ∈ W_α α \ B_set_α α := by
    intro α u hu hnot
    have hu_in : u ∈ Metric.ball (c₀_α α) (R'_α α) :=
      Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) hu
    have hu_tgt : u ∈ (p (q_of α)).e_φ₀.target := (hρ_bilip_sub α hu_in).1
    refine ⟨⟨(p (q_of α)).e_φ₀.map_target hu_tgt,
      show (p (q_of α)).e_φ₀ ((p (q_of α)).e_φ₀.symm u) ∈ Metric.ball (c₀_α α) (R'_α α) by
        rwa [(p (q_of α)).e_φ₀.right_inv hu_tgt]⟩, ?_⟩
    rintro ⟨v, hvB, hv_eq⟩
    have hv_in : v ∈ Metric.ball (c₀_α α) (R'_α α) := by
      obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.mp hvB
      exact hball_in_α α w hw hvw
    have huv : u = v := by
      have := congrArg (p (q_of α)).e_φ₀ hv_eq
      rw [(p (q_of α)).e_φ₀.right_inv (hρ_bilip_sub α hv_in).1,
        (p (q_of α)).e_φ₀.right_inv hu_tgt] at this
      exact this.symm
    subst huv
    obtain ⟨w, hw, huw⟩ := mem_iUnion₂.mp hvB
    have hzw : (⟨α, w⟩ : ι_comb) ∈ s_comb α :=
      Finset.mem_biUnion.mpr ⟨α, Finset.mem_insert_self _ _, Finset.mem_image_of_mem _ hw⟩
    have hcov_u : u ∈ ⋃ l ∈ t_comb_α α, Metric.closedBall (P_comb_α α l) (D_comb_α α l) :=
      hD_cov_α α (mem_iUnion₂.mpr ⟨⟨α, w⟩, hzw, by
        simpa [c_comb, r_comb] using huw⟩)
    obtain ⟨l, hl, hul⟩ := mem_iUnion₂.mp hcov_u
    exact hnot l (Finset.mem_filter.mpr ⟨hl, ⟨u, hul, hu⟩⟩) hul
  -- Step 14: Overlap agreement `Φ_α y = Φ_β y` on `V_open ∩ W_inner_α α ∩ W_inner_α β`.
  have hΦ_agree : ∀ α β : Pat, ∀ y ∈ V_open ∩ W_inner_α α ∩ W_inner_α β,
      Φ_α α y = Φ_α β y := by
    intro α β y ⟨⟨hyV, hyα⟩, hyβ⟩
    let pα := p (q_of α)
    let pβ := p (q_of β)
    let u₀ : pα.P₀ := pα.e_φ₀ y
    have hβ_in_ov : β ∈ Ov α := Finset.mem_filter.mpr ⟨Finset.mem_univ β, ⟨y, hyα, hyβ⟩⟩
    have hβ_in_s : β ∈ insert α (Ov α) := Finset.mem_insert_of_mem hβ_in_ov
    let r_ov : ℝ := min (R'_α α) (R'_α β) / 30
    have hr_ov_pos : 0 < r_ov := div_pos
      (lt_min (lt_trans (by positivity) (hR'_mem_α α).1)
        (lt_trans (by positivity) (hR'_mem_α β).1)) (by norm_num)
    have hsum_ov_le : (∑ l ∈ t_near_α α, D_comb_α α l) ≤ r_ov / 1000 := by
      have h1 : (∑ l ∈ t_near_α α, D_comb_α α l) ≤ C_comb * κ * r :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun l hl _ ↦ hD_nn_α α l hl).trans (hD_sum_α α)
      have h2 : (19 / 60 : ℝ) * r_patch ≤ min (R'_α α) (R'_α β) :=
        le_min (hR'_mem_α α).1.le (hR'_mem_α β).1.le
      dsimp [r_ov, r_patch] at *
      nlinarith [hCcomb_κ, hL_dist_ge1, hr_pos]
    obtain ⟨ρ_y, hρ_y_mem, hρ_y_avoid⟩ :=
      exists_radius_avoiding_closedBalls u₀ hr_ov_pos (t_near_α α) (P_comb_α α) (D_comb_α α)
        (fun l hl ↦ hD_nn_α α l (Finset.mem_of_mem_filter l hl)) hsum_ov_le
    have hρ_y_pos : 0 < ρ_y := by linarith [hρ_y_mem.1]
    have hρ_y_hi_α : ρ_y < R'_α α / 60 := by
      have : r_ov ≤ R'_α α / 30 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith [hρ_y_mem.2]
    have hρ_y_hi_β : ρ_y < R'_α β / 60 := by
      have : r_ov ≤ R'_α β / 30 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [hρ_y_mem.2]
    have hρ_y_lo_rp : (3 / 1000 : ℝ) * r_patch < ρ_y := by
      have : (19 / 60 : ℝ) * r_patch ≤ min (R'_α α) (R'_α β) :=
        le_min (hR'_mem_α α).1.le (hR'_mem_α β).1.le
      dsimp [r_ov] at hρ_y_mem; linarith [hρ_y_mem.1]
    let t_y : Finset ι_comb :=
      (t_near_α α).filter fun l ↦ Metric.closedBall (P_comb_α α l) (D_comb_α α l) ⊆ Metric.ball u₀ ρ_y
    let D_y : Set pα.P₀ :=
      Metric.ball u₀ ρ_y \ ⋃ l ∈ t_y, Metric.closedBall (P_comb_α α l) (D_comb_α α l)
    have hDy_open : IsOpen D_y :=
      Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)
    have hdim_pα : 2 ≤ Module.finrank ℝ pα.P₀ := by
      have : Module.finrank ℝ pα.P₀ = 2 := by
        rw [pα.b_iso.toLinearEquiv.finrank_eq]; exact Complex.finrank_real_complex
      omega
    have hDy_conn : IsPreconnected D_y :=
      isPreconnected_ball_sdiff_disjoint_closedBalls hdim_pα u₀ hρ_y_pos t_y
        (P_comb_α α) (D_comb_α α)
        (fun l hl ↦ hD_nn_α α l (Finset.mem_of_mem_filter l (Finset.mem_of_mem_filter l hl)))
        (fun l₁ hl₁ l₂ hl₂ hne ↦ hD_pw_α α l₁
          (Finset.mem_of_mem_filter l₁ (Finset.mem_of_mem_filter l₁ hl₁)) l₂
          (Finset.mem_of_mem_filter l₂ (Finset.mem_of_mem_filter l₂ hl₂)) hne)
        (fun l hl ↦ (Finset.mem_filter.mp hl).2)
    have hDy_sub_910 : Metric.ball u₀ ρ_y ⊆ Metric.ball (c₀_α α) ((9 / 10 : ℝ) * R'_α α) := by
      intro u hu
      have h1 := Metric.mem_ball.mp hu
      have h2 := Metric.mem_ball.mp hyα.2
      exact Metric.mem_ball.mpr (by linarith [dist_triangle u u₀ (c₀_α α)])
    have hu₀_in_Dy : u₀ ∈ D_y := by
      refine ⟨Metric.mem_ball_self hρ_y_pos, fun hmem ↦ ?_⟩
      obtain ⟨l, hl, hul⟩ := mem_iUnion₂.mp hmem
      have h1 := hV_avoids_near α u₀ (hDy_sub_910 (Metric.mem_ball_self hρ_y_pos))
        (by rwa [pα.e_φ₀.left_inv hyα.1]) l (Finset.mem_of_mem_filter l hl)
      exact h1 hul
    have hDy_avoids_near : ∀ u ∈ D_y, ∀ l ∈ t_near_α α,
        u ∉ Metric.closedBall (P_comb_α α l) (D_comb_α α l) := fun u hu l hl hul ↦
      hu.2 (mem_iUnion₂.mpr ⟨l, Finset.mem_filter.mpr ⟨hl,
        closedBall_subset_ball_of_meets_of_disjoint_sphere
          (hD_nn_α α l (Finset.mem_of_mem_filter l hl)) ⟨u, hul, hu.1⟩ (hρ_y_avoid l hl)⟩, hul⟩)
    -- Every `u ∈ ball u₀ ρ_y` satisfies `e_φ₀_α.symm u ∈ W_α β` and `dist (ι w) (ι y) < (1001/1000) * ρ_y`.
    have hy_in_Dα : D.atlas.immersion y ∈ D.atlas.D pα.i₀ ∩
        Metric.ball (D.atlas.immersion pα.y₀) (4 * pα.ρ₀) := by
      have hy_Wα : y ∈ pα.W_open := pα.hball_in_W (y_of α) (hy_Win α)
        ⟨u₀, Metric.ball_subset_ball (by linarith [(hR'_mem_α α).2, hrp_ρmin, hρ_min_le (q_of α)])
          (hW_inner_sub α hyα).2, pα.e_φ₀.left_inv hyα.1⟩
      refine ⟨?_, Metric.ball_subset_ball (by linarith [pα.hρ_pos])
        (pα.hW_img_ball ⟨y, hy_Wα, rfl⟩)⟩
      obtain ⟨a, ha⟩ := (pα.hW_cl_sub (subset_closure hy_Wα)).2
      rw [← ha, D.atlas.immersion_comp_ιMap]
      exact ((D.atlas.chart pα.i₀).regular.2.2 a.val a.property).1.1
    have hOv_y := hOv_eq k hk_ov (q_of α) (q_of β) y
      ⟨⟨hK'_cl_sub_K (hV_sub_K' hyV),
        pα.hball_in_W (y_of α) (hy_Win α) ⟨u₀, Metric.ball_subset_ball
          (by linarith [(hR'_mem_α α).2, hrp_ρmin, hρ_min_le (q_of α)]) (hW_inner_sub α hyα).2, pα.e_φ₀.left_inv hyα.1⟩⟩,
        pβ.hball_in_W (y_of β) (hy_Win β) ⟨pβ.e_φ₀ y, Metric.ball_subset_ball
          (by linarith [(hR'_mem_α β).2, hrp_ρmin, hρ_min_le (q_of β)]) (hW_inner_sub β hyβ).2, pβ.e_φ₀.left_inv hyβ.1⟩⟩
    have hw_dist_tight : ∀ u ∈ Metric.ball u₀ ρ_y,
        dist (D.atlas.immersion (pα.e_φ₀.symm u)) (D.atlas.immersion y) <
          (1001 / 1000 : ℝ) * ρ_y := by
      intro u hu
      let w := pα.e_φ₀.symm u
      have hu_in : u ∈ Metric.ball (c₀_α α) (R'_α α) :=
        Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) (hDy_sub_910 hu)
      have hw_Wα : w ∈ pα.W_open := pα.hball_in_W (y_of α) (hy_Win α)
        ⟨u, Metric.ball_subset_ball (by linarith [(hR'_mem_α α).2, hrp_ρmin, hρ_min_le (q_of α)]) hu_in, rfl⟩
      have hw_in_Dα : D.atlas.immersion w ∈ D.atlas.D pα.i₀ ∩
          Metric.ball (D.atlas.immersion pα.y₀) (4 * pα.ρ₀) := by
        refine ⟨?_, Metric.ball_subset_ball (by linarith [pα.hρ_pos])
          (pα.hW_img_ball ⟨w, hw_Wα, rfl⟩)⟩
        obtain ⟨a, ha⟩ := (pα.hW_cl_sub (subset_closure hw_Wα)).2
        rw [← ha, D.atlas.immersion_comp_ιMap]
        exact ((D.atlas.chart pα.i₀).regular.2.2 a.val a.property).1.1
      have hlip := pα.htight_lip (D.atlas.immersion w) hw_in_Dα (D.atlas.immersion y) hy_in_Dα
      have hp_eq : pα.P₀.orthogonalProjectionOnto (D.atlas.immersion w - D.atlas.immersion y) =
          u - u₀ := by
        rw [map_sub]
        have hw_s : w ∈ pα.e_φ₀.source := pα.hW_sub_e hw_Wα
        have h1 : pα.P₀.orthogonalProjectionOnto (D.atlas.immersion w) = u := by
          have := pα.he_eq hw_s
          simpa [w, pα.e_φ₀.right_inv (hρ_bilip_sub α hu_in).1] using this.symm
        have h2 : pα.P₀.orthogonalProjectionOnto (D.atlas.immersion y) = u₀ :=
          (pα.he_eq hyα.1).symm
        rw [h1, h2]
      rw [hp_eq] at hlip
      rw [dist_eq_norm]
      have hd_u : ‖u - u₀‖ < ρ_y := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      linarith
    have hw_in_both : ∀ u ∈ D_y,
        pα.e_φ₀.symm u ∈ (W_α α \ B_set_α α) ∩ (W_α β \ B_set_α β) := by
      intro u hu
      have hmem_α := hmem_sdiff_self α u (hDy_sub_910 hu.1) (hDy_avoids_near u hu)
      let w := pα.e_φ₀.symm u
      have hdw := hw_dist_tight u hu.1
      have hdw_ov : dist (D.atlas.immersion w) (D.atlas.immersion y) < ε_ov := by
        linarith [hρ_y_hi_α, (hR'_mem_α α).2, hrp_εov]
      have hr_eq : pβ.r_ret (D.atlas.immersion w) = w := by
        rw [← hOv_y.1 (D.atlas.immersion w) hdw_ov]
        exact pα.hr_ret_left w (pα.he_src hmem_α.1.1).1
      have hy_dist_xβ : dist (D.atlas.immersion y) (D.atlas.immersion (y_of β)) < r_patch := by
        have h1 : dist (pβ.e_φ₀ y) (c₀_α β) < (4 / 5 : ℝ) * R'_α β := Metric.mem_ball.mp hyβ.2
        have hu1 := hball_in_2ρ₀ β (hW_inner_sub β hyβ).2
        have hu2 := hball_in_2ρ₀ β (Metric.mem_ball_self (by linarith [(hR'_mem_α β).1, hr_patch_pos]))
        have hlip := pβ.he_symm_lip (pβ.e_φ₀ y) hu1 (c₀_α β) hu2
        have he_yβ : pβ.e_φ₀.symm (c₀_α β) = y_of β := by
          have hy_e := pβ.hW_sub_e (pβ.hW_in_cl_sub (subset_closure (hy_Win β)))
          have he_val : pβ.e_φ₀ (y_of β) =
              pβ.P₀.orthogonalProjectionOnto (D.atlas.immersion (y_of β)) :=
            pβ.he_eq hy_e
          dsimp only [c₀_α]
          rw [← he_val, pβ.e_φ₀.left_inv hy_e]
        rw [pβ.e_φ₀.left_inv hyβ.1, he_yβ] at hlip
        rw [dist_eq_norm]
        have : ‖pβ.e_φ₀ y - c₀_α β‖ < (4 / 5 : ℝ) * R'_α β := by
          simpa [dist_eq_norm] using h1
        linarith [(hR'_mem_α β).2]
      have hw_cb_β : D.atlas.immersion w ∈ Metric.closedBall (D.atlas.immersion (y_of β)) (3 * r_patch) :=
        Metric.mem_closedBall.mpr (by
          linarith [dist_triangle (D.atlas.immersion w) (D.atlas.immersion y) (D.atlas.immersion (y_of β)),
            hρ_y_hi_β, (hR'_mem_α β).2])
      have hw_eβ : w ∈ pβ.e_φ₀.source := by
        rw [← hr_eq]
        exact (hUnif_α β).2.2.1 _ hw_cb_β
      have hw_bβ : pβ.e_φ₀ w ∈ Metric.ball (c₀_α β) (R'_α β) := by
        have h1 : dist (pβ.e_φ₀ w) (pβ.e_φ₀ y) ≤ dist (D.atlas.immersion w) (D.atlas.immersion y) := by
          rw [pβ.he_eq hw_eβ, pβ.he_eq hyβ.1, dist_eq_norm]
          change ‖pβ.P₀.orthogonalProjectionOnto (D.atlas.immersion w) -
            pβ.P₀.orthogonalProjectionOnto (D.atlas.immersion y)‖ ≤ _
          rw [← map_sub, dist_eq_norm]; exact pβ.P₀.norm_orthogonalProjectionOnto_apply_le _
        have h2 := Metric.mem_ball.mp hyβ.2
        exact Metric.mem_ball.mpr (by linarith [dist_triangle (pβ.e_φ₀ w) (pβ.e_φ₀ y) (c₀_α β), hρ_y_hi_β])
      have hw_Wβ : w ∈ W_α β := ⟨hw_eβ, hw_bβ⟩
      have hw_not_Bβ : w ∉ B_set_α β := by
        rintro ⟨v, hvB, hv_eq⟩
        obtain ⟨w', hw', hvw'⟩ := mem_iUnion₂.mp hvB
        have hv_eq_w : pβ.e_φ₀ w = v := by
          have hv_in : v ∈ Metric.ball (c₀_α β) (R'_α β) := hball_in_α β w' hw' hvw'
          have := congrArg pβ.e_φ₀ hv_eq
          rw [pβ.e_φ₀.right_inv (hρ_bilip_sub β hv_in).1] at this
          exact this.symm
        rw [← hv_eq_w] at hvw'
        have hu_A : u ∈ A_abw α β w' := ⟨hDy_sub_910 hu.1, hw_Wβ, hvw'⟩
        have hne_A : (A_abw α β w').Nonempty := ⟨u, hu_A⟩
        have hne_βα : β ≠ α := by
          -- If β = α, u already avoids B_set_α α.
          rintro rfl
          exact hmem_α.2 ⟨v, hvB, hv_eq⟩
        have hu_cb_A : u ∈ Metric.closedBall (c_comb α ⟨β, w'⟩) (r_comb α ⟨β, w'⟩) := by
          dsimp [c_comb, r_comb]
          rw [dite_eq_right hne_βα, dite_eq_left hne_A, ite_eq_right hne_βα, ite_eq_left hne_A]
          have h0 := hne_A.choose_spec
          have hu_in := Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos] : (9 / 10 : ℝ) * R'_α α ≤ R'_α α) hu_A.1
          have h0_in := Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos] : (9 / 10 : ℝ) * R'_α α ≤ R'_α α) h0.1
          have hdist_u0 : dist u hne_A.choose ≤ 4 * d_both_α β w' := by
            have h1 : u = pα.P₀.orthogonalProjectionOnto (D.atlas.immersion (pα.e_φ₀.symm u)) := by
              have hsrc : pα.e_φ₀.symm u ∈ pα.e_φ₀.source :=
                pα.e_φ₀.map_target (hρ_bilip_sub α hu_in).1
              simpa [pα.e_φ₀.right_inv (hρ_bilip_sub α hu_in).1] using pα.he_eq hsrc
            have h2 : hne_A.choose = pα.P₀.orthogonalProjectionOnto
                (D.atlas.immersion (pα.e_φ₀.symm hne_A.choose)) := by
              have hsrc : pα.e_φ₀.symm hne_A.choose ∈ pα.e_φ₀.source :=
                pα.e_φ₀.map_target (hρ_bilip_sub α h0_in).1
              simpa [pα.e_φ₀.right_inv (hρ_bilip_sub α h0_in).1] using pα.he_eq hsrc
            rw [h1, h2, dist_eq_norm, ← map_sub]
            refine (pα.P₀.norm_orthogonalProjectionOnto_apply_le _).trans ?_
            have hlip := pβ.he_symm_lip
              (pβ.e_φ₀ (pα.e_φ₀.symm u)) (hball_in_2ρ₀ β hu_A.2.1.2)
              (pβ.e_φ₀ (pα.e_φ₀.symm hne_A.choose)) (hball_in_2ρ₀ β h0.2.1.2)
            rw [pβ.e_φ₀.left_inv hu_A.2.1.1, pβ.e_φ₀.left_inv h0.2.1.1] at hlip
            refine hlip.trans ?_
            have hdt := dist_triangle (pβ.e_φ₀ (pα.e_φ₀.symm u)) (p_both_α β w')
              (pβ.e_φ₀ (pα.e_φ₀.symm hne_A.choose))
            rw [dist_comm (p_both_α β w') _] at hdt
            rw [← dist_eq_norm]
            linarith [Metric.mem_closedBall.mp hu_A.2.2, Metric.mem_closedBall.mp h0.2.2]
          exact Metric.mem_closedBall.mpr hdist_u0
        have hzw : (⟨β, w'⟩ : ι_comb) ∈ s_comb α :=
          Finset.mem_biUnion.mpr ⟨β, hβ_in_s, Finset.mem_image_of_mem _ hw'⟩
        obtain ⟨l, hl, hul⟩ := mem_iUnion₂.mp (hD_cov_α α (mem_iUnion₂.mpr ⟨⟨β, w'⟩, hzw, hu_cb_A⟩))
        exact hDy_avoids_near u hu l (Finset.mem_filter.mpr ⟨hl, ⟨u, hul, hDy_sub_910 hu.1⟩⟩) hul
      exact ⟨hmem_α, hw_Wβ, hw_not_Bβ⟩
    -- Transfer `Φ_β w` into `D.compSet pα.i₀ k` and `r_ret_α (pos (Φ_β w)) = w`.
    have hΦβ_in_α : ∀ u ∈ D_y,
        let w := pα.e_φ₀.symm u
        Φ_α β w ∈ D.compSet pα.i₀ k ∧
        pα.r_ret (Sk.position (Φ_α β w)) = w ∧
        Sk.position (Φ_α β w) ∈ Metric.ball (D.atlas.immersion y) ((51 / 50 : ℝ) * ρ_y) ∧
        Sk.position (Φ_α α w) ∈ Metric.ball (D.atlas.immersion y) ((51 / 50 : ℝ) * ρ_y) := by
      intro u hu w
      obtain ⟨hwα, hwβ⟩ := hw_in_both u hu
      obtain ⟨hαC, hαr, hαcb⟩ := hΦ_props_α α w hwα
      obtain ⟨hβC, hβr, hβcb⟩ := hΦ_props_α β w hwβ
      have hα_cl : dist (Sk.position (Φ_α α w)) (D.atlas.immersion w) < r_patch / 10 ^ 6 := by
        have htmp := (hPatch_k α).2.2.2 (Φ_α α w) hαC hαcb
        rw [hαr, dist_comm] at htmp; exact htmp
      have hβ_cl : dist (Sk.position (Φ_α β w)) (D.atlas.immersion w) < r_patch / 10 ^ 6 := by
        have htmp := (hPatch_k β).2.2.2 (Φ_α β w) hβC hβcb
        rw [hβr, dist_comm] at htmp; exact htmp
      have hdw := hw_dist_tight u hu.1
      have hα_b : Sk.position (Φ_α α w) ∈ Metric.ball (D.atlas.immersion y) ((51 / 50 : ℝ) * ρ_y) :=
        Metric.mem_ball.mpr (by
          linarith [dist_triangle (Sk.position (Φ_α α w)) (D.atlas.immersion w) (D.atlas.immersion y),
            hρ_y_lo_rp])
      have hβ_b : Sk.position (Φ_α β w) ∈ Metric.ball (D.atlas.immersion y) ((51 / 50 : ℝ) * ρ_y) :=
        Metric.mem_ball.mpr (by
          linarith [dist_triangle (Sk.position (Φ_α β w)) (D.atlas.immersion w) (D.atlas.immersion y),
            hρ_y_lo_rp])
      have hβ_ov : dist (Sk.position (Φ_α β w)) (D.atlas.immersion y) < ε_ov := by
        linarith [Metric.mem_ball.mp hβ_b, hρ_y_hi_α, (hR'_mem_α α).2, hrp_εov]
      exact ⟨(hOv_y.2 (Φ_α β w) hβ_ov).mpr hβC,
        (hOv_y.1 (Sk.position (Φ_α β w)) hβ_ov).trans hβr, hβ_b, hα_b⟩
    -- Clopen subset `Z := {u ∈ D_y | Φ_α (e_φ₀_α.symm u) = Φ_β (e_φ₀_α.symm u)}`.
    let Z : Set pα.P₀ := {u ∈ D_y | Φ_α α (pα.e_φ₀.symm u) = Φ_α β (pα.e_φ₀.symm u)}
    have hcont_α : ContinuousOn (fun u ↦ Φ_α α (pα.e_φ₀.symm u)) D_y :=
      (hΦ_sm_α α).continuousOn.comp
        (pα.e_φ₀.continuousOn_symm.mono fun u hu ↦
          (hρ_bilip_sub α (Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos])
            (hDy_sub_910 hu.1))).1)
        fun u hu ↦ (hw_in_both u hu).1
    have hcont_β : ContinuousOn (fun u ↦ Φ_α β (pα.e_φ₀.symm u)) D_y :=
      (hΦ_sm_α β).continuousOn.comp
        (pα.e_φ₀.continuousOn_symm.mono fun u hu ↦
          (hρ_bilip_sub α (Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos])
            (hDy_sub_910 hu.1))).1)
        fun u hu ↦ (hw_in_both u hu).2
    have hZ_closed : IsClosed (Subtype.val ⁻¹' Z : Set D_y) := by
      have h_eq : (Subtype.val ⁻¹' Z : Set D_y) =
          {y : D_y | D_y.domRestrict (fun u ↦ Φ_α α (pα.e_φ₀.symm u)) y =
            D_y.domRestrict (fun u ↦ Φ_α β (pα.e_φ₀.symm u)) y} := by
        ext ⟨u, _⟩; simp [Z]
      rw [h_eq]; exact isClosed_eq hcont_α.domRestrict hcont_β.domRestrict
    have hZ_open : IsOpen (Subtype.val ⁻¹' Z : Set D_y) := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨u, huD⟩ huZ
      have huZ : Φ_α α (pα.e_φ₀.symm u) = Φ_α β (pα.e_φ₀.symm u) := huZ.2
      let w := pα.e_φ₀.symm u
      let x := Φ_α α w
      obtain ⟨hwα, hwβ⟩ := hw_in_both u huD
      obtain ⟨e_w, hwe, he_sub, he_eq, he_sm⟩ := hΦ_loc_α α w hwα
      have hρ_at : ContMDiffAt IP IP ∞ (pα.r_ret ∘ Sk.position) x := by
        have hx_t : Sk.position x ∈ pα.t_ret :=
          ((pα.hball_tU ((hUnif_α α).1 (hΦ_props_α α w hwα).2.2)).1)
        exact (pα.hr_ret_sm.contMDiffAt (pα.ht_ret_open.mem_nhds hx_t)).comp x (hSmooth_k k).contMDiffAt
      have hinj : Injective (mfderiv IP IP (pα.r_ret ∘ Sk.position) x) :=
        injective_mfderiv_of_local_right_inverse hρ_at hwe (he_eq hwe) he_sm (by
          filter_upwards [e_w.open_source.mem_nhds hwe] with w' hw'
          change pα.r_ret (Sk.position (e_w w')) = w'
          rw [he_eq hw']; exact (hΦ_props_α α w' (he_sub hw')).2.1)
      have hx_t : Sk.position x ∈ pα.t_ret :=
        ((pα.hball_tU ((hUnif_α α).1 (hΦ_props_α α w hwα).2.2)).1)
      obtain ⟨e₀, hwe₀, he₀_x, _, he₀_r, _⟩ :=
        exists_smooth_normalRetraction_local_inverse D.atlas (hSmooth_k k) pα.ht_ret_open
          pα.hr_ret_sm hx_t hinj
      rw [(hΦ_props_α α w hwα).2.1] at hwe₀ he₀_x
      have hx_tgt : x ∈ e₀.target := he₀_x ▸ e₀.map_source hwe₀
      have hα_tgt : ∀ᶠ z : D_y in 𝓝 ⟨u, huD⟩, Φ_α α (pα.e_φ₀.symm z.val) ∈ e₀.target :=
        (hcont_α.domRestrict.continuousAt).preimage_mem_nhds (e₀.open_target.mem_nhds hx_tgt)
      have hβ_tgt : ∀ᶠ z : D_y in 𝓝 ⟨u, huD⟩, Φ_α β (pα.e_φ₀.symm z.val) ∈ e₀.target :=
        (hcont_β.domRestrict.continuousAt).preimage_mem_nhds
          (e₀.open_target.mem_nhds (by change Φ_α β w ∈ e₀.target; rwa [← huZ]))
      filter_upwards [hα_tgt, hβ_tgt] with z hzα hzβ
      refine ⟨z.2, ?_⟩
      have h1 : e₀.symm (Φ_α α (pα.e_φ₀.symm z.val)) = pα.e_φ₀.symm z.val := by
        have := he₀_r _ (e₀.map_target hzα); rw [e₀.right_inv hzα] at this
        rw [← this, (hΦ_props_α α _ (hw_in_both z.val z.2).1).2.1]
      have h2 : e₀.symm (Φ_α β (pα.e_φ₀.symm z.val)) = pα.e_φ₀.symm z.val := by
        have := he₀_r _ (e₀.map_target hzβ); rw [e₀.right_inv hzβ] at this
        rw [← this, (hΦβ_in_α z.val z.2).2.1]
      exact e₀.symm.injOn hzα hzβ (h1.trans h2.symm)
    -- `Z` is nonempty by `lintegral_retracted_fiber_card_le` (1.9998 > 1.245).
    have hZ_ne : Z.Nonempty := by
      by_contra hnot
      have hZ_empty : Z = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
      let g₁ : pα.P₀ → M := fun u ↦ Φ_α α (pα.e_φ₀.symm u)
      let g₂ : pα.P₀ → M := fun u ↦ Φ_α β (pα.e_φ₀.symm u)
      let U₁ : Set M := g₁ '' D_y
      let U₂ : Set M := g₂ '' D_y
      have hopen_img : ∀ (γ : Pat), (∀ u ∈ D_y, pα.e_φ₀.symm u ∈ W_α γ \ B_set_α γ) →
          IsOpen ((fun u ↦ Φ_α γ (pα.e_φ₀.symm u)) '' D_y) := by
        intro γ hsub
        rw [isOpen_iff_mem_nhds]
        rintro _ ⟨u, huD, rfl⟩
        obtain ⟨e_w, hwe, _, he_eq, _⟩ := hΦ_loc_α γ (pα.e_φ₀.symm u) (hsub u huD)
        let hu_in := Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos] : (9 / 10 : ℝ) * R'_α α ≤ R'_α α)
          (hDy_sub_910 huD.1)
        let O_u : Set pα.P₀ := D_y ∩ pα.e_φ₀.symm ⁻¹' e_w.source
        have hOu_open : IsOpen O_u := by
          have h_eq : (pα.e_φ₀.target ∩ pα.e_φ₀.symm ⁻¹' e_w.source) ∩ D_y = O_u := by
            ext v; simp only [O_u, mem_inter_iff]
            exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨(hρ_bilip_sub α
              (Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos] : (9 / 10 : ℝ) * R'_α α ≤ R'_α α)
                (hDy_sub_910 h1.1))).1, h2⟩, h1⟩⟩
          rw [← h_eq]
          exact (pα.e_φ₀.continuousOn_symm.isOpen_inter_preimage
            pα.e_φ₀.open_target e_w.open_source).inter hDy_open
        let e_comp := (pα.e_φ₀.symm.restrOpen O_u hOu_open).trans e_w
        refine mem_nhds_iff.mpr ⟨e_comp.target, ?_, e_comp.open_target, ?_⟩
        · rintro x' hx'
          have hpre := e_comp.map_target hx'
          have hsrc_u : e_comp.symm x' ∈ O_u := hpre.1.2
          exact ⟨e_comp.symm x', hsrc_u.1, (he_eq hpre.2).symm.trans (e_comp.right_inv hx')⟩
        · refine e_comp.map_source ⟨⟨(hρ_bilip_sub α hu_in).1, ⟨huD, hwe⟩⟩, hwe⟩ |> fun h ↦ ?_
          change Φ_α γ (pα.e_φ₀.symm u) ∈ e_comp.target
          rwa [← he_eq hwe]
      have hU_open : IsOpen (U₁ ∪ U₂) :=
        (hopen_img α fun u hu ↦ (hw_in_both u hu).1).union
          (hopen_img β fun u hu ↦ (hw_in_both u hu).2)
      have hU_sub_comp : U₁ ∪ U₂ ⊆ D.compSet pα.i₀ k ∩
          Sk.position ⁻¹' Metric.ball (D.atlas.immersion y) ((51 / 50 : ℝ) * ρ_y) := by
        rintro x' (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨(hΦ_props_α α _ (hw_in_both u hu).1).1, (hΦβ_in_α u hu).2.2.2⟩
        · exact ⟨(hΦβ_in_α u hu).1, (hΦβ_in_α u hu).2.2.1⟩
      have hR'_lt_half : R'_α α ≤ pα.ρ₀ / 2 := by
        have h1 := (hR'_mem_α α).2
        have h2 := hρ_min_le (q_of α)
        linarith
      have hy_dist_2ρ : dist (D.atlas.immersion y) (D.atlas.immersion pα.y₀) < 2 * pα.ρ₀ :=
        Metric.mem_ball.mp (pα.hW_img_ball ⟨y, pα.hball_in_W (y_of α) (hy_Win α)
          ⟨u₀, Metric.ball_subset_ball hR'_lt_half (hW_inner_sub α hyα).2,
            pα.e_φ₀.left_inv hyα.1⟩, rfl⟩)
      have hU_sub_t : U₁ ∪ U₂ ⊆ Sk.position ⁻¹' pα.t_ret := by
        rintro x' (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact (pα.hball_tU ((hUnif_α α).1 (hΦ_props_α α _ (hw_in_both u hu).1).2.2)).1
        · have hx_b := Metric.mem_ball.mp (hΦβ_in_α u hu).2.2.1
          have htri := dist_triangle (Sk.position (g₂ u)) (D.atlas.immersion y) (D.atlas.immersion pα.y₀)
          have hR'_2 := (hR'_mem_α α).2
          have hρ_a := hρ_min_le (q_of α)
          exact (pα.hball_tU (Metric.mem_ball.mpr (by linarith))).1
      have hRet_norm : ∀ x' ∈ U₁ ∪ U₂,
          ‖fderiv ℝ (D.atlas.immersion ∘ pα.r_ret) (Sk.position x') - pα.P₀.starProjection‖ ≤ 1 / 32 := by
        intro x' hx'
        refine pα.hRet_deriv (Sk.position x') ?_
        rcases hx' with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact (hUnif_α α).1 (hΦ_props_α α _ (hw_in_both u hu).1).2.2
        · have hx_b := Metric.mem_ball.mp (hΦβ_in_α u hu).2.2.1
          have htri := dist_triangle (Sk.position (g₂ u)) (D.atlas.immersion y) (D.atlas.immersion pα.y₀)
          have hR'_2 := (hR'_mem_α α).2
          have hρ_a := hρ_min_le (q_of α)
          exact Metric.mem_ball.mpr (by linarith)
      have hlint := lintegral_retracted_fiber_card_le Sk (hSmooth_k k) pα.P₀ pα.b_iso
        pα.ht_ret_open (D.atlas.contMDiff_immersion.comp_contMDiffOn pα.hr_ret_sm).contDiffOn
        hU_open hU_sub_t hRet_norm
      let p_h : M → ℂ := fun x' ↦
        pα.b_iso (pα.P₀.orthogonalProjectionOnto (D.atlas.immersion (pα.r_ret (Sk.position x'))))
      have hcard2 : ∀ z ∈ pα.b_iso '' D_y,
          (2 : ℝ≥0∞) ≤ (ENat.card ↥{x' ∈ U₁ ∪ U₂ | p_h x' = z} : ℝ≥0∞) := by
        rintro _ ⟨u, hu, rfl⟩
        have hu_in := Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos] : (9 / 10 : ℝ) * R'_α α ≤ R'_α α)
          (hDy_sub_910 hu.1)
        have h_proj_u : pα.P₀.orthogonalProjectionOnto (D.atlas.immersion (pα.e_φ₀.symm u)) = u := by
          have h1 : pα.e_φ₀ (pα.e_φ₀.symm u) =
              pα.P₀.orthogonalProjectionOnto (D.atlas.immersion (pα.e_φ₀.symm u)) :=
            pα.he_eq (pα.e_φ₀.map_target (hρ_bilip_sub α hu_in).1)
          rw [← h1, pα.e_φ₀.right_inv (hρ_bilip_sub α hu_in).1]
        have h1_mem : g₁ u ∈ {x' ∈ U₁ ∪ U₂ | p_h x' = pα.b_iso u} := by
          refine ⟨Or.inl ⟨u, hu, rfl⟩, ?_⟩
          dsimp [p_h, g₁]
          rw [(hΦ_props_α α _ (hw_in_both u hu).1).2.1, h_proj_u]
        have h2_mem : g₂ u ∈ {x' ∈ U₁ ∪ U₂ | p_h x' = pα.b_iso u} := by
          refine ⟨Or.inr ⟨u, hu, rfl⟩, ?_⟩
          dsimp [p_h, g₂]
          rw [(hΦβ_in_α u hu).2.1, h_proj_u]
        have hne_g : g₁ u ≠ g₂ u := fun heq ↦ by
          have : u ∈ Z := ⟨hu, heq⟩; rw [hZ_empty] at this; exact this
        have hcard_le : (2 : ℕ∞) ≤ ENat.card ↥{x' ∈ U₁ ∪ U₂ | p_h x' = pα.b_iso u} := by
          let f_pair : Bool → ↥{x' ∈ U₁ ∪ U₂ | p_h x' = pα.b_iso u} :=
            fun c ↦ if c then ⟨g₁ u, h1_mem⟩ else ⟨g₂ u, h2_mem⟩
          have hf_inj : Function.Injective f_pair := by
            intro c₁ c₂ hc
            cases c₁ <;> cases c₂
            · rfl
            · exact False.elim (hne_g (congrArg Subtype.val hc).symm)
            · exact False.elim (hne_g (congrArg Subtype.val hc))
            · rfl
          simpa using ENat.card_le_card_of_injective hf_inj
        exact_mod_cast hcard_le
      have hopen_img_D : IsOpen (pα.b_iso '' D_y) :=
        pα.b_iso.toHomeomorph.isOpenMap D_y hDy_open
      have hlower : (2 : ℝ≥0∞) * volume (pα.b_iso '' D_y) ≤
          ∫⁻ z : ℂ, (ENat.card ↥{x' ∈ U₁ ∪ U₂ | p_h x' = z} : ℝ≥0∞) := by
        calc (2 : ℝ≥0∞) * volume (pα.b_iso '' D_y)
            = ∫⁻ _ in pα.b_iso '' D_y, (2 : ℝ≥0∞) := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ z in pα.b_iso '' D_y, (ENat.card ↥{x' ∈ U₁ ∪ U₂ | p_h x' = z} : ℝ≥0∞) :=
              setLIntegral_mono' hopen_img_D.measurableSet hcard2
          _ ≤ ∫⁻ z : ℂ, (ENat.card ↥{x' ∈ U₁ ∪ U₂ | p_h x' = z} : ℝ≥0∞) :=
              setLIntegral_le_lintegral _ _
      have hsum_ty : (∑ l ∈ t_y, D_comb_α α l) ≤ ρ_y / 100 := by
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun l ↦ Metric.closedBall (P_comb_α α l) (D_comb_α α l) ⊆ Metric.ball u₀ ρ_y) (t_near_α α))
          fun l hl _ ↦ hD_nn_α α l (Finset.mem_of_mem_filter l hl)).trans hsum_ov_le
        linarith [hρ_y_mem.1]
      have hvol_lo := volume_ball_sdiff_tiny_closedBalls pα.P₀ pα.b_iso u₀ hρ_y_pos t_y
        (P_comb_α α) (D_comb_α α)
        (fun l hl ↦ hD_nn_α α l (Finset.mem_of_mem_filter l (Finset.mem_of_mem_filter l hl)))
        hsum_ty
      have harea_hi : Sk.area (U₁ ∪ U₂) ≤
          ENNReal.ofReal (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * ρ_y) ^ 2) :=
        (measure_mono hU_sub_comp).trans (area_le_of_area_real_lt Sk (D.compSet pα.i₀ k)
          (D.atlas.immersion y) ((hEmb_k (q_of α)).2.2.2 (D.atlas.immersion y)
            (pα.hball_tU hy_in_Dα.2).2 ((51 / 50 : ℝ) * ρ_y)
            ⟨by positivity, by linarith [hρ_y_hi_α, (hR'_mem_α α).2, hrp_Ri, hR_i_le (q_of α)]⟩))
      have hchain : ENNReal.ofReal (2 * ((9999 / 10000 : ℝ) * Real.pi * ρ_y ^ 2)) ≤
          ENNReal.ofReal ((33 / 32 : ℝ) ^ 2 * (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * ρ_y) ^ 2)) := by
        calc ENNReal.ofReal (2 * ((9999 / 10000 : ℝ) * Real.pi * ρ_y ^ 2))
            = (2 : ℝ≥0∞) * ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * ρ_y ^ 2) := by
              rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
          _ ≤ (2 : ℝ≥0∞) * volume (pα.b_iso '' D_y) := mul_le_mul_right hvol_lo _
          _ ≤ ∫⁻ z : ℂ, (ENat.card ↥{x' ∈ U₁ ∪ U₂ | p_h x' = z} : ℝ≥0∞) := hlower
          _ ≤ ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) * Sk.area (U₁ ∪ U₂) := hlint
          _ ≤ ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) *
                ENNReal.ofReal (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * ρ_y) ^ 2) :=
              mul_le_mul_right harea_hi _
          _ = ENNReal.ofReal ((33 / 32 : ℝ) ^ 2 *
                (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * ρ_y) ^ 2)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
      have hbad_ineq : (33 / 32 : ℝ) ^ 2 * (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * ρ_y) ^ 2) <
          2 * ((9999 / 10000 : ℝ) * Real.pi * ρ_y ^ 2) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith [mul_pos hpi (sq_pos_of_pos hρ_y_pos)]
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hbad_ineq).not_ge hchain
    have hZ_all : Subtype.val ⁻¹' Z = (univ : Set D_y) := by
      have : PreconnectedSpace D_y := isPreconnected_iff_preconnectedSpace.mp hDy_conn
      obtain ⟨u₁, hu₁⟩ := hZ_ne
      exact IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩ ⟨⟨u₁, hu₁.1⟩, hu₁⟩
    have hu₀_in_Z : u₀ ∈ Z := by
      have : (⟨u₀, hu₀_in_Dy⟩ : D_y) ∈ (Subtype.val ⁻¹' Z : Set D_y) := by
        rw [hZ_all]; trivial
      exact this
    have heq := hu₀_in_Z.2
    dsimp [u₀] at heq
    rwa [pα.e_φ₀.left_inv hyα.1] at heq
  -- Step 15. Glue the normal lifts and recover their smooth inverse on the open image.
  have hΦ_loc_glued : ∀ (a : Fin n_pat), ∀ y ∈ V_open ∩ W_inner_α (eqv_pat a),
      ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
        y ∈ e_y.source ∧ e_y.source ⊆ V_open ∩ W_inner_α (eqv_pat a) ∧
        EqOn e_y (Φ_α (eqv_pat a)) e_y.source ∧ ContMDiffOn IP IP ∞ e_y e_y.source := by
    intro a y ⟨hyV, hyW⟩
    let α := eqv_pat a
    have hy_in : y ∈ W_α α \ B_set_α α := by
      have h := hmem_sdiff_self α ((p (q_of α)).e_φ₀ y)
        (Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) hyW.2)
        (hV_avoids_near α ((p (q_of α)).e_φ₀ y)
          (Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) hyW.2)
          (by rwa [(p (q_of α)).e_φ₀.left_inv hyW.1]))
      rwa [(p (q_of α)).e_φ₀.left_inv hyW.1] at h
    obtain ⟨e_y, hye, he_sub, he_eq, he_sm⟩ := hΦ_loc_α α y hy_in
    let e_r := e_y.restrOpen (V_open ∩ W_inner_α α) (hV_open.inter (hW_inner_open α))
    refine ⟨e_r, ⟨hye, hyV, hyW⟩, fun _ hw ↦ hw.2,
      fun _ hw ↦ he_eq hw.1, he_sm.mono fun _ hw ↦ hw.1⟩
  have hinner_sub (α : Pat) (y) (hy : y ∈ W_inner_α α) :
      y ∈ (p (q_of α)).W_open :=
    (p (q_of α)).hball_in_W (y_of α) (hy_Win α)
      ⟨(p (q_of α)).e_φ₀ y, Metric.ball_subset_ball (by
        linarith [(hR'_mem_α α).2, hrp_ρmin, hρ_min_le (q_of α)])
        (hW_inner_sub α hy).2, (p (q_of α)).e_φ₀.left_inv hy.1⟩
  obtain ⟨Φ, heq_patch, hΦ_sm, hΦ_inj, hΦ_loc, hdist, hlabel, hI, eΦ, heΦ, _, _, hnormal⟩ :=
    hGlob k hk_glob (hSmooth_k k) V_open hV_open (hV_sub_K'.trans hK'_cl_sub_K)
      n_pat (fun a ↦ W_inner_α (eqv_pat a)) (fun a ↦ q_of (eqv_pat a))
      (fun a ↦ hW_inner_open (eqv_pat a))
      (fun y hy ↦ let ⟨α, hα⟩ := mem_iUnion.mp (hW_inner_cov (hV_sub_K' hy))
        mem_iUnion.mpr ⟨eqv_pat.symm α, by simpa [eqv_pat.apply_symm_apply] using hα⟩)
      (fun a y hy ↦ hinner_sub _ y hy.2)
      (fun a ↦ Φ_α (eqv_pat a)) r_patch (by linarith [hrp_εglob])
      (fun a b y ⟨⟨hyV, hya⟩, hyb⟩ ↦ hΦ_agree (eqv_pat a) (eqv_pat b) y ⟨⟨hyV, hya⟩, hyb⟩)
      hΦ_loc_glued (by
        intro a y hy
        let α := eqv_pat a
        have hyα : y ∈ W_inner_α α := hy.2
        have hy_sd : y ∈ W_α α \ B_set_α α := by
          have hw := hmem_sdiff_self α ((p (q_of α)).e_φ₀ y)
            (Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) hyα.2)
            (hV_avoids_near α ((p (q_of α)).e_φ₀ y)
              (Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) hyα.2)
              (by rw [(p (q_of α)).e_φ₀.left_inv hyα.1]; exact hy.1))
          rwa [(p (q_of α)).e_φ₀.left_inv hyα.1] at hw
        obtain ⟨hC, hr, hcb⟩ := hΦ_props_α α y hy_sd
        have hcl := (hPatch_k α).2.2.2 (Φ_α α y) hC hcb
        rw [hr, dist_comm] at hcl
        exact ⟨hC, hr, ((p (q_of α)).hball_tU ((hUnif_α α).1 hcb)).1,
          hcl.trans_le (by linarith)⟩)
  obtain ⟨t, c, s, hs, hsum, hcover⟩ := hbudget B_pat
    (fun j α b hb ↦ ⟨(hB_in j α b hb).1, (hB_in j α b hb).2.1⟩)
    (fun j α ↦ (hB_sum j α).trans (hκ_budget.trans (min_le_right _ _)))
  obtain ⟨l, hl, hpw, hcover', hsum'⟩ := hdisks B_pat
    (fun j α b hb ↦ ⟨(hB_in j α b hb).1, (hB_in j α b hb).2.1⟩)
    (fun j α ↦ (hB_sum j α).trans (hκ_budget.trans (min_le_left _ _)))
  refine ⟨S_p, V_open, Φ, hV_open, hSp_V, hSp_def, hΦ_sm, hΦ_inj, hΦ_loc, t, c, s, hs,
    hsum, ?_, ?_, fun j y hy ↦ (hlabel j y hy).1, ?_, ⟨l, hl, hpw, ?_, hsum'⟩, hI, eΦ, heΦ, hnormal⟩
  · rintro y ⟨hy, hmiss⟩
    refine ⟨hS₁_W' hy, fun hyH ↦ hmiss ?_⟩
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hyH
    obtain ⟨j, α, hj, hb'⟩ := (hballs_mem b).mp hb
    subst j
    exact hcover _ α _ hb' ⟨y, hyb, rfl⟩
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov_open (hK'_cl_sub_K (hV_sub_K' hy)))
    exact ⟨(hdist y hy).trans_le hrp_ζ, (p j).i₀,
      Finset.mem_image_of_mem _ (Finset.mem_univ j),
      ((p j).hW_cl_sub (subset_closure hj)).2, (hlabel j y ⟨hy, hj⟩).1⟩


  · intro y hy
    obtain ⟨α, hyα⟩ := mem_iUnion.mp (hW_inner_cov (hV_sub_K' hy))
    let pq := p (q_of α)
    have hy_sd : y ∈ W_α α \ B_set_α α := by
      have hw := hmem_sdiff_self α (pq.e_φ₀ y)
        (Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) hyα.2)
        (hV_avoids_near α (pq.e_φ₀ y)
          (Metric.ball_subset_ball (by linarith [(hR'_mem_α α).1, hr_patch_pos]) hyα.2)
          (by rw [pq.e_φ₀.left_inv hyα.1]; exact hy))
      rwa [pq.e_φ₀.left_inv hyα.1] at hw
    have heq : Φ y = Φ_α α y := by
      have hp := heq_patch (eqv_pat.symm α)
      rw [eqv_pat.apply_symm_apply] at hp
      exact hp ⟨hy, hyα⟩
    have hb := (hUnif_α α).1 (hΦ_props_α α y hy_sd).2.2
    rw [← heq] at hb
    have hpr := pq.hprecision _ hb
    refine ⟨D.atlas.immersion ∘ pq.r_ret, hpr.2, ?_, ?_⟩
    · filter_upwards [(hV_open.inter pq.hW_open).eventually_mem
        ⟨hy, hinner_sub α y hyα⟩] with z hz
      exact congrArg D.atlas.immersion (hlabel (q_of α) z hz).2
    · have ht : Sk.gaussTilt pq.e₀ (1 / 256) (Φ y) < 2 * τ := heq.symm ▸ hΦ_tilt_α α y hy_sd
      have hfix (i) : pq.T₀.val (pq.e₀ i) = pq.e₀ i := by
        rw [← pq.hproj_eq]
        exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (mem_range_self i))
      have he := opNorm_sub_lt_of_gaussTiltScore_lt pq.he₀_ortho hfix
        (P := Sk.tangentPlane (Φ y)) ht
      rw [← pq.hproj_eq, norm_sub_rev] at he
      exact (norm_sub_le_norm_sub_add_norm_sub _ pq.P₀.starProjection _).trans
        ((add_le_add hpr.1 he.le).trans hcutoff.le)
  · rintro y ⟨hy, hmiss⟩
    refine ⟨hS₁_W' hy, fun hyH ↦ hmiss ?_⟩
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hyH
    obtain ⟨j, α, hj, hb'⟩ := (hballs_mem b).mp hb
    subst j
    exact hcover' _ α _ hb' hyb

/-- Forget the chart disks and the precision of the normal retractions
when only a small ambient seam budget is needed. -/
public theorem UnconditionalShrinkerAtlasData.eventually_exists_subsurface_lift
    {M : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F_flow : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C : ℝ} {B_fn : ℝ → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hsel : HasGaussianBlowupSelection F_flow μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (F : Finset D.atlas.ι) (S_good : CompactSmoothSubsurface D.atlas.manifold ∞)
    (hF : S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i))
    (hsmall16 : ∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16))
    {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    ∃ I : Finset D.atlas.ι, ∀ᶠ k in atTop,
      ∃ (S_p : CompactSmoothSubsurface D.atlas.manifold ∞) (V : Set D.atlas.manifold)
        (Φ : D.atlas.manifold → M) (hV : IsOpen V),
        S_p.carrier ⊆ V ∧ S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect ∧
        ContMDiffOn IP IP ∞ Φ V ∧ InjOn Φ V ∧
        (∀ y ∈ V, ∃ g : OpenPartialHomeomorph D.atlas.manifold M,
          y ∈ g.source ∧ g.source ⊆ V ∧ EqOn g Φ g.source) ∧
        ∃ (t : Finset ℕ) (c : ℕ → E) (s : ℕ → ℝ),
          (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i < η) ∧
          S_good.carrier \ D.atlas.immersion ⁻¹' (⋃ i ∈ t, Metric.closedBall (c i) (s i)) ⊆ V ∧
          (∀ y ∈ V, dist ((S (D.diag k)).position (Φ y)) (D.atlas.immersion y) < ζ ∧
            ∃ i ∈ I, y ∈ range (D.atlas.ιMap i) ∧ Φ y ∈ D.compSet i k) ∧
          ∃ hI : IsOpen (Φ '' V),
            ∃ e : Diffeomorph IP IP (⟨V, hV⟩ : TopologicalSpace.Opens D.atlas.manifold)
                (⟨Φ '' V, hI⟩ : TopologicalSpace.Opens M) ∞,
              (∀ y, (e y).val = Φ y.val) ∧
              ∀ z, (S (D.diag k)).position z.val - D.atlas.immersion (e.symm z).val ∈
                TauCeti.normalSubspace IP D.atlas.immersion (e.symm z).val := by
  obtain ⟨I, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hev⟩ :=
    D.exists_controlled_subsurface_lifts hsel F S_good hF hsmall16 zero_lt_one
  refine ⟨I, ?_⟩
  filter_upwards [hev hζ hη] with k hk
  obtain ⟨P, V, Φ, hV, hP, hdef, hs, hi, hl, t, c, s, hnn, hsum, hcov, hc, _, _, _, him⟩ := hk
  exact ⟨P, V, Φ, hV, hP, hdef, hs, hi, hl, t, c, s, hnn, hsum, hcov, hc, him⟩

/-- Retain the original genus-transfer interface by forgetting the seam
cover and the inverse on the full open image. -/
private theorem unconditional_hSingleK
    {M : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F_flow : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ} {Q : Set E}
    (_h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F_flow μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) :
    ∀ (_n : ℕ) (F : Finset D.atlas.ι) (_K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q _n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ _K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16)) →
      ∃ (S_p : CompactSmoothSubsurface D.atlas.manifold ∞)
        (V_open : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
        IsOpen V_open ∧ S_p.carrier ⊆ V_open ∧
        S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect ∧
        ContMDiffOn IP IP ∞ Φ V_open ∧
        InjOn Φ V_open ∧
        ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
          y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source := by
  intro n F k₀ S_good _ hF _ hsmall
  obtain ⟨_, hev⟩ := D.eventually_exists_subsurface_lift hsel F S_good hF hsmall
    zero_lt_one zero_lt_one
  obtain ⟨k, S_p, V, Φ, hV, hp, hdef, hs, hi, hl, _⟩ := hev.exists
  exact ⟨S_p, V, Φ, hV, hp, hdef, hs, hi, hl⟩

/-- **Ilmanen (1995), Theorem 1(iii) atlas genus bound (100% unconditional, zero hooks)**. -/
public theorem unconditional_materialTwiceCappedGenus_atlas_le
    {M : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F_flow : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {ε : ℝ} {Q : Set E} {G : ℕ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F_flow μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (_hε : 0 < ε)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) :=
  exists_atlas_genus_bound_of_single_k_transfer hQ D hM_genus
    (by norm_num : (0 : ℝ) < 1 / 16) (unconditional_hSingleK h hsel D)

/-- **Ilmanen (1995), Theorem 1(iii) puncture-filling genus bound (100% unconditional, zero hooks)**. -/
public theorem unconditional_materialTwiceCappedGenus_punctureFilling_le.{uE}
    {M : Type} {E : Type uE}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F_flow : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {ε : ℝ} {Q : Set E} {G : ℕ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F_flow μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (hε : 0 < ε)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {ι : Type uE} {φ : ι → 𝔻* → D.atlas.manifold} {c : ι → E}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold)
    (hT2_X :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      T2Space (PunctureFilling φ))
    (hcQ : ∀ i, c i ∈ Q)
    (hc_fin : ∀ q ∈ Q, {i : ι | c i = q}.Finite)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_punctureFilling_of_atlas_le_of_finite_fibers
    D hφ_emb hφ_atlas hT2_X hcQ hc_fin (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1)
    (unconditional_materialTwiceCappedGenus_atlas_le h hsel hQ hε D hM_genus)

end UnconditionalGenusTransfer

end LeanGeometry.Ilmanen1995
