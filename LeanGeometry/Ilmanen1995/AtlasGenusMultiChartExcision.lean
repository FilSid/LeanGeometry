module

public import LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
public import LeanGeometry.Ilmanen1995.AtlasGenusSeamExcision
import all LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
import all LeanGeometry.Ilmanen1995.AtlasGenusSeamExcision
import all LeanGeometry.Ilmanen1995.AtlasGenusBoundaryPush
import all LeanGeometry.Ilmanen1995.AtlasGenusSingleIndexTransfer
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionInverse
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionLift
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionChart
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
import all LeanGeometry.Ilmanen1995.AtlasGenusPatchOverlap
import all LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfaceHomology
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Multi-Chart Local-Window Seam-Ball Excision

Removes the boundary Lipschitz hypothesis from `AtlasGenusSeamExcision` and proves
`exists_subsurface_avoiding_locally_tiny_seam_balls_uncond` (with the merge constant `L ≥ 2`
depending solely on the ambient finite chart cover `(e, K)` and quantified before `S_good`).
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section UnconditionalExcision

/-- Any open subset `W ⊆ S.carrier` in the ambient manifold `Y` is disjoint from
`S.ambientBoundary`, by invariance of domain in a boundary half-space chart. -/
private theorem disjoint_ambientBoundary_of_isOpen_subset
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y]
    (S : CompactSmoothSubsurface Y ∞) {W : Set Y} (hW_open : IsOpen W) (hW_sub : W ⊆ S.carrier) :
    Disjoint W S.ambientBoundary := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.atlas
  rw [Set.disjoint_left]
  intro p hpW hp_bS
  obtain ⟨pt, hpt_bdry, rfl⟩ : ∃ pt ∈ S.boundary, pt.val = p := by
    simpa [CompactSmoothSubsurface.ambientBoundary] using hp_bS
  let chY := chartAt Plane pt.val
  let chS := chartAt (EuclideanHalfSpace 2) pt
  have hpt_srcY : pt.val ∈ chY.source := mem_chart_source _ pt.val
  have hpt_srcS : pt ∈ chS.source := mem_chart_source _ pt
  obtain ⟨V_Y, hV_Y_open, hV_Y_eq⟩ := isOpen_induced_iff.mp chS.open_source
  have hpt_VY : pt.val ∈ V_Y := by
    have : pt ∈ Subtype.val ⁻¹' V_Y := hV_Y_eq.symm ▸ hpt_srcS
    exact this
  let U : Set Plane := chY.target ∩ chY.symm ⁻¹' (W ∩ V_Y)
  have hU_open : IsOpen U :=
    chY.continuousOn_symm.isOpen_inter_preimage chY.open_target (hW_open.inter hV_Y_open)
  have hpU : chY pt.val ∈ U := by
    refine ⟨chY.map_source hpt_srcY, ?_⟩
    simp only [mem_preimage, mem_inter_iff, chY.left_inv hpt_srcY]
    exact ⟨hpW, hpt_VY⟩
  let g : Plane → E2 := fun v ↦
    if hv : chY.symm v ∈ S.carrier then (chS ⟨chY.symm v, hv⟩).1 else 0
  have hg_cont : ContinuousOn g U := by
    intro v hv
    refine ContinuousAt.continuousWithinAt ?_
    have hmem_S : chY.symm v ∈ S.carrier := hW_sub hv.2.1
    have hmem_srcS : (⟨chY.symm v, hmem_S⟩ : S.carrier) ∈ chS.source := by
      rw [← hV_Y_eq]; exact hv.2.2
    have hgv : g v = (chS ⟨chY.symm v, hmem_S⟩).1 := dite_eq_left hmem_S
    rw [ContinuousAt, hgv]
    intro s hs
    have hcont_chS : ContinuousAt (fun y : S.carrier ↦ (chS y).1) ⟨chY.symm v, hmem_S⟩ :=
      continuous_subtype_val.continuousAt.comp
        (chS.continuousOn.continuousAt (chS.open_source.mem_nhds hmem_srcS))
    have hpre : (fun y : S.carrier ↦ (chS y).1) ⁻¹' s ∈ 𝓝 (⟨chY.symm v, hmem_S⟩ : S.carrier) :=
      hcont_chS.preimage_mem_nhds hs
    rw [nhds_induced] at hpre
    obtain ⟨W_Y, hWY_nhds, hWY_sub⟩ := Filter.mem_comap.mp hpre
    have hcont_symm : ContinuousAt chY.symm v :=
      chY.continuousOn_symm.continuousAt (chY.open_target.mem_nhds hv.1)
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      (Filter.inter_mem (hU_open.mem_nhds hv) (hcont_symm.preimage_mem_nhds hWY_nhds)) ?_
    rintro z ⟨hzU, hzW⟩
    have hzS : chY.symm z ∈ S.carrier := hW_sub hzU.2.1
    show g z ∈ s
    rw [show g z = (chS ⟨chY.symm z, hzS⟩).1 from dite_eq_left hzS]
    exact hWY_sub hzW
  have hg_inj : InjOn g U := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : chY.symm v₁ ∈ S.carrier := hW_sub hv₁.2.1
    have h2 : chY.symm v₂ ∈ S.carrier := hW_sub hv₂.2.1
    have hs1 : (⟨chY.symm v₁, h1⟩ : S.carrier) ∈ chS.source := by rw [← hV_Y_eq]; exact hv₁.2.2
    have hs2 : (⟨chY.symm v₂, h2⟩ : S.carrier) ∈ chS.source := by rw [← hV_Y_eq]; exact hv₂.2.2
    rw [show g v₁ = (chS ⟨chY.symm v₁, h1⟩).1 from dite_eq_left h1,
      show g v₂ = (chS ⟨chY.symm v₂, h2⟩).1 from dite_eq_left h2] at heq
    have hch : chS ⟨chY.symm v₁, h1⟩ = chS ⟨chY.symm v₂, h2⟩ := Subtype.ext heq
    have hsub_eq : (⟨chY.symm v₁, h1⟩ : S.carrier) = ⟨chY.symm v₂, h2⟩ := chS.injOn hs1 hs2 hch
    exact chY.symm.injOn hv₁.1 hv₂.1 (congrArg Subtype.val hsub_eq)
  have hopen_img : IsOpen (g '' U) :=
    hU_open.image_of_continuousOn_of_injOn hg_cont hg_inj (finrank_plane.trans finrank_e2.symm)
  have hsub_half : g '' U ⊆ {z : E2 | 0 ≤ z 0} := by
    rintro _ ⟨v, hv, rfl⟩
    rw [show g v = (chS ⟨chY.symm v, hW_sub hv.2.1⟩).1 from dite_eq_left (hW_sub hv.2.1)]
    exact (chS ⟨chY.symm v, hW_sub hv.2.1⟩).2
  have hpt_img : (chS pt).1 ∈ g '' U := by
    refine ⟨chY pt.val, hpU, ?_⟩
    have hmem : chY.symm (chY pt.val) ∈ S.carrier := by rw [chY.left_inv hpt_srcY]; exact pt.2
    rw [show g (chY pt.val) = (chS ⟨chY.symm (chY pt.val), hmem⟩).1 from dite_eq_left hmem]
    congr 2; exact Subtype.ext (chY.left_inv hpt_srcY)
  have hpt_int : (𝓡∂ 2).IsInteriorPoint pt := by
    rw [chS.isInteriorPoint_iff_mem_interior_range (I := 𝓡∂ 2) hpt_srcS,
      range_modelWithCornersHalf2]
    exact interior_maximal hsub_half hopen_img hpt_img
  exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint (I := 𝓡∂ 2) pt).mp hpt_bdry) hpt_int

/-- Smooth (`C^∞`) radial `OpenPartialHomeomorph` on `E2` with source `{c}ᶜ`, equal to the
identity outside `ball c R`, and pushing `{r₀ ≤ ‖v - c‖}` strictly outside `closedBall c ρ`,
valid for **any** `0 < r₀ < ρ < R` (no `4 * ρ < R` gap required). -/
private theorem exists_radial_expansion_openPartialHomeomorph_anyR
    (c : E2) {r₀ ρ R : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ < ρ) (hR : ρ < R) :
    ∃ g : OpenPartialHomeomorph E2 E2,
      g.source = {c}ᶜ ∧
      ContDiffOn ℝ ∞ g g.source ∧
      (∀ v : E2, R ≤ ‖v - c‖ → g v = v) ∧
      (∀ v : E2, r₀ ≤ ‖v - c‖ → ρ < ‖g v - c‖) ∧
      (∀ v : E2, v ≠ c → ‖v - c‖ < R → ‖g v - c‖ < R) ∧
      (∀ v : E2, v ≠ c → g v ≠ c) := by
  let A : ℝ := r₀ ^ 2
  let P : ℝ := ρ ^ 2
  let B : ℝ := R ^ 2
  let M_mid : ℝ := (P + B) / 2
  have hA_pos : 0 < A := sq_pos_of_pos hr₀
  have hA_lt_P : A < P := by dsimp [A, P]; nlinarith
  have hP_lt_B : P < B := by dsimp [P, B]; nlinarith
  have hP_lt_M : P < M_mid := by dsimp [M_mid]; linarith
  have hM_lt_B : M_mid < B := by dsimp [M_mid]; linarith
  -- Construct a smooth bump `b` supported strictly inside `(M_mid, B)`.
  let b : ContDiffBump ((M_mid + B) / 2) :=
    { rIn := (B - M_mid) / 8
      rOut := (B - M_mid) / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hb_smooth : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb_cont : Continuous (b : ℝ → ℝ) := hb_smooth.continuous
  have hb_zero_of_ge : ∀ s : ℝ, B ≤ s → b s = 0 := fun s hs ↦ by
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    dsimp [b]; linarith
  have hb_zero_of_le : ∀ s : ℝ, s ≤ M_mid → b s = 0 := fun s hs ↦ by
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    dsimp [b]; linarith
  have hI_pos : 0 < ∫ s in M_mid..B, b s := by
    let c₀ : ℝ := (M_mid + B) / 2
    let δ : ℝ := (B - M_mid) / 8
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have h1 : (0 : ℝ) < ∫ s in (c₀ - δ)..(c₀ + δ), (1 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith
    have hle1 : ∫ s in (c₀ - δ)..(c₀ + δ), (1 : ℝ) ≤ ∫ s in (c₀ - δ)..(c₀ + δ), b s := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hb_cont.intervalIntegrable _ _) fun s hs ↦ ?_
      have hdist : dist s c₀ ≤ b.rIn := by
        have hs1 : c₀ - δ ≤ s := hs.1
        have hs2 : s ≤ c₀ + δ := hs.2
        dsimp [c₀, δ] at hs1 hs2
        rw [Real.dist_eq, abs_le]
        dsimp [b, c₀]; constructor <;> linarith
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall.mpr hdist)]
    have hnonneg : ∀ s, 0 ≤ b s := fun s ↦ b.nonneg
    have hsplit1 : ∫ s in M_mid..B, b s =
        (∫ s in M_mid..(c₀ - δ), b s) + (∫ s in (c₀ - δ)..B, b s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ s in (c₀ - δ)..B, b s =
        (∫ s in (c₀ - δ)..(c₀ + δ), b s) + (∫ s in (c₀ + δ)..B, b s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)).symm
    have ha1 : 0 ≤ ∫ s in M_mid..(c₀ - δ), b s :=
      intervalIntegral.integral_nonneg (by dsimp [c₀, δ]; linarith) fun s _ ↦ hnonneg s
    have ha2 : 0 ≤ ∫ s in (c₀ + δ)..B, b s :=
      intervalIntegral.integral_nonneg (by dsimp [c₀, δ]; linarith) fun s _ ↦ hnonneg s
    linarith
  let I_val : ℝ := ∫ s in M_mid..B, b s
  let K_sc : ℝ := (M_mid - A) / I_val
  have hK_pos : 0 < K_sc := div_pos (by linarith) hI_pos
  -- Define `h_inv(s) = s - K_sc * ∫ s..B, b u du`; its derivative is `1 + K_sc * b s ≥ 1`!
  let h_inv : ℝ → ℝ := fun s ↦ s - K_sc * ∫ u in s..B, b u
  have hh_inv_deriv : ∀ s : ℝ, HasDerivAt h_inv (1 + K_sc * b s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ ∫ u in B..x, b u) (b s) s :=
      intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable _ _)
        (hb_cont.stronglyMeasurableAtFilter _ _) hb_cont.continuousAt
    have h2 : HasDerivAt (fun x : ℝ ↦ ∫ u in x..B, b u) (-b s) s := by
      have heq : (fun x : ℝ ↦ ∫ u in x..B, b u) = fun x : ℝ ↦ -(∫ u in B..x, b u) := by
        ext x; exact intervalIntegral.integral_symm B x
      rw [heq]; exact h1.neg
    have h3 : HasDerivAt (fun x : ℝ ↦ x - K_sc * ∫ u in x..B, b u) (1 - K_sc * (-b s)) s :=
      (hasDerivAt_id s).sub (h2.const_mul K_sc)
    have h4 : (1 : ℝ) - K_sc * (-b s) = 1 + K_sc * b s := by ring
    rwa [h4] at h3
  have hh_inv_deriv_eq : deriv h_inv = fun s : ℝ ↦ 1 + K_sc * b s := by
    ext s; exact (hh_inv_deriv s).deriv
  have hh_inv_deriv_ge : ∀ s : ℝ, 1 ≤ 1 + K_sc * b s := fun s ↦ by
    have : 0 ≤ K_sc * b s := mul_nonneg hK_pos.le b.nonneg
    linarith
  have hh_inv_smooth : ContDiff ℝ ∞ h_inv := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hh_inv_deriv s).differentiableAt, ?_⟩
    rw [hh_inv_deriv_eq]
    exact contDiff_const.add (contDiff_const.mul hb_smooth)
  have hh_inv_strictMono : StrictMono h_inv :=
    strictMono_of_deriv_pos fun s ↦ by rw [hh_inv_deriv_eq]; linarith [hh_inv_deriv_ge s]
  have hh_inv_id : ∀ s : ℝ, B ≤ s → h_inv s = s := fun s hs ↦ by
    have hz : ∫ u in s..B, b u = 0 := by
      rw [intervalIntegral.integral_symm B s]
      have : ∫ u in B..s, b u = 0 := by
        have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (0 : ℝ)) (Set.uIcc B s) := fun u hu ↦ by
          rw [uIcc_of_le hs] at hu; exact hb_zero_of_ge u hu.1
        rw [intervalIntegral.integral_congr heq]; simp
      simp [this]
    simp [h_inv, hz]
  have hh_inv_le_M : ∀ s : ℝ, s ≤ M_mid → h_inv s = s - (M_mid - A) := fun s hs ↦ by
    have hzero : ∫ u in s..M_mid, b u = 0 := by
      have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (0 : ℝ)) (Set.uIcc s M_mid) := fun u hu ↦ by
        rw [uIcc_of_le hs] at hu; exact hb_zero_of_le u hu.2
      rw [intervalIntegral.integral_congr heq]; simp
    have hadd : ∫ u in s..B, b u = (∫ u in s..M_mid, b u) + ∫ u in M_mid..B, b u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)).symm
    dsimp [h_inv]
    rw [hadd, hzero, zero_add]
    change s - K_sc * I_val = s - (M_mid - A)
    dsimp [K_sc]
    rw [div_mul_cancel₀ _ hI_pos.ne']
  have hh_inv_surj : Surjective h_inv := by
    intro y
    let a : ℝ := min M_mid (y + (M_mid - A))
    let d : ℝ := max B y
    have ha_le : a ≤ d := by dsimp [a, d]; linarith [min_le_left M_mid (y + (M_mid - A)), le_max_left B y]
    have hfa : h_inv a ≤ y := by
      rw [hh_inv_le_M a (min_le_left _ _)]
      linarith [min_le_right M_mid (y + (M_mid - A))]
    have hfd : y ≤ h_inv d := by
      rw [hh_inv_id d (le_max_left _ _)]
      exact le_max_right B y
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc ha_le hh_inv_smooth.continuous.continuousOn ⟨hfa, hfd⟩
    exact ⟨s, hs⟩
  -- Obtain the global `C^∞` inverse `h` of `h_inv`.
  let h_equiv : ℝ ≃ₜ ℝ :=
    (hh_inv_strictMono.orderIsoOfSurjective h_inv hh_inv_surj).toHomeomorph
  let h : ℝ → ℝ := h_equiv.symm
  have hh_inv_left : ∀ s, h (h_inv s) = s := h_equiv.symm_apply_apply
  have hh_inv_right : ∀ t, h_inv (h t) = t := h_equiv.apply_symm_apply
  have hh_strictMono : StrictMono h := fun t₁ t₂ ht ↦ by
    by_contra hle; push Not at hle
    have := hh_inv_strictMono.monotone hle
    rw [hh_inv_right, hh_inv_right] at this
    linarith
  have hh_id : ∀ t : ℝ, B ≤ t → h t = t := fun t ht ↦ by
    calc h t = h (h_inv t) := by rw [hh_inv_id t ht]
      _ = t := hh_inv_left t
  have hh_at_A : h A = M_mid := by
    have h1 : h_inv M_mid = A := by rw [hh_inv_le_M M_mid le_rfl]; ring
    rw [← h1, hh_inv_left]
  have hh_pos : ∀ t : ℝ, 0 < t → 0 < h t := fun t ht ↦ by
    have hle : h_inv t ≤ t := by
      by_cases htB : t ≤ B
      · dsimp [h_inv]
        have hnn : 0 ≤ ∫ u in t..B, b u := intervalIntegral.integral_nonneg htB fun _ _ ↦ b.nonneg
        have : 0 ≤ K_sc * ∫ u in t..B, b u := mul_nonneg hK_pos.le hnn
        linarith
      · push Not at htB
        rw [hh_inv_id t htB.le]
    have h1 : t ≤ h t := by
      have := hh_strictMono.monotone hle
      rwa [hh_inv_left] at this
    linarith
  have hh_smooth : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro t
    let s := h t
    have hds : 0 < 1 + K_sc * b s := by linarith [hh_inv_deriv_ge s]
    have hhasF : HasStrictFDerivAt h_inv (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 + K_sc * b s)) s := by
      have h1 := (hh_inv_smooth.contDiffAt (x := s)).hasStrictDerivAt (hh_inv_deriv s) (by simp)
      exact h1.hasStrictFDerivAt
    let f' : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun x ↦ (1 + K_sc * b s) * x
        invFun := fun x ↦ (1 + K_sc * b s)⁻¹ * x
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun r x ↦ by simp; ring
        left_inv := fun x ↦ by simp [inv_mul_cancel_left₀ hds.ne']
        right_inv := fun x ↦ by simp [mul_inv_cancel_left₀ hds.ne']
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hhasF' : HasStrictFDerivAt h_inv (f' : ℝ →L[ℝ] ℝ) s := by
      convert hhasF using 1
      ext; simp [f']
    let loc := hhasF'.localInverse h_inv f' s
    have hloc_smooth : ContDiffAt ℝ ∞ loc (h_inv s) :=
      hh_inv_smooth.contDiffAt.to_localInverse hhasF'.hasFDerivAt (by simp)
    have heq_ev : h =ᶠ[𝓝 t] loc := by
      have hhs : h_inv s = t := hh_inv_right t
      have hcont_h : ContinuousAt h t := h_equiv.symm.continuous.continuousAt
      have hev1 : ∀ᶠ y in 𝓝 t, h y ∈ (hhasF'.toOpenPartialHomeomorph h_inv).source :=
        hcont_h.preimage_mem_nhds
          ((hhasF'.toOpenPartialHomeomorph h_inv).open_source.mem_nhds
            (hhasF'.mem_toOpenPartialHomeomorph_source))
      filter_upwards [hev1] with y hy
      have h2 := (hhasF'.toOpenPartialHomeomorph h_inv).left_inv hy
      change loc (h_inv (h y)) = h y at h2
      rw [hh_inv_right y] at h2
      exact h2.symm
    rw [hh_inv_right t] at hloc_smooth
    exact hloc_smooth.congr_of_eventuallyEq heq_ev
  -- Now construct the radial `OpenPartialHomeomorph` on `E2` with source `{c}ᶜ`,
  -- identically to `AtlasGenusNormalRetractionLift.exists_radial_expansion_openPartialHomeomorph`.
  let φ : E2 → E2 := fun v ↦
    if v = c then c else c + Real.sqrt (h (‖v - c‖ ^ 2) / ‖v - c‖ ^ 2) • (v - c)
  let ψ : E2 → E2 := fun w ↦
    if w = c then c else c + Real.sqrt (h_inv (‖w - c‖ ^ 2) / ‖w - c‖ ^ 2) • (w - c)
  have hnorm_φ : ∀ v : E2, v ≠ c → ‖φ v - c‖ ^ 2 = h (‖v - c‖ ^ 2) := by
    intro v hv
    have hnv : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
    have hnv2 : 0 < ‖v - c‖ ^ 2 := sq_pos_of_pos hnv
    have hh_nn : 0 ≤ h (‖v - c‖ ^ 2) := (hh_pos _ hnv2).le
    simp only [φ, hv, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg hh_nn hnv2.le)]
    exact div_mul_cancel₀ _ hnv2.ne'
  have hφ_ne : ∀ v : E2, v ≠ c → φ v ≠ c := fun v hv heq ↦ by
    have h1 := hnorm_φ v hv
    rw [heq, sub_self, norm_zero, sq, mul_zero] at h1
    exact (hh_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))).ne h1
  have hφ_id : ∀ v : E2, R ≤ ‖v - c‖ → φ v = v := by
    intro v hv
    have hR_pos : 0 < R := by linarith
    have hvne : v ≠ c := fun heq ↦ by rw [heq, sub_self, norm_zero] at hv; linarith
    have hB_le : B ≤ ‖v - c‖ ^ 2 := by dsimp [B]; nlinarith
    simp only [φ, hvne, ↓reduceIte, hh_id _ hB_le,
      div_self (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvne))).ne',
      Real.sqrt_one, one_smul, add_sub_cancel]
  have hφ_push : ∀ v : E2, r₀ ≤ ‖v - c‖ → ρ < ‖φ v - c‖ := by
    intro v hv
    have hvne : v ≠ c := fun heq ↦ by rw [heq, sub_self, norm_zero] at hv; linarith
    have hA_le : A ≤ ‖v - c‖ ^ 2 := by dsimp [A]; nlinarith
    have h1 : ‖φ v - c‖ ^ 2 = h (‖v - c‖ ^ 2) := hnorm_φ v hvne
    have h2 : M_mid ≤ h (‖v - c‖ ^ 2) := by rw [← hh_at_A]; exact hh_strictMono.monotone hA_le
    have h3 : ρ ^ 2 < ‖φ v - c‖ ^ 2 := by rw [h1]; exact hP_lt_M.trans_le h2
    nlinarith [norm_nonneg (φ v - c)]
  have hφ_ball : ∀ v : E2, v ≠ c → ‖v - c‖ < R → ‖φ v - c‖ < R := by
    intro v hv hlt
    have h1 : ‖φ v - c‖ ^ 2 = h (‖v - c‖ ^ 2) := hnorm_φ v hv
    have h2 : ‖v - c‖ ^ 2 < B := by dsimp [B]; nlinarith [norm_nonneg (v - c)]
    have h3 : h (‖v - c‖ ^ 2) < B := by rw [← hh_id B le_rfl]; exact hh_strictMono h2
    have hR_pos : 0 < R := by linarith
    nlinarith [norm_nonneg (φ v - c)]
  have hφ_smooth : ContDiffOn ℝ ∞ φ {c}ᶜ := by
    intro v hv
    have hne : v ≠ c := hv
    have hnv2 : 0 < ‖v - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hq_pos : 0 < h (‖v - c‖ ^ 2) / ‖v - c‖ ^ 2 := div_pos (hh_pos _ hnv2) hnv2
    have hsq : ContDiffAt ℝ ∞ (fun x : E2 ↦ ‖x - c‖ ^ 2) v :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
    have hnum : ContDiffAt ℝ ∞ (fun x : E2 ↦ h (‖x - c‖ ^ 2)) v :=
      (hh_smooth.contDiffAt).comp v hsq
    have hdiv : ContDiffAt ℝ ∞ (fun x : E2 ↦ h (‖x - c‖ ^ 2) / ‖x - c‖ ^ 2) v :=
      hnum.div hsq hnv2.ne'
    have hsqrt : ContDiffAt ℝ ∞ (fun x : E2 ↦ Real.sqrt (h (‖x - c‖ ^ 2) / ‖x - c‖ ^ 2)) v :=
      (Real.contDiffAt_sqrt hq_pos.ne').comp v hdiv
    have hloc : ContDiffAt ℝ ∞ (fun x : E2 ↦
        c + Real.sqrt (h (‖x - c‖ ^ 2) / ‖x - c‖ ^ 2) • (x - c)) v :=
      contDiffAt_const.add (hsqrt.smul (contDiffAt_id.sub contDiffAt_const))
    have hev : φ =ᶠ[𝓝 v] fun x : E2 ↦
        c + Real.sqrt (h (‖x - c‖ ^ 2) / ‖x - c‖ ^ 2) • (x - c) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hv] with x hx
      exact ite_eq_right fun hxc ↦ hx hxc
    exact (hloc.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Target is `{w | h 0 < ‖w - c‖ ^ 2}`, where `h_inv (‖w - c‖ ^ 2) > 0`.
  let T_tgt : Set E2 := {w : E2 | h 0 < ‖w - c‖ ^ 2}
  have hT_open : IsOpen T_tgt :=
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm.pow 2)
  have hφ_maps : MapsTo φ {c}ᶜ T_tgt := by
    intro v hv
    change h 0 < ‖φ v - c‖ ^ 2
    rw [hnorm_φ v hv]
    exact hh_strictMono (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))
  have hψ_maps : MapsTo ψ T_tgt {c}ᶜ := by
    intro w hw
    have hw_ne : w ≠ c := by
      intro heq; subst heq
      have h1 : h 0 < 0 := by simpa [T_tgt] using hw
      have h0_nn : 0 ≤ h 0 := by
        have hle : h_inv 0 ≤ 0 := by
          dsimp [h_inv]
          have hnn : 0 ≤ ∫ u in (0 : ℝ)..B, b u :=
            intervalIntegral.integral_nonneg (by dsimp [B]; positivity) fun _ _ ↦ b.nonneg
          have : 0 ≤ K_sc * ∫ u in (0 : ℝ)..B, b u := mul_nonneg hK_pos.le hnn
          linarith
        have := hh_strictMono.monotone hle
        rwa [hh_inv_left] at this
      linarith
    have hhi_pos : 0 < h_inv (‖w - c‖ ^ 2) := by
      have := hh_inv_strictMono (show h 0 < ‖w - c‖ ^ 2 from hw)
      rwa [hh_inv_right] at this
    intro heq
    have hnw2 : 0 < ‖w - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne))
    have hnorm : ‖ψ w - c‖ ^ 2 = h_inv (‖w - c‖ ^ 2) := by
      simp only [ψ, hw_ne, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg hhi_pos.le hnw2.le)]
      exact div_mul_cancel₀ _ hnw2.ne'
    rw [heq, sub_self, norm_zero, sq, mul_zero] at hnorm
    linarith
  have hψ_left : LeftInvOn ψ φ {c}ᶜ := by
    intro v hv
    have hvne : v ≠ c := hv
    have hwne : φ v ≠ c := hφ_ne v hvne
    have hnv : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvne)
    have hnv2 : 0 < ‖v - c‖ ^ 2 := sq_pos_of_pos hnv
    have hh_p : 0 < h (‖v - c‖ ^ 2) := hh_pos _ hnv2
    have hnw2 : ‖φ v - c‖ ^ 2 = h (‖v - c‖ ^ 2) := hnorm_φ v hvne
    dsimp only [ψ]
    rw [ite_eq_right (fun h ↦ (hwne h).elim), hnw2, hh_inv_right]
    dsimp only [φ]
    rw [ite_eq_right (fun h ↦ (hvne h).elim), add_sub_cancel_left, smul_smul,
      ← Real.sqrt_mul (div_nonneg hnv2.le hh_p.le)]
    have hmul : (‖v - c‖ ^ 2 / h (‖v - c‖ ^ 2)) * (h (‖v - c‖ ^ 2) / ‖v - c‖ ^ 2) = 1 := by
      have h1 : ‖v - c‖ ≠ 0 := hnv.ne'
      have h2 : h (‖v - c‖ ^ 2) ≠ 0 := hh_p.ne'
      field_simp [h1, h2]
    rw [hmul, Real.sqrt_one, one_smul, add_sub_cancel]
  have hψ_right : RightInvOn ψ φ T_tgt := by
    intro w hw
    have hhi_pos : 0 < h_inv (‖w - c‖ ^ 2) := by
      have := hh_inv_strictMono (show h 0 < ‖w - c‖ ^ 2 from hw)
      rwa [hh_inv_right] at this
    have hwne : w ≠ c := by
      intro heq; subst heq
      have h1 : h 0 < 0 := by simpa [T_tgt] using hw
      have h0_nn : 0 ≤ h 0 := by
        have hle : h_inv 0 ≤ 0 := by
          dsimp [h_inv]
          have hnn : 0 ≤ ∫ u in (0 : ℝ)..B, b u :=
            intervalIntegral.integral_nonneg (by dsimp [B]; positivity) fun _ _ ↦ b.nonneg
          have : 0 ≤ K_sc * ∫ u in (0 : ℝ)..B, b u := mul_nonneg hK_pos.le hnn
          linarith
        have := hh_strictMono.monotone hle
        rwa [hh_inv_left] at this
      linarith
    have hnw : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
    have hnw2 : 0 < ‖w - c‖ ^ 2 := sq_pos_of_pos hnw
    have hψne : ψ w ≠ c := hψ_maps hw
    have hnormψ : ‖ψ w - c‖ ^ 2 = h_inv (‖w - c‖ ^ 2) := by
      simp only [ψ, hwne, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg hhi_pos.le hnw2.le)]
      exact div_mul_cancel₀ _ hnw2.ne'
    dsimp only [φ]
    rw [ite_eq_right (fun h ↦ (hψne h).elim), hnormψ, hh_inv_left]
    dsimp only [ψ]
    rw [ite_eq_right (fun h ↦ (hwne h).elim), add_sub_cancel_left, smul_smul,
      ← Real.sqrt_mul (div_nonneg hnw2.le hhi_pos.le)]
    have hmul : (‖w - c‖ ^ 2 / h_inv (‖w - c‖ ^ 2)) * (h_inv (‖w - c‖ ^ 2) / ‖w - c‖ ^ 2) = 1 := by
      have h1 : ‖w - c‖ ≠ 0 := hnw.ne'
      have h2 : h_inv (‖w - c‖ ^ 2) ≠ 0 := hhi_pos.ne'
      field_simp [h1, h2]
    rw [hmul, Real.sqrt_one, one_smul, add_sub_cancel]
  have hψ_cont : ContinuousOn ψ T_tgt := by
    intro w hw
    have hwne : w ≠ c := by
      intro heq; subst heq
      have h1 : h 0 < 0 := by simpa [T_tgt] using hw
      have h0_nn : 0 ≤ h 0 := by
        have hle : h_inv 0 ≤ 0 := by
          dsimp [h_inv]
          have hnn : 0 ≤ ∫ u in (0 : ℝ)..B, b u :=
            intervalIntegral.integral_nonneg (by dsimp [B]; positivity) fun _ _ ↦ b.nonneg
          have : 0 ≤ K_sc * ∫ u in (0 : ℝ)..B, b u := mul_nonneg hK_pos.le hnn
          linarith
        have := hh_strictMono.monotone hle
        rwa [hh_inv_left] at this
      linarith
    have hnw2 : ‖w - c‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwne))).ne'
    have hloc : ContinuousAt (fun x : E2 ↦
        c + Real.sqrt (h_inv (‖x - c‖ ^ 2) / ‖x - c‖ ^ 2) • (x - c)) w := by
      have hsq : ContinuousAt (fun x : E2 ↦ ‖x - c‖ ^ 2) w :=
        ((continuous_id.sub continuous_const).norm.pow 2).continuousAt
      have hnum : ContinuousAt (fun x : E2 ↦ h_inv (‖x - c‖ ^ 2)) w :=
        hh_inv_smooth.continuous.continuousAt.comp hsq
      have hdiv : ContinuousAt (fun x : E2 ↦ h_inv (‖x - c‖ ^ 2) / ‖x - c‖ ^ 2) w :=
        hnum.div hsq hnw2
      exact continuousAt_const.add
        ((Real.continuous_sqrt.continuousAt.comp hdiv).smul (continuousAt_id.sub continuousAt_const))
    have hev : ψ =ᶠ[𝓝 w] fun x : E2 ↦
        c + Real.sqrt (h_inv (‖x - c‖ ^ 2) / ‖x - c‖ ^ 2) • (x - c) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hwne] with x hx
      exact ite_eq_right fun hxc ↦ hx hxc
    exact (hloc.congr hev.symm).continuousWithinAt
  let g : OpenPartialHomeomorph E2 E2 :=
    { toFun := φ
      invFun := ψ
      source := {c}ᶜ
      target := T_tgt
      map_source' := hφ_maps
      map_target' := hψ_maps
      left_inv' := hψ_left
      right_inv' := hψ_right
      open_source := isOpen_compl_singleton
      open_target := hT_open
      continuousOn_toFun := hφ_smooth.continuousOn
      continuousOn_invFun := hψ_cont }
  exact ⟨g, rfl, hφ_smooth, hφ_id, hφ_push, hφ_ball, hφ_ne⟩

/-- Smooth (`C^∞`) global homeomorphism `f : E2 ≃ₜ E2` equal to `id` outside `Metric.ball c R`,
preserving `Metric.ball c R`, and mapping a given interior point `p ∈ Metric.ball c R` to `c`. -/
private theorem exists_diffeo_ball_move_point_to_center
    (c p : E2) {R : ℝ} (hR : 0 < R) (hp : p ∈ Metric.ball c R) :
    ∃ f : E2 ≃ₜ E2,
      ContDiff ℝ ∞ f ∧
      f p = c ∧
      (∀ v : E2, R ≤ ‖v - c‖ → f v = v) ∧
      (∀ v : E2, ‖v - c‖ < R → ‖f v - c‖ < R) := by
  by_cases hpc : p = c
  · subst hpc
    exact ⟨Homeomorph.refl E2, contDiff_id, rfl, fun _ _ ↦ rfl, fun _ hv ↦ hv⟩
  have hpc_dist : ‖p - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  let r_in : ℝ := (‖p - c‖ + R) / 2
  have hr_in_pos : 0 < r_in := by
    dsimp [r_in]; linarith [norm_nonneg (p - c)]
  have hr_in_lt : r_in < R := by dsimp [r_in]; linarith
  let b : ContDiffBump c :=
    { rIn := r_in
      rOut := R
      rIn_pos := hr_in_pos
      rIn_lt_rOut := hr_in_lt }
  have hb_smooth : ContDiff ℝ ∞ (b : E2 → ℝ) := b.contDiff
  have hdb_cont : Continuous (fun x : E2 ↦ ‖fderiv ℝ (b : E2 → ℝ) x‖) :=
    (hb_smooth.continuous_fderiv (by simp)).norm
  have hcb_comp : IsCompact (Metric.closedBall c R) := isCompact_closedBall c R
  obtain ⟨M₀, hM₀⟩ := hcb_comp.exists_bound_of_continuousOn hdb_cont.continuousOn
  let M_b : ℝ := max M₀ 1
  have hMb_pos : 0 < M_b := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdb_le : ∀ x : E2, ‖fderiv ℝ (b : E2 → ℝ) x‖ ≤ M_b := by
    intro x
    by_cases hx : x ∈ Metric.closedBall c R
    · have h1 := hM₀ x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    · have hx_open : x ∈ (Metric.closedBall c R)ᶜ := hx
      have hev : (b : E2 → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hx_open] with z hz
        refine b.zero_of_le_dist ?_
        rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hz
        exact hz.le
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hMb_pos.le
  have hb_lip : ∀ x y : E2, ‖b x - b y‖ ≤ M_b * ‖x - y‖ := by
    intro x y
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := (b : E2 → ℝ))
      (fun z _ ↦ hb_smooth.differentiable (by simp) z)
      (fun z _ ↦ hdb_le z) convex_univ (mem_univ y) (mem_univ x)
    exact h1
  let N : ℕ := Nat.floor (2 * M_b * ‖c - p‖) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 2 * M_b * ‖c - p‖ < (N : ℝ) := by
    dsimp [N]
    push_cast
    exact Nat.lt_floor_add_one _
  let v₀ : E2 := ((1 : ℝ) / (N : ℝ)) • (c - p)
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hlip_half : M_b * ‖v₀‖ ≤ 1 / 2 := by
    dsimp [v₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : M_b * ((1 / (N : ℝ)) * ‖c - p‖) = (M_b * ‖c - p‖) / (N : ℝ) := by ring
    rw [h1, div_le_iff₀ hN_rpos]
    linarith
  let T : E2 → E2 := fun x ↦ x + b x • v₀
  have hT_smooth : ContDiff ℝ ∞ T :=
    contDiff_id.add (hb_smooth.smul contDiff_const)
  have hT_id : ∀ x : E2, R ≤ ‖x - c‖ → T x = x := fun x hx ↦ by
    have hbx : b x = 0 := b.zero_of_le_dist (by rwa [dist_eq_norm])
    simp [T, hbx]
  have hT_sub_le : ∀ x₁ x₂ : E2, (1 / 2 : ℝ) * ‖x₁ - x₂‖ ≤ ‖T x₁ - T x₂‖ := by
    intro x₁ x₂
    have hdiff : T x₁ - T x₂ = (x₁ - x₂) + (b x₁ - b x₂) • v₀ := by
      dsimp [T]; rw [sub_smul]; abel
    have hbd : ‖(b x₁ - b x₂) • v₀‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |b x₁ - b x₂| * ‖v₀‖
          = ‖b x₁ - b x₂‖ * ‖v₀‖ := rfl
        _ ≤ (M_b * ‖x₁ - x₂‖) * ‖v₀‖ := mul_le_mul_of_nonneg_right (hb_lip x₁ x₂) (norm_nonneg _)
        _ = (M_b * ‖v₀‖) * ‖x₁ - x₂‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hlip_half (norm_nonneg _)
    have htri : ‖x₁ - x₂‖ ≤ ‖T x₁ - T x₂‖ + ‖(b x₁ - b x₂) • v₀‖ := by
      have heq : x₁ - x₂ = (T x₁ - T x₂) - (b x₁ - b x₂) • v₀ := by rw [hdiff]; abel
      calc ‖x₁ - x₂‖ = ‖(T x₁ - T x₂) - (b x₁ - b x₂) • v₀‖ := by rw [heq]
        _ ≤ ‖T x₁ - T x₂‖ + ‖(b x₁ - b x₂) • v₀‖ := norm_sub_le _ _
    linarith
  have hT_inj : Injective T := fun x₁ x₂ heq ↦ by
    have h1 := hT_sub_le x₁ x₂
    rw [heq, sub_self, norm_zero] at h1
    have h2 : ‖x₁ - x₂‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  have hT_surj : Surjective T := by
    intro y
    let g_y : E2 → E2 := fun x ↦ y - b x • v₀
    have hg_con : ContractingWith (1 / 2 : ℝ≥0) g_y := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have hdiff : g_y x₁ - g_y x₂ = (b x₂ - b x₁) • v₀ := by
        dsimp [g_y]; rw [sub_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      calc |b x₂ - b x₁| * ‖v₀‖
          = ‖b x₂ - b x₁‖ * ‖v₀‖ := rfl
        _ ≤ (M_b * ‖x₂ - x₁‖) * ‖v₀‖ := mul_le_mul_of_nonneg_right (hb_lip x₂ x₁) (norm_nonneg _)
        _ = (M_b * ‖v₀‖) * ‖x₁ - x₂‖ := by rw [norm_sub_rev]; ring
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by
            push_cast; exact mul_le_mul_of_nonneg_right hlip_half (norm_nonneg _)
    let x : E2 := hg_con.fixedPoint g_y
    have hx_fix : g_y x = x := hg_con.fixedPoint_isFixedPt
    refine ⟨x, ?_⟩
    have hfx : y - b x • v₀ = x := hx_fix
    dsimp [T]
    calc x + b x • v₀ = (y - b x • v₀) + b x • v₀ := by rw [hfx]
      _ = y := sub_add_cancel _ _
  let e_T_equiv : E2 ≃ E2 := Equiv.ofBijective T ⟨hT_inj, hT_surj⟩
  have hT_symm_lip : LipschitzWith (2 : ℝ≥0) e_T_equiv.symm := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hT_sub_le (e_T_equiv.symm y₁) (e_T_equiv.symm y₂)
    have he1 : T (e_T_equiv.symm y₁) = y₁ := e_T_equiv.apply_symm_apply y₁
    have he2 : T (e_T_equiv.symm y₂) = y₂ := e_T_equiv.apply_symm_apply y₂
    rw [he1, he2] at h1
    push_cast; linarith
  let e_T : E2 ≃ₜ E2 :=
    { toEquiv := e_T_equiv
      continuous_toFun := hT_smooth.continuous
      continuous_invFun := hT_symm_lip.continuous }
  have hT_ball : ∀ x : E2, ‖x - c‖ < R → ‖e_T x - c‖ < R := by
    intro x hx
    by_contra hge; push Not at hge
    have h1 : T (e_T x) = e_T x := hT_id (e_T x) hge
    have h2 : e_T x = x := hT_inj h1
    rw [h2] at hge; linarith
  -- Iterate `e_T` `N` times!
  let f : E2 ≃ₜ E2 := e_T ^ N
  have hf_toFun : ∀ k : ℕ, ((e_T ^ k : E2 ≃ₜ E2) : E2 → E2) = T^[k] := by
    intro k
    induction k with
    | zero => funext x; rfl
    | succ k ih =>
      funext x
      rw [pow_succ', Homeomorph.mul_apply, Function.iterate_succ_apply']
      change T ((e_T ^ k : E2 ≃ₜ E2) x) = T (T^[k] x)
      rw [ih]
  have hf_smooth : ContDiff ℝ ∞ f := by
    have hiter : ∀ k : ℕ, ContDiff ℝ ∞ (T^[k]) := by
      intro k
      induction k with
      | zero => exact contDiff_id
      | succ k ih =>
        rw [Function.iterate_succ']
        exact hT_smooth.comp ih
    change ContDiff ℝ ∞ ((e_T ^ N : E2 ≃ₜ E2) : E2 → E2)
    rw [hf_toFun N]
    exact hiter N
  have hf_id : ∀ v : E2, R ≤ ‖v - c‖ → f v = v := by
    intro v hv
    change ((e_T ^ N : E2 ≃ₜ E2) : E2 → E2) v = v
    rw [hf_toFun N]
    induction N with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hT_id v hv]
  have hf_ball : ∀ v : E2, ‖v - c‖ < R → ‖f v - c‖ < R := by
    intro v hv
    change ‖((e_T ^ N : E2 ≃ₜ E2) : E2 → E2) v - c‖ < R
    rw [hf_toFun N]
    induction N with
    | zero => exact hv
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT_ball _ ih
  have hf_p : f p = c := by
    change ((e_T ^ N : E2 ≃ₜ E2) : E2 → E2) p = c
    rw [hf_toFun N]
    have hstep : ∀ k : ℕ, k ≤ N → T^[k] p = p + (k : ℝ) • v₀ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < N := Nat.lt_of_succ_le hk
        rw [Function.iterate_succ_apply', ih (Nat.le_of_lt hk_lt)]
        have hmem_in : p + (k : ℝ) • v₀ ∈ Metric.closedBall c r_in := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hcoef : (p + (k : ℝ) • v₀) - c = (1 - (k : ℝ) / (N : ℝ)) • (p - c) := by
            dsimp [v₀]
            rw [smul_smul, sub_smul, one_smul]
            have hcp : c - p = -(p - c) := by abel
            rw [hcp, smul_neg]
            have h1 : (k : ℝ) * (1 / (N : ℝ)) = (k : ℝ) / (N : ℝ) := by ring
            rw [h1]; abel
          rw [hcoef, norm_smul, Real.norm_eq_abs]
          have hkn : (k : ℝ) / (N : ℝ) ≤ 1 := by
            rw [div_le_one hN_rpos]; exact_mod_cast hk_lt.le
          have hkn_nn : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
          rw [abs_of_nonneg (by linarith)]
          calc (1 - (k : ℝ) / (N : ℝ)) * ‖p - c‖
              ≤ 1 * ‖p - c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ = ‖p - c‖ := one_mul _
            _ ≤ r_in := by dsimp [r_in]; linarith
        have hb1 : b (p + (k : ℝ) • v₀) = 1 := b.one_of_mem_closedBall hmem_in
        dsimp [T]
        rw [hb1, one_smul, Nat.cast_succ, add_smul, one_smul, add_assoc]
    rw [hstep N le_rfl]
    dsimp [v₀]
    rw [smul_smul, mul_one_div_cancel hN_rpos.ne', one_smul]
    abel
  exact ⟨f, hf_smooth, hf_p, hf_id, hf_ball⟩

/-- **Unconditional single-ball excision inside an arbitrary open ball `Metric.ball c R`**
(no `hBdry_lip`, no `4 * ρ < R` gap!):
given any `S : CompactSmoothSubsurface Y ∞`, chart `e : OpenPartialHomeomorph Y E2`,
and `0 < ρ < R` with `Metric.ball c R ⊆ e.target`, produces `S' : CompactSmoothSubsurface Y ∞`
with `S'.carrier ⊆ (S.carrier ∪ e.symm '' Metric.ball c R) \ (e.symm '' Metric.closedBall c ρ)`
and `S'.twiceEulerDefect = S.twiceEulerDefect`. -/
private theorem exists_subsurface_excising_single_ball_in_open
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    (S : CompactSmoothSubsurface Y ∞)
    (e : OpenPartialHomeomorph Y E2)
    (he_smooth : ContMDiffOn IP 𝓘(ℝ, E2) ∞ e e.source)
    (he_symm_smooth : ContMDiffOn 𝓘(ℝ, E2) IP ∞ e.symm e.target)
    {c : E2} {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (hball_sub : Metric.ball c R ⊆ e.target) :
    ∃ S' : CompactSmoothSubsurface Y ∞,
      S'.carrier ⊆ (S.carrier ∪ e.symm '' Metric.ball c R) \ (e.symm '' Metric.closedBall c ρ) ∧
      S'.twiceEulerDefect = S.twiceEulerDefect := by
  classical
  have hR_pos : 0 < R := hρ.trans hR
  have hc_tgt : c ∈ e.target := hball_sub (Metric.mem_ball_self hR_pos)
  let R_mid : ℝ := (ρ + R) / 2
  have hρ_lt_Rmid : ρ < R_mid := by dsimp [R_mid]; linarith
  have hRmid_lt_R : R_mid < R := by dsimp [R_mid]; linarith
  have hRmid_pos : 0 < R_mid := hρ.trans hρ_lt_Rmid
  -- Step 1: Produce `S₁` with `e.symm c ∉ S₁.carrier`, `S₁.carrier ⊆ S.carrier ∪ e.symm '' ball c R`,
  -- and `S₁.twiceEulerDefect = S.twiceEulerDefect`.
  have hS1_ex : ∃ S₁ : CompactSmoothSubsurface Y ∞,
      e.symm c ∉ S₁.carrier ∧
      S₁.carrier ⊆ S.carrier ∪ e.symm '' Metric.ball c R ∧
      S₁.twiceEulerDefect = S.twiceEulerDefect := by
    let U_R : Set Y := e.symm '' Metric.ball c R
    have hU_R_open : IsOpen U_R := by
      have heq : U_R = e.source ∩ e ⁻¹' Metric.ball c R := by
        ext y; constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨e.map_target (hball_sub hv), by
            change e (e.symm v) ∈ Metric.ball c R; rwa [e.right_inv (hball_sub hv)]⟩
        · rintro ⟨hy1, hy2⟩
          exact ⟨e y, hy2, e.left_inv hy1⟩
      rw [heq]
      exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    by_cases hsub_S : U_R ⊆ S.carrier
    · -- Case A: `U_R ⊆ S.carrier`, so by invariance of domain `U_R ⊆ S.carrier \ S.ambientBoundary`.
      have hdisj : Disjoint U_R S.ambientBoundary :=
        disjoint_ambientBoundary_of_isOpen_subset S hU_R_open hsub_S
      have hc_int : e.symm c ∈ S.carrier \ S.ambientBoundary := by
        have hcU : e.symm c ∈ U_R := ⟨c, Metric.mem_ball_self hR_pos, rfl⟩
        exact ⟨hsub_S hcU, Set.disjoint_left.mp hdisj hcU⟩
      obtain ⟨S₁, hS₁_sub, _, hS₁_def⟩ :=
        exists_subsurface_excising_interior_point S (e.symm c) hc_int ∅ (by simp)
      refine ⟨S₁, fun hm ↦ (hS₁_sub hm).2 rfl,
        (hS₁_sub.trans sdiff_subset).trans subset_union_left, hS₁_def.symm⟩
    · -- Case B: `∃ p ∈ Metric.ball c R, e.symm p ∉ S.carrier`.
      obtain ⟨y₀, hy₀U, hy₀_notS⟩ := Set.not_subset.mp hsub_S
      obtain ⟨p, hp_ball, rfl⟩ := hy₀U
      let R_p : ℝ := (max (dist p c) R_mid + R) / 2
      have hRp_lt : R_p < R := by
        dsimp [R_p]
        have hp_lt : dist p c < R := Metric.mem_ball.mp hp_ball
        linarith [max_lt hp_lt hRmid_lt_R]
      have hRp_pos : 0 < R_p := by
        dsimp [R_p]; linarith [le_max_right (dist p c) R_mid]
      have hp_in_Rp : p ∈ Metric.ball c R_p := by
        rw [Metric.mem_ball]; dsimp [R_p]
        have hp_lt : dist p c < R := Metric.mem_ball.mp hp_ball
        linarith [le_max_left (dist p c) R_mid, max_lt hp_lt hRmid_lt_R]
      obtain ⟨f, hf_smooth, hf_p, hf_id, hf_ball⟩ :=
        exists_diffeo_ball_move_point_to_center c p hRp_pos hp_in_Rp
      -- Glue `e.symm ∘ f ∘ e` on `U_R` with `id` outside `e.symm '' closedBall c R_p`.
      let U_out : Set Y := (e.symm '' Metric.closedBall c R_p)ᶜ
      have hU_out_open : IsOpen U_out :=
        ((isCompact_closedBall c R_p).image_of_continuousOn
          (e.continuousOn_symm.mono ((Metric.closedBall_subset_ball hRp_lt).trans hball_sub))).isClosed.isOpen_compl
      have hcov : (univ : Set Y) = U_R ∪ U_out := by
        ext y; simp only [mem_univ, true_iff, mem_union]
        by_cases hm : y ∈ e.symm '' Metric.closedBall c R_p
        · obtain ⟨v, hv, rfl⟩ := hm
          exact Or.inl ⟨v, Metric.closedBall_subset_ball hRp_lt hv, rfl⟩
        · exact Or.inr hm
      let Ψ : Y → Y := fun y ↦ if y ∈ U_R then e.symm (f (e y)) else y
      have hΨ_in : ∀ y ∈ U_R, Ψ y = e.symm (f (e y)) := fun y hy ↦ by simp [Ψ, hy]
      have hΨ_out : ∀ y ∈ U_out, Ψ y = y := by
        intro y hy
        by_cases hin : y ∈ U_R
        · rw [hΨ_in y hin]
          obtain ⟨v, hvb, rfl⟩ := hin
          have hge : R_p ≤ ‖v - c‖ := by
            by_contra hlt; push Not at hlt
            exact hy ⟨v, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le), rfl⟩
          rw [e.right_inv (hball_sub hvb), hf_id v hge]
        · simp [Ψ, hin]
      have hΨ_maps : ∀ y ∈ U_R, f (e y) ∈ Metric.ball c R := by
        rintro _ ⟨v, hvb, rfl⟩
        rw [e.right_inv (hball_sub hvb)]
        by_cases hge : R_p ≤ ‖v - c‖
        · rwa [hf_id v hge]
        · push Not at hge
          exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (hf_ball v hge).trans hRp_lt)
      have hΨ_smooth : ContMDiffOn IP IP ∞ Ψ univ := by
        intro y _
        have hy : y ∈ U_R ∪ U_out := hcov ▸ mem_univ y
        rcases hy with hin | hout
        · have hhe : Ψ =ᶠ[𝓝 y] fun z ↦ e.symm (f (e z)) := by
            filter_upwards [hU_R_open.mem_nhds hin] with z hz; exact hΨ_in z hz
          obtain ⟨v, hvb, rfl⟩ := hin
          have h1 : ContMDiffAt IP 𝓘(ℝ, E2) ∞ e (e.symm v) :=
            he_smooth.contMDiffAt (e.open_source.mem_nhds (e.map_target (hball_sub hvb)))
          have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f (e (e.symm v)) :=
            hf_smooth.contDiffAt.contMDiffAt
          have h3 : ContMDiffAt 𝓘(ℝ, E2) IP ∞ e.symm (f (e (e.symm v))) :=
            he_symm_smooth.contMDiffAt
              (e.open_target.mem_nhds (hball_sub (hΨ_maps (e.symm v) ⟨v, hvb, rfl⟩)))
          exact ((h3.comp (e.symm v) (h2.comp (e.symm v) h1)).congr_of_eventuallyEq hhe).contMDiffWithinAt
        · have hhe : Ψ =ᶠ[𝓝 y] id := by
            filter_upwards [hU_out_open.mem_nhds hout] with z hz; exact hΨ_out z hz
          exact (contMDiffAt_id.congr_of_eventuallyEq hhe).contMDiffWithinAt
      have hΨ_inj : InjOn Ψ univ := by
        intro y₁ _ y₂ _ hxy
        have hin_map : ∀ y ∈ U_R, Ψ y ∈ U_R := fun y hy ↦ ⟨f (e y), hΨ_maps y hy, (hΨ_in y hy).symm⟩
        by_cases h1 : y₁ ∈ U_R
        · by_cases h2 : y₂ ∈ U_R
          · rw [hΨ_in y₁ h1, hΨ_in y₂ h2] at hxy
            obtain ⟨v₁, hv₁, rfl⟩ := h1
            obtain ⟨v₂, hv₂, rfl⟩ := h2
            rw [e.right_inv (hball_sub hv₁), e.right_inv (hball_sub hv₂)] at hxy
            have hfv₁ : f v₁ ∈ e.target := by
              have hm := hΨ_maps (e.symm v₁) ⟨v₁, hv₁, rfl⟩
              rw [e.right_inv (hball_sub hv₁)] at hm; exact hball_sub hm
            have hfv₂ : f v₂ ∈ e.target := by
              have hm := hΨ_maps (e.symm v₂) ⟨v₂, hv₂, rfl⟩
              rw [e.right_inv (hball_sub hv₂)] at hm; exact hball_sub hm
            have hfeq : f v₁ = f v₂ := by
              have := congrArg e hxy; rwa [e.right_inv hfv₁, e.right_inv hfv₂] at this
            rw [f.injective hfeq]
          · have h2out : y₂ ∈ U_out := (hcov ▸ mem_univ y₂).resolve_left h2
            rw [hΨ_out y₂ h2out] at hxy
            exact (h2 (hxy ▸ hin_map y₁ h1)).elim
        · have h1out : y₁ ∈ U_out := (hcov ▸ mem_univ y₁).resolve_left h1
          rw [hΨ_out y₁ h1out] at hxy
          by_cases h2 : y₂ ∈ U_R
          · exact (h1 (hxy.symm ▸ hin_map y₂ h2)).elim
          · have h2out : y₂ ∈ U_out := (hcov ▸ mem_univ y₂).resolve_left h2
            rwa [hΨ_out y₂ h2out] at hxy
      have hΨ_loc : ∀ y ∈ (univ : Set Y), ∃ e_y : OpenPartialHomeomorph Y Y,
          y ∈ e_y.source ∧ e_y.source ⊆ univ ∧ EqOn e_y Ψ e_y.source := by
        intro y _
        rcases (hcov ▸ mem_univ y : y ∈ U_R ∪ U_out) with hin | hout
        · let e_loc : OpenPartialHomeomorph Y Y :=
            (e.restrOpen (e.source ∩ e ⁻¹' Metric.ball c R)
              (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)).trans
              (f.toOpenPartialHomeomorph.trans e.symm)
          refine ⟨e_loc, ?_, subset_univ _, ?_⟩
          · obtain ⟨v, hvb, rfl⟩ := hin
            have hsrc := e.map_target (hball_sub hvb)
            have hge := e.right_inv (hball_sub hvb)
            refine ⟨⟨hsrc, hsrc, ?_⟩, trivial, ?_⟩
            · change e (e.symm v) ∈ Metric.ball c R; rwa [hge]
            · change f (e (e.symm v)) ∈ e.target
              exact hball_sub (hΨ_maps (e.symm v) ⟨v, hvb, rfl⟩)
          · intro z hz
            have hz_in : z ∈ U_R := ⟨e z, hz.1.2.2, e.left_inv hz.1.1⟩
            exact (hΨ_in z hz_in).symm
        · refine ⟨(OpenPartialHomeomorph.refl Y).restrOpen U_out hU_out_open,
            ⟨trivial, hout⟩, subset_univ _, fun z hz ↦ (hΨ_out z hz.2).symm⟩
      by_cases hne : S.carrier.Nonempty
      · obtain ⟨e_glob, he_src, he_eq, he_glob_smooth⟩ :=
          exists_smooth_openPartialHomeomorph_of_local_diffeo isOpen_univ
            (hne.mono (subset_univ _)) hΨ_smooth hΨ_inj hΨ_loc
        obtain ⟨S₁, hS₁_car, hS₁_def⟩ :=
          exists_subsurface_of_smooth_openPartialHomeomorph e_glob he_glob_smooth S
            (he_src.symm ▸ subset_univ _)
        refine ⟨S₁, ?_, ?_, hS₁_def.symm⟩
        · intro hc_mem
          rw [hS₁_car] at hc_mem
          obtain ⟨y, hyS, hy_eq⟩ := hc_mem
          have h1 : Ψ y = e.symm c := by rw [← he_eq (mem_univ y)]; exact hy_eq
          have h2 : Ψ (e.symm p) = e.symm c := by
            rw [hΨ_in (e.symm p) ⟨p, hp_ball, rfl⟩, e.right_inv (hball_sub hp_ball), hf_p]
          have hy_p : y = e.symm p := hΨ_inj (mem_univ y) (mem_univ (e.symm p)) (h1.trans h2.symm)
          exact hy₀_notS (hy_p ▸ hyS)
        · rintro z hz
          rw [hS₁_car] at hz
          obtain ⟨y, hyS, rfl⟩ := hz
          rw [he_eq (mem_univ y)]
          by_cases hin : y ∈ U_R
          · exact Or.inr ⟨f (e y), hΨ_maps y hin, (hΨ_in y hin).symm⟩
          · have hout : y ∈ U_out := (hcov ▸ mem_univ y).resolve_left hin
            rw [hΨ_out y hout]; exact Or.inl hyS
      · rw [not_nonempty_iff_eq_empty] at hne
        exact ⟨S, by rw [hne]; exact Set.notMem_empty _, by rw [hne]; exact empty_subset _, rfl⟩
  -- Step 2: Now `e.symm c ∉ S₁.carrier`; apply any-`R` radial expansion centered at `c`!
  obtain ⟨S₁, hc_not_S₁, hS₁_sub, hS₁_def⟩ := hS1_ex
  have hnhd_c : ∀ᶠ v in 𝓝 c, v ∈ Metric.ball c R ∧ e.symm v ∉ S₁.carrier := by
    have hcont : ContinuousAt e.symm c :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hc_tgt)
    exact Filter.inter_mem (Metric.ball_mem_nhds c hR_pos)
      (hcont.preimage_mem_nhds (S₁.isCompact_carrier.isClosed.isOpen_compl.mem_nhds hc_not_S₁))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.eventually_nhds_iff.mp hnhd_c
  let r₀ : ℝ := min (ρ / 2) (δ₀ / 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt_ρ : r₀ < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hS₁_ge : ∀ y ∈ S₁.carrier, y ∈ e.source → r₀ ≤ ‖e y - c‖ := by
    intro y hyS₁ hysrc
    by_contra hlt; push Not at hlt
    have hdist : dist (e y) c < δ₀ := by
      rw [dist_eq_norm]; exact hlt.trans_le ((min_le_right _ _).trans (by linarith))
    have hnot := (hδ₀_sub hdist).2
    rw [e.left_inv hysrc] at hnot
    exact hnot hyS₁
  obtain ⟨g, hg_src, hg_smooth, hg_id, hg_push, hg_ball, hg_ne⟩ :=
    exists_radial_expansion_openPartialHomeomorph_anyR c hr₀_pos hr₀_lt_ρ hρ_lt_Rmid
  -- Glue `e.symm ∘ g ∘ e` on `e.symm '' (ball c R \ {c})` with `id` outside `e.symm '' closedBall c R_mid`.
  let U_in : Set Y := e.symm '' (Metric.ball c R \ {c})
  let U_out : Set Y := (e.symm '' Metric.closedBall c R_mid)ᶜ
  let V_open : Set Y := {e.symm c}ᶜ
  have hU_in_open : IsOpen U_in := by
    have heq : U_in = e.source ∩ e ⁻¹' (Metric.ball c R \ {c}) := by
      ext y; constructor
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
        exact ⟨e.map_target (hball_sub hv1), by
          change e (e.symm v) ∈ Metric.ball c R \ {c}
          rw [e.right_inv (hball_sub hv1)]; exact ⟨hv1, hv2⟩⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨e y, hy2, e.left_inv hy1⟩
    rw [heq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source
      (Metric.isOpen_ball.sdiff isClosed_singleton)
  have hU_out_open : IsOpen U_out :=
    ((isCompact_closedBall c R_mid).image_of_continuousOn
      (e.continuousOn_symm.mono ((Metric.closedBall_subset_ball hRmid_lt_R).trans hball_sub))).isClosed.isOpen_compl
  have hU_in_sub_V : U_in ⊆ V_open := by
    rintro _ ⟨v, ⟨hv1, hvne⟩, rfl⟩ heq
    exact hvne (by
      have := congrArg e heq
      rwa [e.right_inv (hball_sub hv1), e.right_inv hc_tgt] at this)
  have hcov : V_open = U_in ∪ U_out := by
    ext y; constructor
    · intro hyp
      by_cases hm : y ∈ e.symm '' Metric.closedBall c R_mid
      · obtain ⟨v, hv, rfl⟩ := hm
        have hvb : v ∈ Metric.ball c R := Metric.closedBall_subset_ball hRmid_lt_R hv
        exact Or.inl ⟨v, ⟨hvb, fun heq ↦ hyp (by rw [show v = c from heq]; rfl)⟩, rfl⟩
      · exact Or.inr hm
    · rintro (hi | ho)
      · exact hU_in_sub_V hi
      · intro heq; subst heq
        exact ho ⟨c, Metric.mem_closedBall_self hRmid_pos.le, rfl⟩
  let Φ : Y → Y := fun y ↦ if y ∈ U_in then e.symm (g (e y)) else y
  have hΦ_in : ∀ y ∈ U_in, Φ y = e.symm (g (e y)) := fun y hy ↦ by simp [Φ, hy]
  have hΦ_out : ∀ y ∈ U_out, Φ y = y := by
    intro y hy
    by_cases hin : y ∈ U_in
    · rw [hΦ_in y hin]
      obtain ⟨v, ⟨hvb, _⟩, rfl⟩ := hin
      have hge : R_mid ≤ ‖v - c‖ := by
        by_contra hlt; push Not at hlt
        exact hy ⟨v, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le), rfl⟩
      rw [e.right_inv (hball_sub hvb), hg_id v hge]
    · simp [Φ, hin]
  have hΦ_maps : ∀ y ∈ U_in, g (e y) ∈ Metric.ball c R \ {c} := by
    rintro _ ⟨v, ⟨hvb, hvne⟩, rfl⟩
    rw [e.right_inv (hball_sub hvb)]
    have hlt : ‖v - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hvb
    refine ⟨?_, hg_ne v hvne⟩
    by_cases hRle : R_mid ≤ ‖v - c‖
    · rwa [hg_id v hRle]
    · push Not at hRle
      exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (hg_ball v hvne hRle).trans hRmid_lt_R)
  have hΦ_smooth : ContMDiffOn IP IP ∞ Φ V_open := by
    intro y hy
    rw [hcov] at hy
    rcases hy with hin | hout
    · have hhe : Φ =ᶠ[𝓝 y] fun z ↦ e.symm (g (e z)) := by
        filter_upwards [hU_in_open.mem_nhds hin] with z hz; exact hΦ_in z hz
      obtain ⟨v, ⟨hvb, hvne⟩, rfl⟩ := hin
      have hsrc := e.map_target (hball_sub hvb)
      have hge := e.right_inv (hball_sub hvb)
      have hgv_tgt : g (e (e.symm v)) ∈ e.target :=
        hball_sub (hΦ_maps (e.symm v) ⟨v, ⟨hvb, hvne⟩, rfl⟩).1
      have h1 : ContMDiffAt IP 𝓘(ℝ, E2) ∞ e (e.symm v) :=
        he_smooth.contMDiffAt (e.open_source.mem_nhds hsrc)
      have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g (e (e.symm v)) :=
        (hg_smooth.contDiffAt (g.open_source.mem_nhds (by rw [hg_src, hge]; exact hvne))).contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℝ, E2) IP ∞ e.symm (g (e (e.symm v))) :=
        he_symm_smooth.contMDiffAt (e.open_target.mem_nhds hgv_tgt)
      exact ((h3.comp (e.symm v) (h2.comp (e.symm v) h1)).congr_of_eventuallyEq hhe).contMDiffWithinAt
    · have hhe : Φ =ᶠ[𝓝 y] id := by
        filter_upwards [hU_out_open.mem_nhds hout] with z hz; exact hΦ_out z hz
      exact (contMDiffAt_id.congr_of_eventuallyEq hhe).contMDiffWithinAt
  have hΦ_inj : InjOn Φ V_open := by
    intro y₁ hy₁ y₂ hy₂ hxy
    have h₁_in : ∀ y ∈ U_in, Φ y ∈ U_in := fun y hy ↦ ⟨g (e y), hΦ_maps y hy, (hΦ_in y hy).symm⟩
    by_cases h1 : y₁ ∈ U_in
    · by_cases h2 : y₂ ∈ U_in
      · rw [hΦ_in y₁ h1, hΦ_in y₂ h2] at hxy
        obtain ⟨v₁, ⟨hv₁b, hv₁ne⟩, rfl⟩ := h1
        obtain ⟨v₂, ⟨hv₂b, hv₂ne⟩, rfl⟩ := h2
        rw [e.right_inv (hball_sub hv₁b), e.right_inv (hball_sub hv₂b)] at hxy
        have hgv₁ : g v₁ ∈ e.target := by
          have hm := hΦ_maps (e.symm v₁) ⟨v₁, ⟨hv₁b, hv₁ne⟩, rfl⟩
          rw [e.right_inv (hball_sub hv₁b)] at hm; exact hball_sub hm.1
        have hgv₂ : g v₂ ∈ e.target := by
          have hm := hΦ_maps (e.symm v₂) ⟨v₂, ⟨hv₂b, hv₂ne⟩, rfl⟩
          rw [e.right_inv (hball_sub hv₂b)] at hm; exact hball_sub hm.1
        have hg_eq : g v₁ = g v₂ := by
          have := congrArg e hxy; rwa [e.right_inv hgv₁, e.right_inv hgv₂] at this
        rw [g.injOn (by rw [hg_src]; exact hv₁ne) (by rw [hg_src]; exact hv₂ne) hg_eq]
      · have h2out : y₂ ∈ U_out := (hcov ▸ hy₂).resolve_left h2
        rw [hΦ_out y₂ h2out] at hxy
        exact (h2 (hxy ▸ h₁_in y₁ h1)).elim
    · have h1out : y₁ ∈ U_out := (hcov ▸ hy₁).resolve_left h1
      rw [hΦ_out y₁ h1out] at hxy
      by_cases h2 : y₂ ∈ U_in
      · exact (h1 (hxy.symm ▸ h₁_in y₂ h2)).elim
      · have h2out : y₂ ∈ U_out := (hcov ▸ hy₂).resolve_left h2
        rwa [hΦ_out y₂ h2out] at hxy
  have hΦ_loc : ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph Y Y,
      y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source := by
    intro y hy
    rw [hcov] at hy
    rcases hy with hin | hout
    · let e_loc : OpenPartialHomeomorph Y Y :=
        (e.restrOpen (e.source ∩ e ⁻¹' (Metric.ball c R \ {c}))
          (e.continuousOn.isOpen_inter_preimage e.open_source
            (Metric.isOpen_ball.sdiff isClosed_singleton))).trans
          (g.trans e.symm)
      refine ⟨e_loc, ?_, ?_, ?_⟩
      · obtain ⟨v, ⟨hvb, hvne⟩, rfl⟩ := hin
        have hsrc := e.map_target (hball_sub hvb)
        have hge := e.right_inv (hball_sub hvb)
        refine ⟨⟨hsrc, hsrc, ?_⟩, ?_, ?_⟩
        · change e (e.symm v) ∈ Metric.ball c R \ {c}; rw [hge]; exact ⟨hvb, hvne⟩
        · change e (e.symm v) ∈ g.source; rw [hge, hg_src]; exact hvne
        · change g (e (e.symm v)) ∈ e.target
          exact hball_sub (hΦ_maps (e.symm v) ⟨v, ⟨hvb, hvne⟩, rfl⟩).1
      · intro z hz
        exact hU_in_sub_V ⟨e z, hz.1.2.2, e.left_inv hz.1.1⟩
      · intro z hz
        exact (hΦ_in z ⟨e z, hz.1.2.2, e.left_inv hz.1.1⟩).symm
    · refine ⟨(OpenPartialHomeomorph.refl Y).restrOpen (V_open ∩ U_out)
        (isOpen_compl_singleton.inter hU_out_open),
        ⟨trivial, (hcov ▸ Or.inr hout), hout⟩, fun z hz ↦ hz.2.1,
        fun z hz ↦ (hΦ_out z hz.2.2).symm⟩
  have hS₁_sub_V : S₁.carrier ⊆ V_open := fun y hy heq ↦ hc_not_S₁ (heq ▸ hy)
  by_cases hne : S₁.carrier.Nonempty
  · obtain ⟨e_glob, he_src, he_eq, he_glob_smooth⟩ :=
      exists_smooth_openPartialHomeomorph_of_local_diffeo isOpen_compl_singleton
        (hne.mono hS₁_sub_V) hΦ_smooth hΦ_inj hΦ_loc
    obtain ⟨S', hS'_car, hS'_def⟩ :=
      exists_subsurface_of_smooth_openPartialHomeomorph e_glob he_glob_smooth S₁
        (he_src.symm ▸ hS₁_sub_V)
    refine ⟨S', ?_, hS'_def.symm.trans hS₁_def⟩
    intro z hz
    rw [hS'_car] at hz
    obtain ⟨y, hyS₁, rfl⟩ := hz
    rw [he_eq (hS₁_sub_V hyS₁)]
    by_cases hin : y ∈ U_in
    · rw [hΦ_in y hin]
      have hgy_in : g (e y) ∈ Metric.ball c R \ {c} := hΦ_maps y hin
      refine ⟨Or.inr ⟨g (e y), hgy_in.1, rfl⟩, ?_⟩
      rintro ⟨w, hw, hwe⟩
      have hge : g (e y) = w := by
        have := congrArg e hwe.symm
        rwa [e.right_inv (hball_sub hgy_in.1),
          e.right_inv (hball_sub (Metric.closedBall_subset_ball hR hw))] at this
      have hsrc : y ∈ e.source := by
        obtain ⟨v, ⟨hvb, _⟩, rfl⟩ := hin; exact e.map_target (hball_sub hvb)
      have hgt : ρ < ‖g (e y) - c‖ := hg_push (e y) (hS₁_ge y hyS₁ hsrc)
      have hle : ‖w - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      rw [hge] at hgt; linarith
    · have hout : y ∈ U_out := (hcov ▸ hS₁_sub_V hyS₁).resolve_left hin
      rw [hΦ_out y hout]
      refine ⟨hS₁_sub hyS₁, ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact hout ⟨w, Metric.closedBall_subset_closedBall hρ_lt_Rmid.le hw, rfl⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨S₁, by rw [hne]; exact empty_subset _, hS₁_def⟩

/-- **Unconditional excision of a finite pairwise-disjoint list of chart closed balls inside an
open set `W_open`** (zero `hBdry_lip` required!):
if `l` is pairwise disjoint, every `b ∈ l` has `0 < b.2.2`, `Metric.closedBall b.2.1 b.2.2 ⊆ (e b.1).target`,
and `(e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆ W_open`, then any `S : CompactSmoothSubsurface Y ∞`
with `S.carrier ⊆ W_open` can be deformed/punctured inside `W_open` to `S_p` avoiding all balls in `l`
(and staying disjoint from any extra closed set `F_avoid` disjoint from `S.carrier` and from all balls in `l`)
while preserving `S_p.twiceEulerDefect = S.twiceEulerDefect`. -/
private theorem exists_subsurface_excising_pairwise_disjoint_list
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    {W_open : Set Y} (hW_open : IsOpen W_open) :
    ∀ (l : List (Fin m × E2 × ℝ)) (F_avoid : Set Y) (S : CompactSmoothSubsurface Y ∞),
      IsClosed F_avoid →
      S.carrier ⊆ W_open →
      Disjoint S.carrier F_avoid →
      (∀ b ∈ l, 0 < b.2.2 ∧
        Metric.closedBall b.2.1 b.2.2 ⊆ (e b.1).target ∧
        (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆ W_open ∧
        Disjoint ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) F_avoid) →
      l.Pairwise (fun a b ↦ Disjoint
        ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2)
        ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) →
      ∃ S_p : CompactSmoothSubsurface Y ∞,
        S_p.carrier ⊆ W_open ∧
        Disjoint S_p.carrier F_avoid ∧
        (∀ b ∈ l, Disjoint S_p.carrier ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) ∧
        S_p.twiceEulerDefect = S.twiceEulerDefect
  | [], F_avoid, S, _, hSW, hSF, _, _ =>
      ⟨S, hSW, hSF, fun _ hb ↦ by simp at hb, rfl⟩
  | (j, c, ρ) :: rest, F_avoid, S, hF_closed, hSW, hSF, hvalid, hpw => by
      have hhead := hvalid (j, c, ρ) List.mem_cons_self
      obtain ⟨hdisj_head, hpw_rest⟩ := List.pairwise_cons.mp hpw
      let B_head : Set Y := (e j).symm '' Metric.closedBall c ρ
      let B_rest : Set Y := ⋃ b ∈ rest, (e b.1).symm '' Metric.closedBall b.2.1 b.2.2
      have hB_head_comp : IsCompact B_head :=
        (isCompact_closedBall c ρ).image_of_continuousOn
          ((e j).continuousOn_symm.mono hhead.2.1)
      have hB_rest_closed : IsClosed B_rest := by
        refine Set.Finite.isClosed_biUnion (List.finite_toSet rest) fun b hb ↦ ?_
        have hbv := hvalid b (List.mem_cons_of_mem _ hb)
        exact ((isCompact_closedBall b.2.1 b.2.2).image_of_continuousOn
          ((e b.1).continuousOn_symm.mono hbv.2.1)).isClosed
      -- Open set `O_head := W_open ∩ F_avoidᶜ ∩ B_restᶜ` contains `B_head`.
      let O_head : Set Y := W_open ∩ F_avoidᶜ ∩ B_restᶜ
      have hO_open : IsOpen O_head :=
        (hW_open.inter hF_closed.isOpen_compl).inter hB_rest_closed.isOpen_compl
      have hB_sub_O : B_head ⊆ O_head := by
        intro y hy
        refine ⟨⟨hhead.2.2.1 hy, Set.disjoint_left.mp hhead.2.2.2 hy⟩, ?_⟩
        intro hy_rest
        simp only [B_rest, mem_iUnion] at hy_rest
        obtain ⟨b, hb, hyb⟩ := hy_rest
        exact Set.disjoint_left.mp (hdisj_head b hb) hy hyb
      -- Pull `O_head` back to `(e j).target` to get `δ_sep > 0` with `Metric.ball c (ρ + δ_sep) ⊆ ...`.
      let O_E2 : Set E2 := (e j).target ∩ (e j).symm ⁻¹' O_head
      have hO_E2_open : IsOpen O_E2 :=
        (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target hO_open
      have hcb_sub_O : Metric.closedBall c ρ ⊆ O_E2 := fun v hv ↦
        ⟨hhead.2.1 hv, hB_sub_O ⟨v, hv, rfl⟩⟩
      obtain ⟨δ_sep, hδ_pos, hδ_sub⟩ :=
        (isCompact_closedBall c ρ).exists_thickening_subset_open hO_E2_open hcb_sub_O
      let R : ℝ := ρ + δ_sep
      have hρ_lt_R : ρ < R := by dsimp [R]; linarith
      have hball_sub_O : Metric.ball c R ⊆ O_E2 := by
        intro v hv
        refine hδ_sub (Metric.mem_thickening_iff.mpr ?_)
        by_cases hvc : dist v c ≤ ρ
        · exact ⟨v, Metric.mem_closedBall.mpr hvc, by simpa using hδ_pos⟩
        · push Not at hvc
          have hv_ne : v ≠ c := fun h ↦ by subst h; simp at hvc; linarith [hhead.1]
          have hnv : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)
          let w : E2 := c + (ρ / ‖v - c‖) • (v - c)
          refine ⟨w, ?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_eq_norm]
            dsimp [w]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg hhead.1.le hnv.le), div_mul_cancel₀ _ hnv.ne']
          · rw [dist_eq_norm]
            have hvw : v - w = (1 - ρ / ‖v - c‖) • (v - c) := by
              dsimp [w]; rw [sub_smul, one_smul]; abel
            rw [hvw, norm_smul, Real.norm_eq_abs]
            have hle1 : ρ / ‖v - c‖ ≤ 1 := by
              rw [div_le_one hnv]; rw [dist_eq_norm] at hvc; exact hvc.le
            rw [abs_of_nonneg (by linarith)]
            have hmul : (1 - ρ / ‖v - c‖) * ‖v - c‖ = ‖v - c‖ - ρ := by
              field_simp [hnv.ne']
            rw [hmul]
            have hvR : ‖v - c‖ < ρ + δ_sep := by simpa [Metric.mem_ball, dist_eq_norm, R] using hv
            linarith
      have hball_tgt : Metric.ball c R ⊆ (e j).target := fun v hv ↦ (hball_sub_O hv).1
      have hU_sub_O : (e j).symm '' Metric.ball c R ⊆ O_head := by
        rintro _ ⟨v, hv, rfl⟩; exact (hball_sub_O hv).2
      -- Excise `B_head` inside `(e j).symm '' Metric.ball c R`.
      obtain ⟨S₁, hS₁_sub, hS₁_def⟩ :=
        exists_subsurface_excising_single_ball_in_open S (e j) (he_smooth j) (he_symm_smooth j)
          hhead.1 hρ_lt_R hball_tgt
      -- Check `S₁` stays in `W_open` and is disjoint from `F_avoid ∪ B_head`.
      have hS₁_W : S₁.carrier ⊆ W_open := fun y hy ↦ by
        rcases (hS₁_sub hy).1 with hyS | hyU
        · exact hSW hyS
        · exact (hU_sub_O hyU).1.1
      have hS₁_disj : Disjoint S₁.carrier (F_avoid ∪ B_head) := by
        rw [Set.disjoint_left]
        intro y hyS₁ hyFB
        rcases hyFB with hyF | hyB
        · rcases (hS₁_sub hyS₁).1 with hyS | hyU
          · exact Set.disjoint_left.mp hSF hyS hyF
          · exact (hU_sub_O hyU).1.2 hyF
        · exact (hS₁_sub hyS₁).2 hyB
      have hrest_valid : ∀ b ∈ rest, 0 < b.2.2 ∧
          Metric.closedBall b.2.1 b.2.2 ⊆ (e b.1).target ∧
          (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆ W_open ∧
          Disjoint ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) (F_avoid ∪ B_head) := by
        intro b hb
        have hbv := hvalid b (List.mem_cons_of_mem _ hb)
        refine ⟨hbv.1, hbv.2.1, hbv.2.2.1, Set.disjoint_union_right.mpr ⟨hbv.2.2.2, (hdisj_head b hb).symm⟩⟩
      obtain ⟨S_p, hSp_W, hSp_FB, hSp_rest, hSp_def⟩ :=
        exists_subsurface_excising_pairwise_disjoint_list e he_smooth he_symm_smooth hW_open
          rest (F_avoid ∪ B_head) S₁ (hF_closed.union hB_head_comp.isClosed)
          hS₁_W hS₁_disj hrest_valid hpw_rest
      refine ⟨S_p, hSp_W, hSp_FB.mono_right subset_union_left, ?_, hSp_def.trans hS₁_def⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbr
      · exact hSp_FB.mono_right subset_union_right
      · exact hSp_rest b hbr

open Classical in
set_option maxHeartbeats 1600000 in
/-- **Unconditional multi-chart local-window excision** (zero `hBdry_lip` required!):
given a finite ambient chart cover `(e, K)` of a smooth surface `Y`, yields a merge constant
`L ≥ 2` depending solely on `(e, K)` such that for ANY `S_good : CompactSmoothSubsurface Y ∞`
inside an open set `W_pre ⊆ Y`, there exists `R_max > 0` so that for ANY `R_win ∈ Ioc 0 R_max`,
ANY `η ∈ Ioc 0 (R_win / (1000 * L ^ (m + 1)))`, and ANY finite list `balls` whose local-window
radius sum is `< η`, there exists `S_p : CompactSmoothSubsurface Y ∞` with `S_p.carrier ⊆ W_pre`,
avoiding every ball in `balls`, and `S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect`. -/
public theorem exists_subsurface_avoiding_locally_tiny_seam_balls_uncond
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2)
    (hK_comp : ∀ j, IsCompact (K j))
    (hK_sub : ∀ j, K j ⊆ (e j).target) :
    ∃ L : ℝ, 2 ≤ L ∧
      ∀ (S_good : CompactSmoothSubsurface Y ∞)
        {W_pre : Set Y}, IsOpen W_pre → S_good.carrier ⊆ W_pre →
        ∃ R_max : ℝ, 0 < R_max ∧
          ∀ (R_win η : ℝ), 0 < R_win → R_win ≤ R_max →
            0 < η → η ≤ R_win / (1000 * L ^ (m + 1)) →
            ∀ (balls : List (Fin m × E2 × ℝ)),
              (∀ b ∈ balls, 0 ≤ b.2.2 ∧ Metric.closedBall b.2.1 b.2.2 ⊆ K b.1) →
              (∀ (j : Fin m) (w : E2), w ∈ K j →
                (∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦
                  (((e balls[i].1).symm '' Metric.closedBall balls[i].2.1 balls[i].2.2) ∩
                    ((e j).symm '' Metric.closedBall w R_win)).Nonempty),
                  balls[i].2.2) < η) →
              ∃ S_p : CompactSmoothSubsurface Y ∞,
                S_p.carrier ⊆ W_pre ∧
                (∀ b ∈ balls, Disjoint S_p.carrier ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) ∧
                S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect := by
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace Plane Y
  -- Step 1: Multi-chart merge constants `(R_max₀, L)` depending solely on `(e, K)`.
  obtain ⟨R_max₀, L, hRmax₀_pos, hL_ge2, hRmax₀_tgt, hmerge⟩ :=
    exists_pairwise_disjoint_locally_tiny_multiChart_closedBalls_cover e he_smooth he_symm_smooth
      K hK_comp hK_sub
  refine ⟨L, hL_ge2, fun S_good {W_pre} hW_pre_open hS_W ↦ ?_⟩
  -- Step 2: Two nested precompact open neighborhoods `S_good.carrier ⊆ W_1 ⊆ closure W_1 ⊆ W_2 ⊆ W_pre`.
  obtain ⟨W_2, hW2_open, hS_W2, hW2_cl_sub, _⟩ :=
    exists_open_between_and_isCompact_closure S_good.isCompact_carrier hW_pre_open hS_W
  obtain ⟨W_1, hW1_open, hS_W1, hW1_cl_sub, _⟩ :=
    exists_open_between_and_isCompact_closure S_good.isCompact_carrier hW2_open hS_W2
  -- Step 3: Padding radius `r_pad > 0` so any tiny ball meeting `closure W_1` stays inside `W_2`.
  have hr_pad_ex : ∃ r_pad > 0, ∀ j : Fin m,
      let A_j : Set E2 := Metric.cthickening R_max₀ (K j) ∩ (e j).symm ⁻¹' closure W_1
      Metric.cthickening r_pad A_j ⊆ (e j).target ∩ (e j).symm ⁻¹' W_2 := by
    have hper : ∀ j : Fin m, ∃ r > 0,
        let A_j : Set E2 := Metric.cthickening R_max₀ (K j) ∩ (e j).symm ⁻¹' closure W_1
        Metric.cthickening r A_j ⊆ (e j).target ∩ (e j).symm ⁻¹' W_2 := by
      intro j
      let K_p : Set E2 := Metric.cthickening R_max₀ (K j)
      have hKp_comp : IsCompact K_p := (hK_comp j).cthickening
      have hKp_tgt : K_p ⊆ (e j).target :=
        (Metric.cthickening_mono (by linarith) _).trans (hRmax₀_tgt j)
      let A_j : Set E2 := K_p ∩ (e j).symm ⁻¹' closure W_1
      have hAj_comp : IsCompact A_j := by
        have hcl : IsClosed ((e j).symm ⁻¹' closure W_1 ∩ K_p) := by
          have h1 : IsClosed (Subtype.val ⁻¹' ((e j).symm ⁻¹' closure W_1) : Set K_p) :=
            isClosed_closure.preimage
              (((e j).continuousOn_symm.mono hKp_tgt).comp_continuous continuous_subtype_val
                fun x ↦ x.2)
          have h2 : (e j).symm ⁻¹' closure W_1 ∩ K_p =
              Subtype.val '' (Subtype.val ⁻¹' ((e j).symm ⁻¹' closure W_1) : Set K_p) := by
            ext v; simp [and_comm]
          rw [h2]
          have : CompactSpace K_p := isCompact_iff_compactSpace.mp hKp_comp
          exact (h1.isCompact.image continuous_subtype_val).isClosed
        rw [inter_comm] at hcl
        exact hKp_comp.of_isClosed_subset hcl inter_subset_left
      have hO_open : IsOpen ((e j).target ∩ (e j).symm ⁻¹' W_2) :=
        (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target hW2_open
      have hAj_sub : A_j ⊆ (e j).target ∩ (e j).symm ⁻¹' W_2 := fun v hv ↦
        ⟨hKp_tgt hv.1, hW1_cl_sub hv.2⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := hAj_comp.exists_thickening_subset_open hO_open hAj_sub
      exact ⟨δ / 2, half_pos hδ,
        (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hδ_sub⟩
    choose r_j hr_j hsub_j using hper
    by_cases hm : m = 0
    · subst hm; exact ⟨1, one_pos, fun j ↦ Fin.elim0 j⟩
    · have _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let S_r := Finset.univ.image r_j
      let r_min := S_r.min' (Finset.univ_nonempty.image _)
      have hr_pos : 0 < r_min := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem S_r _)
        dsimp [r_min]; rw [← hj]; exact hr_j j
      refine ⟨r_min, hr_pos, fun j ↦ ?_⟩
      exact (Metric.cthickening_mono
        (Finset.min'_le S_r (r_j j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))) _).trans
        (hsub_j j)
  obtain ⟨r_pad, hr_pad_pos, hr_pad_sub⟩ := hr_pad_ex
  let R_max : ℝ := min R_max₀ (r_pad / 4)
  have hRmax_pos : 0 < R_max := lt_min hRmax₀_pos (by positivity)
  refine ⟨R_max, hRmax_pos, ?_⟩
  intro R_win η hRwin_pos hRwin_le hη_pos hη_le balls hballs_v hballs_sum
  have hRwin_le0 : R_win ≤ R_max₀ := hRwin_le.trans (min_le_left _ _)
  -- Step 4: Filter `balls` to those meeting `W_2`, then merge them into a pairwise-disjoint list `l'`.
  let balls₂ : List (Fin m × E2 × ℝ) :=
    balls.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ W_2).Nonempty))
  have hballs₂_sub : ∀ b ∈ balls₂, b ∈ balls := fun b hb ↦ (List.mem_filter.mp hb).1
  have hballs₂_v : ∀ b ∈ balls₂, 0 ≤ b.2.2 ∧ Metric.closedBall b.2.1 b.2.2 ⊆ K b.1 :=
    fun b hb ↦ hballs_v b (hballs₂_sub b hb)
  have hballs₂_sum : ∀ (j : Fin m) (w : E2), w ∈ K j →
      (∑ i ∈ Finset.univ.filter (fun i : Fin balls₂.length ↦
        (((e balls₂[i].1).symm '' Metric.closedBall balls₂[i].2.1 balls₂[i].2.2) ∩
          ((e j).symm '' Metric.closedBall w R_win)).Nonempty),
        balls₂[i].2.2) < η := by
    intro j w hw
    -- Express the Fin-indexed sum as a List filter-map sum and apply monotonicity of sublist!
    have hsum_eq : ∀ (l : List (Fin m × E2 × ℝ)),
        (∑ i ∈ Finset.univ.filter (fun i : Fin l.length ↦
          (((e l[i].1).symm '' Metric.closedBall l[i].2.1 l[i].2.2) ∩
            ((e j).symm '' Metric.closedBall w R_win)).Nonempty),
          l[i].2.2) =
        ((l.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
            ((e j).symm '' Metric.closedBall w R_win)).Nonempty))).map (fun b ↦ b.2.2)).sum := by
      have hgen : ∀ (P : Fin m × E2 × ℝ → Prop) [DecidablePred P] (l : List (Fin m × E2 × ℝ)),
          (∑ i ∈ Finset.univ.filter (fun i : Fin l.length ↦ P l[i]), l[i].2.2) =
          ((l.filter (fun b ↦ decide (P b))).map (fun b ↦ b.2.2)).sum := by
        intro P _ l
        induction l with
        | nil => simp
        | cons a tl ih =>
          rw [Finset.sum_filter]
          calc (∑ i : Fin (tl.length + 1), if P (a :: tl)[i] then (a :: tl)[i].2.2 else 0)
              = (if P a then a.2.2 else 0) +
                (∑ i : Fin tl.length, if P tl[i] then tl[i].2.2 else 0) :=
                  Fin.sum_univ_succ _
            _ = (if P a then a.2.2 else 0) +
                ((tl.filter (fun b ↦ decide (P b))).map (fun b ↦ b.2.2)).sum := by
                  rw [← Finset.sum_filter, ih]
            _ = (((a :: tl).filter (fun b ↦ decide (P b))).map (fun b ↦ b.2.2)).sum := by
                  rw [List.filter_cons]
                  by_cases ha : P a
                  · simp [ha]
                  · simp [ha]
      intro l
      exact hgen (fun b ↦ (((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
        ((e j).symm '' Metric.closedBall w R_win)).Nonempty) l
    rw [hsum_eq balls₂]
    have hlt := hballs_sum j w hw
    rw [hsum_eq balls] at hlt
    have hsublist :
        (balls₂.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
          ((e j).symm '' Metric.closedBall w R_win)).Nonempty))).Sublist
        (balls.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
          ((e j).symm '' Metric.closedBall w R_win)).Nonempty))) :=
      (List.filter_sublist).filter _
    have hle : ((balls₂.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
          ((e j).symm '' Metric.closedBall w R_win)).Nonempty))).map (fun b ↦ b.2.2)).sum ≤
        ((balls.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
          ((e j).symm '' Metric.closedBall w R_win)).Nonempty))).map (fun b ↦ b.2.2)).sum := by
      refine List.Sublist.sum_le_sum (hsublist.map _) fun r hr ↦ ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact (hballs_v b (List.mem_filter.mp hb).1).1
    exact hle.trans_lt hlt
  obtain ⟨l', hl'_v, hl'_pw, hl'_cov, _⟩ :=
    hmerge R_win η hRwin_pos hRwin_le0 hη_pos hη_le balls₂ hballs₂_v hballs₂_sum
  -- Step 5: Split `l'` into balls meeting `closure W_1` (`l'_in`) and balls missing `closure W_1` (`l'_out`).
  let l'_in : List (Fin m × E2 × ℝ) :=
    l'.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ closure W_1).Nonempty))
  let l'_out : List (Fin m × E2 × ℝ) :=
    l'.filter (fun b ↦ !decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ closure W_1).Nonempty))
  let F_avoid : Set Y := ⋃ b ∈ l'_out, (e b.1).symm '' Metric.closedBall b.2.1 b.2.2
  have hF_closed : IsClosed F_avoid := by
    refine Set.Finite.isClosed_biUnion (List.finite_toSet l'_out) fun b hb ↦ ?_
    have hbv := hl'_v b (List.mem_filter.mp hb).1
    exact ((isCompact_closedBall b.2.1 b.2.2).image_of_continuousOn
      ((e b.1).continuousOn_symm.mono hbv.2.2.2)).isClosed
  have hS_disj_F : Disjoint S_good.carrier F_avoid := by
    rw [Set.disjoint_left]
    intro y hyS hyF
    simp only [F_avoid, mem_iUnion] at hyF
    obtain ⟨b, hb, hyb⟩ := hyF
    have hnot : ¬ ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ closure W_1).Nonempty) := by
      simpa using (List.mem_filter.mp hb).2
    exact hnot ⟨y, hyb, subset_closure (hS_W1 hyS)⟩
  have hLmη_lt : L ^ m * η < R_max / 100 := by
    have hL_pos : 0 < L := by linarith
    have h1 : L ^ m * η ≤ L ^ m * (R_win / (1000 * L ^ (m + 1))) :=
      mul_le_mul_of_nonneg_left hη_le (pow_nonneg hL_pos.le m)
    have h2 : L ^ m * (R_win / (1000 * L ^ (m + 1))) = R_win / (1000 * L) := by
      rw [pow_succ]
      have hLm : L ^ m ≠ 0 := (pow_pos hL_pos m).ne'
      have hL0 : L ≠ 0 := hL_pos.ne'
      field_simp [hLm, hL0]
    have h3 : R_win / (1000 * L) ≤ R_max / 2000 := by
      have h2000 : (2000 : ℝ) ≤ 1000 * L := by linarith
      calc R_win / (1000 * L) ≤ R_max / (1000 * L) :=
            div_le_div_of_nonneg_right hRwin_le (by positivity)
        _ ≤ R_max / 2000 := div_le_div_of_nonneg_left hRmax_pos.le (by positivity) h2000
    linarith
  have hl'_in_valid : ∀ b ∈ l'_in, 0 < b.2.2 ∧
      Metric.closedBall b.2.1 b.2.2 ⊆ (e b.1).target ∧
      (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆ W_2 ∧
      Disjoint ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) F_avoid := by
    intro b hb
    have hb_mem : b ∈ l' := (List.mem_filter.mp hb).1
    have hbv := hl'_v b hb_mem
    have hmeet_cl : (((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ closure W_1).Nonempty := by
      simpa using (List.mem_filter.mp hb).2
    refine ⟨hbv.1, hbv.2.2.2, ?_, ?_⟩
    · obtain ⟨y₀, ⟨v₀, hv₀_cb, rfl⟩, hy₀_cl⟩ := hmeet_cl
      obtain ⟨v₁, hv₁_cb, hv₁_K⟩ := hbv.2.2.1
      have h2ρ_lt : 2 * b.2.2 < R_max := by linarith [hbv.2.1]
      have hv₀_thick : v₀ ∈ Metric.cthickening R_max₀ (K b.1) := by
        refine Metric.mem_cthickening_of_dist_le v₀ v₁ R_max₀ (K b.1) hv₁_K ?_
        have h1 : dist v₀ v₁ ≤ dist v₀ b.2.1 + dist b.2.1 v₁ := dist_triangle _ _ _
        rw [dist_comm b.2.1 v₁] at h1
        have h2 : dist v₀ b.2.1 ≤ b.2.2 := Metric.mem_closedBall.mp hv₀_cb
        have h3 : dist v₁ b.2.1 ≤ b.2.2 := Metric.mem_closedBall.mp hv₁_cb
        have h4 : R_max ≤ R_max₀ := min_le_left _ _
        linarith
      have hv₀_A : v₀ ∈ Metric.cthickening R_max₀ (K b.1) ∩ (e b.1).symm ⁻¹' closure W_1 :=
        ⟨hv₀_thick, hy₀_cl⟩
      rintro _ ⟨v, hv_cb, rfl⟩
      have hv_thick : v ∈ Metric.cthickening r_pad
          (Metric.cthickening R_max₀ (K b.1) ∩ (e b.1).symm ⁻¹' closure W_1) := by
        refine Metric.mem_cthickening_of_dist_le v v₀ r_pad _ hv₀_A ?_
        have h1 : dist v v₀ ≤ dist v b.2.1 + dist b.2.1 v₀ := dist_triangle _ _ _
        rw [dist_comm b.2.1 v₀] at h1
        have h2 : dist v b.2.1 ≤ b.2.2 := Metric.mem_closedBall.mp hv_cb
        have h3 : dist v₀ b.2.1 ≤ b.2.2 := Metric.mem_closedBall.mp hv₀_cb
        have h4 : R_max ≤ r_pad / 4 := min_le_right _ _
        linarith
      exact (hr_pad_sub b.1 hv_thick).2
    · rw [Set.disjoint_left]
      intro y hyb hyF
      simp only [F_avoid, mem_iUnion] at hyF
      obtain ⟨b', hb', hyb'⟩ := hyF
      have hb'_mem : b' ∈ l' := (List.mem_filter.mp hb').1
      have hne : b ≠ b' := by
        intro heq; subst heq
        have hnot : ¬ ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ closure W_1).Nonempty) := by
          simpa using (List.mem_filter.mp hb').2
        exact hnot hmeet_cl
      have hdisj : Disjoint ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)
          ((e b'.1).symm '' Metric.closedBall b'.2.1 b'.2.2) := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb_mem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb'_mem
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact (List.pairwise_iff_getElem.mp hl'_pw) i j hi hj hij
        · exact absurd rfl hne
        · exact ((List.pairwise_iff_getElem.mp hl'_pw) j i hj hi hji).symm
      exact Set.disjoint_left.mp hdisj hyb hyb'
  have hl'_in_pw : l'_in.Pairwise (fun a b ↦ Disjoint
      ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2)
      ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) :=
    hl'_pw.filter _
  -- Step 6: Excise `l'_in` inside `W_2` while avoiding `F_avoid`!
  obtain ⟨S_p, hSp_W2, hSp_F, hSp_in, hSp_def⟩ :=
    exists_subsurface_excising_pairwise_disjoint_list e he_smooth he_symm_smooth hW2_open
      l'_in F_avoid S_good hF_closed hS_W2 hS_disj_F hl'_in_valid hl'_in_pw
  refine ⟨S_p, hSp_W2.trans (subset_closure.trans hW2_cl_sub), ?_, hSp_def.ge⟩
  intro b hb
  by_cases hmeet : (((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ W_2).Nonempty
  · have hb₂ : b ∈ balls₂ := List.mem_filter.mpr ⟨hb, by simpa using hmeet⟩
    rw [Set.disjoint_left]
    intro y hyS hyb
    have hy_cov : y ∈ ⋃ b' ∈ l', (e b'.1).symm '' Metric.closedBall b'.2.1 b'.2.2 :=
      hl'_cov (mem_iUnion₂.mpr ⟨b, hb₂, hyb⟩)
    simp only [mem_iUnion] at hy_cov
    obtain ⟨b', hb', hyb'⟩ := hy_cov
    by_cases hcl : (((e b'.1).symm '' Metric.closedBall b'.2.1 b'.2.2) ∩ closure W_1).Nonempty
    · have hb'_in : b' ∈ l'_in := List.mem_filter.mpr ⟨hb', by simpa using hcl⟩
      exact Set.disjoint_left.mp (hSp_in b' hb'_in) hyS hyb'
    · have hb'_out : b' ∈ l'_out := List.mem_filter.mpr ⟨hb', by simpa using hcl⟩
      exact Set.disjoint_left.mp hSp_F hyS (mem_iUnion₂.mpr ⟨b', hb'_out, hyb'⟩)
  · rw [Set.disjoint_left]
    intro y hyS hyb
    exact hmeet ⟨y, hyb, hSp_W2 hyS⟩

end UnconditionalExcision

end LeanGeometry.Ilmanen1995

