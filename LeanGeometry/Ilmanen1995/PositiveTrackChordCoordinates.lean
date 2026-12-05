module

public import LeanGeometry.Ilmanen1995.RegularForwardTrackChart
import all LeanGeometry.Ilmanen1995.SmoothPeriodicBandPhase -- smooth extension of the local edge trace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Real chord coordinates near a positively displaced phase -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

/-- A single regular positive-height sample of the actual forward track
determines a real local inverse and a chord threshold. All neighboring
closed affine chords preserve the actual phase endpoints, have positive
longitudinal speed, remain at positive height, and read exactly the same
forward track. No embedding of the entire physical boundary is needed. -/
public theorem exists_short_chords_in_regular_forward_track_at_height
    {W : Set Plane} (hW : IsOpen W) {x s₀ : ℝ} (hx : (x,s₀) ∈ W) (hs₀ : 0 < s₀)
    {P : Plane → ℂ} (hP : ContDiffOn ℝ 2 P W)
    (hReg : ∀ z ∈ W, Bijective (fderiv ℝ P z)) :
    let γ (t : ℝ) := P (t,s₀)
    ∃ (e : OpenPartialHomeomorph ℂ Plane) (ε : ℝ),
      0 < ε ∧ ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      (e.symm : Plane → ℂ) = (fun z ↦ P (z.1,s₀+z.2)) ∧
      (∀ t ∈ Metric.ball x ε, e (γ t) = (t,0)) ∧
      ∀ a ∈ Metric.ball x ε, ∀ b ∈ Metric.ball x ε, a < b →
        let c := lineMap (γ a) (γ b)
        MapsTo c I e.source ∧
        (∀ t ∈ I, 0 < deriv (fun u ↦ (e (c u)).1) t) ∧
        (∀ t ∈ I, (e (c t)).1 ∈ Icc a b ∧ 0 < s₀+(e (c t)).2 ∧
          ((e (c t)).1,s₀+(e (c t)).2) ∈ W ∧ c t = P ((e (c t)).1,s₀+(e (c t)).2)) := by
  intro γ
  have hK : ({x} : Set ℝ) ×ˢ ({s₀} : Set ℝ) ⊆ W := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    obtain rfl : u = x := hu
    obtain rfl : v = s₀ := hv
    exact hx
  obtain ⟨e,U,d,hU,hxU,hd,hT,hRead,he,hei⟩ :=
    exists_smooth_chart_of_regular_forward_track_at_height isCompact_singleton hW hK hP hReg
      (injOn_singleton _ x)
  have hxU' : x ∈ U := hxU rfl
  have hTrack (t : ℝ) (ht : t ∈ U) : (t,0) ∈ e.target := by
    rw [hT]
    exact ⟨ht,neg_neg_of_pos hd,hd⟩
  have hEq (t : ℝ) : γ t = e.symm (t,0) := by
    simp only [hRead,γ,add_zero]
  have hγsrc (t : ℝ) (ht : t ∈ U) : γ t ∈ e.source := hEq t ▸ e.map_target (hTrack t ht)
  have hγRead (t : ℝ) (ht : t ∈ U) : e (γ t) = (t,0) := by
    rw [hEq t,e.right_inv (hTrack t ht)]
  let T : Set Plane := {z | 0 < s₀ + z.2 ∧ (z.1,s₀+z.2) ∈ W}
  let V := e.source ∩ e ⁻¹' T
  have hTopen : IsOpen T :=
    (isOpen_Ioi.preimage (continuous_const.add continuous_snd)).inter
      (hW.preimage (continuous_fst.prodMk (continuous_const.add continuous_snd)))
  have hV : IsOpen V := e.isOpen_inter_preimage hTopen
  have hxV : γ x ∈ V := by
    refine ⟨hγsrc x hxU',?_⟩
    change e (γ x) ∈ T
    rw [hγRead x hxU']
    change 0 < s₀+0 ∧ (x,s₀+0) ∈ W
    simpa only [add_zero] using And.intro hs₀ hx
  have hγloc : ContDiffAt ℝ 1 γ x :=
    (((hP (x,s₀) hx).contDiffAt (hW.mem_nhds hx)).of_le (by decide)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨γ₀,hγ₀,hNear⟩ := exists_global_contDiff_one_of_contDiffAt hγloc
  have hCore : (Prod.fst ∘ e) ∘ γ₀ =ᶠ[𝓝 x] id := by
    filter_upwards [hNear,hU.mem_nhds hxU'] with t ht htU
    exact congrArg Prod.fst ((congrArg e ht).trans (hγRead t htU))
  have hq : ContDiffOn ℝ 1 (Prod.fst ∘ e) V :=
    contDiff_fst.comp_contDiffOn ((he.of_le (by decide)).mono inter_subset_left)
  obtain ⟨r,hr,hShort⟩ := exists_longitudinal_chord_positive_neighborhood hγ₀ hV hq
    (hNear.eq_of_nhds.symm ▸ hxV) hCore
  obtain ⟨ε,hε,hE⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (Metric.ball_mem_nhds x hr) (hU.mem_nhds hxU')) hNear)
  refine ⟨e,ε,hε,he,hei,hRead,fun t ht ↦ hγRead t (hE ht).1.2,fun a ha b hb hab ↦ ?_⟩
  intro c
  obtain ⟨hMap,hPos⟩ := hShort a (hE ha).1.1 b (hE hb).1.1 hab
  rw [(hE ha).2,(hE hb).2] at hMap hPos
  have hSrc : MapsTo c I e.source := hMap.mono_right inter_subset_left
  let q (t : ℝ) := (e (c t)).1
  have hMono : StrictMonoOn q I :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_fst.comp_continuousOn (e.continuousOn.comp
        (lineMap_continuous.continuousOn) hSrc)) (fun t ht ↦ hPos t (interior_subset ht))
  have h0 : q 0 = a := by
    change (e (lineMap (γ a) (γ b) 0)).1 = _
    rw [lineMap_apply_zero,hγRead a (hE ha).1.2]
  have h1 : q 1 = b := by
    change (e (lineMap (γ a) (γ b) 1)).1 = _
    rw [lineMap_apply_one,hγRead b (hE hb).1.2]
  refine ⟨hSrc,hPos,fun t ht ↦ ⟨?_,(hMap ht).2.1,(hMap ht).2.2,?_⟩⟩
  · change q t ∈ Icc a b
    rw [← h0,← h1]
    exact ⟨hMono.monotoneOn ⟨le_rfl,zero_le_one⟩ ht ht.1,
      hMono.monotoneOn ht ⟨zero_le_one,le_rfl⟩ ht.2⟩
  · have h := e.left_inv (hSrc ht)
    change e.symm (e (c t)) = c t at h
    rw [hRead] at h
    exact h.symm


/-- On a compact set of original longitudinal parameters, one chord length
threshold works for all sufficiently short actual chords at the given
positive height. Each inverse branch may use its own neighborhood, in
particular at the original closed edge endpoints. -/
public theorem exists_uniform_short_chords_in_regular_forward_track_at_height
    {K : Set ℝ} (hK : IsCompact K) {W : Set Plane} (hW : IsOpen W) {s₀ : ℝ}
    (hKW : K ×ˢ ({s₀} : Set ℝ) ⊆ W) (hs₀ : 0 < s₀)
    {P : Plane → ℂ} (hP : ContDiffOn ℝ 2 P W)
    (hReg : ∀ z ∈ W, Bijective (fderiv ℝ P z)) :
    let γ (t : ℝ) := P (t,s₀)
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ K, ∀ b ∈ K, a < b → b-a < δ →
      let c := lineMap (γ a) (γ b)
      ∃ e : OpenPartialHomeomorph ℂ Plane,
        ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
        (e.symm : Plane → ℂ) = (fun z ↦ P (z.1,s₀+z.2)) ∧
        (e (γ a) = (a,0) ∧ e (γ b) = (b,0)) ∧
        MapsTo c I e.source ∧ (∀ t ∈ I, 0 < deriv (fun u ↦ (e (c u)).1) t) ∧
        ∀ t ∈ I, (e (c t)).1 ∈ Icc a b ∧ 0 < s₀+(e (c t)).2 ∧
          ((e (c t)).1,s₀+(e (c t)).2) ∈ W ∧ c t = P ((e (c t)).1,s₀+(e (c t)).2) := by
  intro γ
  have hLoc (x : K) := exists_short_chords_in_regular_forward_track_at_height
    hW (hKW ⟨x.property,rfl⟩) hs₀ hP hReg
  choose e ε hε hE hInv hRead hZero hShort using hLoc
  let V (x : K) := Metric.ball x.val (ε x)
  have hCover : K ⊆ ⋃ x, V x :=
    fun t ht ↦ mem_iUnion.mpr ⟨⟨t,ht⟩,Metric.mem_ball_self (hε ⟨t,ht⟩)⟩
  obtain ⟨δ,hδ,hSub⟩ := lebesgue_number_lemma_of_metric hK (fun _ ↦ Metric.isOpen_ball) hCover
  refine ⟨δ,hδ,fun a ha b _ hab hab' ↦ ?_⟩
  intro c
  obtain ⟨x,hx⟩ := hSub a ha
  have haV := hx (Metric.mem_ball_self hδ)
  have hbV := hx (Metric.mem_ball.mpr (by rwa [Real.dist_eq,abs_of_pos (sub_pos.mpr hab)]))
  exact ⟨e x,hE x,hInv x,hRead x,⟨hZero x a haV,hZero x b hbV⟩,
    hShort x a haV b hbV hab⟩

end LeanGeometry.Ilmanen1995
