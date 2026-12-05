module

public import LeanGeometry.Ilmanen1995.SmoothChordBands
import all LeanGeometry.Ilmanen1995.SmoothPeriodicBandPhase -- smooth representative of a local germ
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Tactic.Positivity

/-! # Triangular panels along the actual outer phase of a smooth collar -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "Δ" => standardCoordinateTriangle

/-- A signed real collar gives genuine short chords in its positive inward
band. The whole chord stays strictly inward, has increasing original
longitude, and its normal segments reach the outer trace inside the chart. -/
public theorem exists_short_chordBand_geometry
    (e : OpenPartialHomeomorph ℂ Plane)
    (he : ContDiffOn ℝ 2 e e.source) (hei : ContDiffOn ℝ 2 e.symm e.target)
    {x h : ℝ} (hh : h < 0) (hTrack : {x} ×ˢ Icc h 0 ⊆ e.target) :
    let γ (t : ℝ) := e.symm (t,h)
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Metric.ball x ε, ∀ b ∈ Metric.ball x ε, a < b →
      let c := lineMap (γ a) (γ b)
      (e (γ a) = (a,h) ∧ e (γ b) = (b,h)) ∧
      MapsTo c I e.source ∧ (∀ t ∈ I, 0 < deriv (fun u ↦ (e (c u)).1) t) ∧
      (∀ t ∈ I, (e (c t)).2 < 0) ∧
      ∀ t ∈ I, {(e (c t)).1} ×ˢ Icc (e (c t)).2 0 ⊆ e.target := by
  intro γ
  obtain ⟨V,B,hV,hB,hxV,hIB,hVB⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) (isCompact_Icc (a := h) (b := (0:ℝ))) e.open_target hTrack
  have hxV' : x ∈ V := hxV rfl
  have hhB : h ∈ B := hIB ⟨le_rfl,hh.le⟩
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hhB)
  let l := h-r/2
  have hl : l < h := by dsimp [l]; linarith
  have hlB : Icc l 0 ⊆ B := by
    intro z hz
    by_cases hzh : h ≤ z
    · exact hIB ⟨hzh,hz.2⟩
    · apply hBall
      rw [Real.ball_eq_Ioo]
      exact ⟨by dsimp [l] at hz; linarith [hz.1],by linarith⟩
  let T : Set Plane := V ×ˢ Ioo l 0
  have hT : IsOpen T := hV.prod isOpen_Ioo
  let W := e.source ∩ e ⁻¹' T
  have hW : IsOpen W := e.isOpen_inter_preimage hT
  have hxh : (x,h) ∈ e.target := hVB ⟨hxV',hhB⟩
  have hxγ : γ x ∈ W := by
    refine ⟨e.map_target hxh,?_⟩
    change e (e.symm (x,h)) ∈ T
    rw [e.right_inv hxh]
    exact ⟨hxV',hl,hh⟩
  have hγloc : ContDiffAt ℝ 1 γ x := by
    have hei' := (hei (x,h) hxh).contDiffAt (e.open_target.mem_nhds hxh)
    exact (hei'.of_le (by decide)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨γ₀,hγ₀,hNear⟩ := exists_global_contDiff_one_of_contDiffAt hγloc
  have hEqX : γ₀ x = γ x := hNear.eq_of_nhds
  have hCore : (Prod.fst ∘ e) ∘ γ₀ =ᶠ[𝓝 x] id := by
    filter_upwards [hNear,hV.mem_nhds hxV'] with t ht hv
    change (e (γ₀ t)).1 = t
    rw [ht,show γ t = e.symm (t,h) from rfl,e.right_inv (hVB ⟨hv,hhB⟩)]
  have hq : ContDiffOn ℝ 1 (Prod.fst ∘ e) W :=
    contDiff_fst.comp_contDiffOn ((he.of_le (by decide)).mono inter_subset_left)
  obtain ⟨δ,hδ,hChord⟩ := exists_longitudinal_chord_positive_neighborhood hγ₀ hW hq
    (hEqX.symm ▸ hxγ) hCore
  obtain ⟨ε,hε,hεSub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (Metric.ball_mem_nhds x hδ) (hV.mem_nhds hxV')) hNear)
  refine ⟨ε,hε,fun a ha b hb hab ↦ ?_⟩
  intro c
  obtain ⟨⟨haδ,haV⟩,haEq⟩ := hεSub ha
  obtain ⟨⟨hbδ,hbV⟩,hbEq⟩ := hεSub hb
  have haRead : e (γ a) = (a,h) := e.right_inv (hVB ⟨haV,hhB⟩)
  have hbRead : e (γ b) = (b,h) := e.right_inv (hVB ⟨hbV,hhB⟩)
  obtain ⟨hMap,hPos⟩ := hChord a haδ b hbδ hab
  rw [haEq,hbEq] at hMap hPos
  refine ⟨⟨haRead,hbRead⟩,hMap.mono_right inter_subset_left,hPos,fun t ht ↦ ?_,fun t ht y hy ↦ ?_⟩
  · exact ((hMap ht).2 : e (c t) ∈ T).2.2
  · have hz : e (c t) ∈ T := (hMap ht).2
    exact hVB ⟨hy.1.symm ▸ hz.1,hlB ⟨hz.2.1.le.trans hy.2.1,hy.2.2⟩⟩

/-- The local annular panel consists of two smooth embedded triangles across
the closed square, meeting on exactly one diagonal. The chord has its literal
affine parameter. The outer edge is the actual native collar trace at the
displayed strictly increasing longitude; the two vertical seams are the
actual normal tracks at their corresponding stored phases. -/
public theorem exists_short_chordBand_twoTriangles
    (e : OpenPartialHomeomorph ℂ Plane)
    (he : ContDiffOn ℝ 2 e e.source) (hei : ContDiffOn ℝ 2 e.symm e.target)
    {x h : ℝ} (hh : h < 0) (hTrack : {x} ×ˢ Icc h 0 ⊆ e.target) :
    let γ (t : ℝ) := e.symm (t,h)
    let β (t : ℝ) := e.symm (t,0)
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Metric.ball x ε, ∀ b ∈ Metric.ball x ε, a < b →
      let c := lineMap (γ a) (γ b)
      let P := materialChordBand e (γ a) (γ b)
      let Q := P ∘ radialWedgeFlip
      let qPhase (t : ℝ) := ((e (c t)).1-a)/(b-a)
      ((∀ f ∈ ({P,Q} : Set (Plane → ℂ)), ∃ U : Set Plane, IsOpen U ∧ Δ ⊆ U ∧
        ContDiffOn ℝ 2 f U ∧ IsClosedEmbedding (fun z : Δ ↦ f z.val) ∧
        ∀ z ∈ Δ, Injective (fderiv ℝ f z))) ∧
      (P '' Δ ∪ Q '' Δ = materialChordBandRegion e (γ a) (γ b)) ∧
      (P '' Δ ∩ Q '' Δ = (fun t : ℝ ↦ P (t,1-t)) '' I) ∧
      (∀ t : ℝ, P (1-t,t) = Q (t,1-t)) ∧
      qPhase 0 = 0 ∧ qPhase 1 = 1 ∧ (∀ t ∈ I, ContDiffAt ℝ 2 qPhase t ∧ 0 < deriv qPhase t) ∧
      (∀ t ∈ I, P (t,0) = c t ∧ P (t,1) = β (lineMap a b (qPhase t))) ∧
      ∀ s : ℝ, P (0,s) = e.symm (a,(1-s)*h) ∧ P (1,s) = e.symm (b,(1-s)*h) := by
  intro γ β
  obtain ⟨ε,hε,hGeom⟩ := exists_short_chordBand_geometry e he hei hh hTrack
  refine ⟨ε,hε,fun a ha b hb hab ↦ ?_⟩
  intro c P Q qPhase
  obtain ⟨⟨haRead,hbRead⟩,hMap,hLong,hHeight,hBand⟩ := hGeom a ha b hb hab
  change e (γ a) = (a,h) at haRead
  change e (γ b) = (b,h) at hbRead
  have hTriangles := materialChordBand_two_triangles (by decide) e he hei
    (γ a) (γ b) hMap hLong hHeight hBand
  obtain ⟨hTri,hUnion,hInter,hDiag⟩ := hTriangles
  have hPha (t : ℝ) : lineMap a b (qPhase t) = (e (c t)).1 := by
    rw [lineMap_apply_ring']
    dsimp [qPhase]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have hqPhase₀ : qPhase 0 = 0 := by
    change (((e (lineMap (γ a) (γ b) 0)).1-a)/(b-a)) = 0
    rw [lineMap_apply_zero,haRead,sub_self,zero_div]
  have hqPhase₁ : qPhase 1 = 1 := by
    change (((e (lineMap (γ a) (γ b) 1)).1-a)/(b-a)) = 1
    rw [lineMap_apply_one,hbRead,div_self (sub_ne_zero.mpr hab.ne')]
  refine ⟨hTri,hUnion,hInter,hDiag,hqPhase₀,hqPhase₁,fun t ht ↦ ?_,fun t ht ↦ ?_,fun s ↦ ?_⟩
  · let K (u : ℝ) := (e (c u)).1
    have hD : ContDiffAt ℝ 2 K t :=
      ((he (c t) (hMap ht)).contDiffAt (e.open_source.mem_nhds (hMap ht))).fst.comp t
        (contDiff_lineMap (γ a) (γ b)).contDiffAt
    refine ⟨(hD.sub contDiffAt_const).div_const _,?_⟩
    have hd := ((hD.differentiableAt (by decide)).hasDerivAt.sub_const a).div_const (b-a)
    change 0 < deriv (fun t ↦ (K t-a)/(b-a)) t
    rw [hd.deriv]
    exact div_pos (hLong t ht) (sub_pos.mpr hab)
  · obtain ⟨hL,hR⟩ := materialChordBand_horizontal_edges e (γ a) (γ b) t (hMap ht)
    exact ⟨hL,hR.trans (congrArg (fun z : ℝ ↦ e.symm (z,0)) (hPha t).symm)⟩
  · constructor
    · change materialChordBand e (γ a) (γ b) (0,s) = _
      simp [materialChordBand,chordBandCoordinate,haRead]
    · change materialChordBand e (γ a) (γ b) (1,s) = _
      simp [materialChordBand,chordBandCoordinate,hbRead]

end LeanGeometry.Ilmanen1995
