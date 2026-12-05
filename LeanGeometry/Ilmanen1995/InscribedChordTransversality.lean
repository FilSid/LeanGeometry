module

public import LeanGeometry.Ilmanen1995.InscribedPolygonCollar
import all LeanGeometry.Ilmanen1995.InscribedPolygonCollar -- for the exact derivative neighborhood
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-! # The actual longitudinal speed of a refined inscribed chord -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "I" => Icc (0 : ℝ) 1

/-- A short actual chord has positive longitudinal derivative even at
its closed endpoints. This supplies the nonzero tangency needed for
the smooth extension of each adjacent collar triangle to its corners. -/
public theorem exists_longitudinal_chord_positive_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) {W : Set E} (hW : IsOpen W)
    {q : E → ℝ} (hq : ContDiffOn ℝ 1 q W) {x : ℝ} (hx : γ x ∈ W)
    (hCore : q ∘ γ =ᶠ[𝓝 x] id) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Metric.ball x d, ∀ b ∈ Metric.ball x d, a < b →
      let l := lineMap (γ a) (γ b)
      MapsTo l I W ∧ (∀ t ∈ I, 0 < deriv (q ∘ l) t) := by
  have hPos := contDiffAt_apply_deriv hγ hW hq hx hCore
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hPos
  obtain ⟨Y,hY,S,hS,hYS⟩ := hPos
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hY (hW.mem_nhds hx))
  have hN : (γ ⁻¹' Metric.ball (γ x) r) ∩ S ∈ 𝓝 x :=
    inter_mem (hγ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ x) hr)) hS
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨d,hd,fun a ha b hb hab ↦ ?_⟩
  intro l
  have hSeg : MapsTo l I (Metric.ball (γ x) r) := by
    intro t ht
    exact (convex_ball (γ x) r).segment_subset (hD ha).1 (hD hb).1
      (lineMap_mem_segment ℝ _ _ ht)
  have hMap : MapsTo l I W := fun t ht ↦ (hB (hSeg ht)).2
  have hI : Icc a b ⊆ Metric.ball x d := by
    rw [Real.ball_eq_Ioo] at ha hb ⊢
    exact fun t ht ↦ ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩
  refine ⟨hMap,fun t ht ↦ ?_⟩
  let L := fderiv ℝ q (l t)
  have hLocal : StrictMonoOn (L ∘ γ) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (L.continuous.comp hγ.continuous).continuousOn
    intro u hu
    have huS := (hD (hI (interior_subset hu))).2
    have htY := (hB (hSeg ht)).1
    have hDer := L.hasFDerivAt.comp_hasDerivAt u (hγ.differentiable (by norm_num) u).hasDerivAt
    rw [hDer.deriv]
    exact hYS (show (l t,u) ∈ Y ×ˢ S from ⟨htY,huS⟩)
  have hLpos := sub_pos.mpr (hLocal (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab)
  have hqD := ((hq (l t) (hMap ht)).contDiffAt (hW.mem_nhds (hMap ht))).differentiableAt_one
  rw [(hqD.hasFDerivAt.comp_hasDerivAt t hasDerivAt_lineMap).deriv]
  exact L.map_sub (γ b) (γ a) ▸ hLpos

/-- Uniform fineness makes every actual chord lie in a local smooth
longitudinal chart and keeps its longitudinal velocity strictly
positive on the whole closed chord. -/
public theorem exists_uniform_longitudinal_chord_positive_mesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) {U : Set E} (ρ : E → AddCircle (1 : ℝ))
    (hCharts : ∀ x ∈ I, ∃ (W : Set E) (q : E → ℝ), IsOpen W ∧
      γ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ 1 q W ∧
      EqOn (fun y ↦ (q y : AddCircle (1 : ℝ))) ρ W ∧ q ∘ γ =ᶠ[𝓝 x] id) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ I, ∀ b ∈ I, a < b → b-a < d →
      let l := lineMap (γ a) (γ b)
      ∃ (W : Set E) (q : E → ℝ), IsOpen W ∧ W ⊆ U ∧ ContDiffOn ℝ 1 q W ∧
        MapsTo l I W ∧ EqOn (fun y ↦ (q y : AddCircle (1 : ℝ))) ρ W ∧
        ∀ t ∈ I, 0 < deriv (q ∘ l) t := by
  choose W q hW hxW hWU hq hLift hCore using fun x : I ↦ hCharts x.val x.property
  choose r hr hLocal using fun x : I ↦
    exists_longitudinal_chord_positive_neighborhood hγ (hW x) (hq x) (hxW x) (hCore x)
  let V (x : I) := Metric.ball x.val (r x)
  have hCover : I ⊆ ⋃ x, V x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨d,hd,hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun _ ↦ Metric.isOpen_ball) hCover
  refine ⟨d,hd,fun a ha b _ hab hWidth ↦ ?_⟩
  obtain ⟨x,hx⟩ := hδ a ha
  have haV := hx (Metric.mem_ball_self hd)
  have hbV := hx (Metric.mem_ball.mpr (by rwa [Real.dist_eq,abs_of_pos (sub_pos.mpr hab)]))
  obtain ⟨hMap,hPos⟩ := hLocal x a haV b hbV hab
  exact ⟨W x,q x,hW x,hWU x,hq x,hMap,hLift x,hPos⟩

/-- Any oriented nontrivial affine subsegment inherits strictly positive
longitudinal derivative at both refined endpoints and throughout. -/
public theorem deriv_longitudinal_refined_chord_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E → ℝ) (p r : E) (h : ∀ t ∈ I, 0 < deriv (q ∘ lineMap p r) t)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (t : ℝ) (ht : t ∈ I) :
    0 < deriv (q ∘ lineMap (lineMap p r a) (lineMap p r b)) t := by
  let u : ℝ := lineMap a b t
  have hu : u ∈ I := (convex_Icc _ _).lineMap_mem ha hb ht
  have hEq : q ∘ lineMap (lineMap p r a) (lineMap p r b) =
      (q ∘ lineMap p r) ∘ (lineMap a b : ℝ →ᵃ[ℝ] ℝ) := by
    funext s
    exact congrArg q ((lineMap p r).apply_lineMap a b s).symm
  rw [hEq]
  have hD := (differentiableAt_of_deriv_ne_zero (h u hu).ne').hasDerivAt.comp t
    (hasDerivAt_lineMap (a:=a) (b:=b) (x:=t))
  rw [hD.deriv]
  exact mul_pos (h u hu) (sub_pos.mpr hab)

end LeanGeometry.Ilmanen1995
