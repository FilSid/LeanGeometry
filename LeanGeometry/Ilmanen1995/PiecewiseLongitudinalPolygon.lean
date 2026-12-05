module

public import LeanGeometry.Ilmanen1995.InnerPolygonAnnulus
import Mathlib.Tactic.Linarith

/-! # Inscribed polygons using smooth edge charts and affine corner readouts -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A longitudinal readout that is an increasing function of an affine
coordinate reads short chords monotonically even at an actual corner.
Only continuity of the original trace is used across the corner. -/
public theorem exists_longitudinal_chord_neighborhood_of_affine_readout
    {γ : ℝ → E} (hγ : Continuous γ) {W : Set E} (hW : IsOpen W)
    {x : ℝ} (hx : γ x ∈ W) {q : E → ℝ} (hCore : q ∘ γ =ᶠ[𝓝 x] id)
    (L : E →ᵃ[ℝ] ℝ) (k : ℝ → ℝ)
    (hRead : EqOn q (k ∘ L) W) (hk₁ : ContinuousOn k (L '' W))
    (hk₂ : StrictMonoOn k (L '' W)) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Metric.ball x d, ∀ b ∈ Metric.ball x d, a < b →
      let l := lineMap (γ a) (γ b)
      MapsTo l (Icc (0 : ℝ) 1) W ∧ StrictMonoOn (q ∘ l) (Icc (0 : ℝ) 1) ∧
        q (γ a) = a ∧ q (γ b) = b ∧ (q ∘ l) '' Icc (0 : ℝ) 1 = Icc a b := by
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hx)
  have hNear : γ ⁻¹' Metric.ball (γ x) r ∩ {t | q (γ t) = t} ∈ 𝓝 x :=
    inter_mem (hγ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ x) hr)) hCore
  obtain ⟨d,hd,hdC⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨d,hd,fun a ha b hb hab ↦ ?_⟩
  intro l
  have haW := hrW (hdC ha).1
  have hbW := hrW (hdC hb).1
  have ha' : q (γ a) = a := (hdC ha).2
  have hb' : q (γ b) = b := (hdC hb).2
  have hMap : MapsTo l (Icc (0 : ℝ) 1) W := fun t ht ↦
    hrW ((convex_ball (γ x) r).segment_subset (hdC ha).1 (hdC hb).1
      (lineMap_mem_segment ℝ _ _ ht))
  have hlt : L (γ a) < L (γ b) := by
    by_contra! hh
    have h := hk₂.monotoneOn (mem_image_of_mem _ hbW) (mem_image_of_mem _ haW) hh
    change k (L (γ b)) ≤ k (L (γ a)) at h
    have hAread : q (γ a) = k (L (γ a)) := hRead haW
    have hBread : q (γ b) = k (L (γ b)) := hRead hbW
    rw [← hBread,← hAread,hb',ha'] at h
    exact hab.not_ge h
  have hAff (t : ℝ) : L (l t) = t * (L (γ b) - L (γ a)) + L (γ a) := by
    change L (lineMap (γ a) (γ b) t) = _
    rw [L.apply_lineMap,lineMap_apply_ring']
  have hC : Continuous (fun t ↦ L (l t)) := by
    simp_rw [hAff]
    exact (continuous_id.mul continuous_const).add continuous_const
  have hCL : ContinuousOn (q ∘ l) (Icc (0 : ℝ) 1) :=
    (hk₁.comp hC.continuousOn (fun t ht ↦ mem_image_of_mem L (hMap ht))).congr
      (fun t ht ↦ hRead (hMap ht))
  have hMono : StrictMonoOn (q ∘ l) (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    change q (l s) < q (l t)
    rw [hRead (hMap hs),hRead (hMap ht)]
    apply hk₂ (mem_image_of_mem _ (hMap hs)) (mem_image_of_mem _ (hMap ht))
    rw [hAff,hAff]
    linarith [mul_lt_mul_of_pos_right hst (sub_pos.mpr hlt)]
  refine ⟨hMap,hMono,ha',hb',?_⟩
  rw [hCL.image_Icc_of_monotoneOn zero_le_one hMono.monotoneOn]
  simp only [Function.comp_apply,l,lineMap_apply_zero,lineMap_apply_one,ha',hb']

/-- On a closed trace, the chord projection may be smooth locally or
read by a monotone reparameterization of an affine coordinate. A compact
cover by these two kinds of neighborhoods gives a simple inscribed
polygon on every sufficiently fine uniform mesh. -/
public theorem exists_uniform_mesh_simple_inscribed_polygon_of_piecewise_readout_with_phases
    {γ : ℝ → E} (hγ : Continuous γ) (hClosed : γ 0 = γ 1)
    {U : Set E} (ρ : E → AddCircle (1 : ℝ)) (hρ : ContinuousOn ρ U)
    (hCharts : ∀ x ∈ Icc (0 : ℝ) 1, ∃ (W : Set E) (q : E → ℝ), IsOpen W ∧
      γ x ∈ W ∧ W ⊆ U ∧ EqOn (fun y ↦ (q y : AddCircle (1 : ℝ))) ρ W ∧
      q ∘ γ =ᶠ[𝓝 x] id ∧
      ((ContDiffOn ℝ 1 q W ∧ ∃ γ₀ : ℝ → E, ContDiff ℝ 1 γ₀ ∧ γ₀ =ᶠ[𝓝 x] γ) ∨
        ∃ (L : E →ᵃ[ℝ] ℝ) (k : ℝ → ℝ), EqOn q (k ∘ L) W ∧
          ContinuousOn k (L '' W) ∧ StrictMonoOn k (L '' W))) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
      let node := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)
      let edge := fun i : Fin N ↦ segment ℝ (γ (node i.val)) (γ (node (i.val + 1)))
      let P := ⋃ i, edge i
      P ⊆ U ∧
      (∀ i j : Fin N, i ≠ j → edge i ∩ edge j =
        {γ (node i.val),γ (node (i.val+1))} ∩ {γ (node j.val),γ (node (j.val+1))}) ∧
      (∃ e : P ≃ₜ AddCircle (1 : ℝ), ∀ z : P, e z = ρ z.val) ∧
      ∀ i : Fin N,
        let l := lineMap (γ (node i.val)) (γ (node (i.val+1)))
        ∃ q : ℝ → ℝ,
          StrictMonoOn q (Icc 0 1) ∧ q 0 = node i.val ∧ q 1 = node (i.val+1) ∧
          q '' Icc 0 1 = Icc (node i.val) (node (i.val+1)) ∧
          EqOn (fun t ↦ (q t : AddCircle (1 : ℝ))) (ρ ∘ l) (Icc 0 1) := by
  apply exists_uniform_mesh_simple_inscribed_polygon_of_chord_mesh_with_phases hClosed ρ hρ
  choose W q hW hAt hSub hEq hCore hBranch using fun x : Icc (0 : ℝ) 1 ↦ hCharts x.val x.property
  have hNear (x : Icc (0 : ℝ) 1) :
      ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Metric.ball x.val d, ∀ b ∈ Metric.ball x.val d, a < b →
        let l := lineMap (γ a) (γ b)
        MapsTo l (Icc (0 : ℝ) 1) (W x) ∧ StrictMonoOn (q x ∘ l) (Icc (0 : ℝ) 1) ∧
          q x (γ a) = a ∧ q x (γ b) = b ∧ (q x ∘ l) '' Icc (0 : ℝ) 1 = Icc a b := by
    rcases hBranch x with ⟨hq,γ₀,hγ₀,he⟩ | ⟨L,k,hRead,hk₁,hk₂⟩
    · have hx' : γ₀ x.val ∈ W x := he.eq_of_nhds.symm ▸ hAt x
      have hCore₀ : q x ∘ γ₀ =ᶠ[𝓝 x.val] id := (he.fun_comp _).trans (hCore x)
      obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp he
      obtain ⟨s,hs,hsD⟩ := exists_longitudinal_chord_neighborhood hγ₀ (hW x) hq hx' hCore₀
      refine ⟨min r s,lt_min hr hs,fun a ha b hb hab ↦ ?_⟩
      have hA : γ₀ a = γ a := hrN (Metric.ball_subset_ball (min_le_left _ _) ha)
      have hB : γ₀ b = γ b := hrN (Metric.ball_subset_ball (min_le_left _ _) hb)
      rw [← hA,← hB]
      exact hsD a (Metric.ball_subset_ball (min_le_right _ _) ha)
        b (Metric.ball_subset_ball (min_le_right _ _) hb) hab
    · exact exists_longitudinal_chord_neighborhood_of_affine_readout hγ (hW x) (hAt x)
        (hCore x) L k hRead hk₁ hk₂
  choose r hr hLocal using hNear
  let V (x : Icc (0 : ℝ) 1) := Metric.ball x.val (r x)
  have hCover : Icc (0 : ℝ) 1 ⊆ ⋃ x, V x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨d,hd,hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun _ ↦ Metric.isOpen_ball) hCover
  refine ⟨d,hd,fun a ha b _ hab hWidth ↦ ?_⟩
  obtain ⟨x,hx⟩ := hδ a ha
  have haV := hx (Metric.mem_ball_self hd)
  have hbV := hx (Metric.mem_ball.mpr (by rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hab)]))
  obtain ⟨hMap,hMono,ha',hb',hImage⟩ := hLocal x a haV b hbV hab
  exact ⟨q x,hMap.mono_right (hSub x),fun t ht ↦ hEq x (hMap ht),hMono,ha',hb',hImage⟩

public theorem exists_uniform_mesh_simple_inscribed_polygon_of_piecewise_readout
    {γ : ℝ → E} (hγ : Continuous γ) (hClosed : γ 0 = γ 1)
    {U : Set E} (ρ : E → AddCircle (1 : ℝ)) (hρ : ContinuousOn ρ U)
    (hCharts : ∀ x ∈ Icc (0 : ℝ) 1, ∃ (W : Set E) (q : E → ℝ), IsOpen W ∧
      γ x ∈ W ∧ W ⊆ U ∧ EqOn (fun y ↦ (q y : AddCircle (1 : ℝ))) ρ W ∧
      q ∘ γ =ᶠ[𝓝 x] id ∧
      ((ContDiffOn ℝ 1 q W ∧ ∃ γ₀ : ℝ → E, ContDiff ℝ 1 γ₀ ∧ γ₀ =ᶠ[𝓝 x] γ) ∨
        ∃ (L : E →ᵃ[ℝ] ℝ) (k : ℝ → ℝ), EqOn q (k ∘ L) W ∧
          ContinuousOn k (L '' W) ∧ StrictMonoOn k (L '' W))) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
      let node := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)
      let edge := fun i : Fin N ↦ segment ℝ (γ (node i.val)) (γ (node (i.val + 1)))
      let P := ⋃ i, edge i
      P ⊆ U ∧
      (∀ i j : Fin N, i ≠ j → edge i ∩ edge j =
        {γ (node i.val),γ (node (i.val+1))} ∩ {γ (node j.val),γ (node (j.val+1))}) ∧
      ∃ e : P ≃ₜ AddCircle (1 : ℝ), ∀ z : P, e z = ρ z.val := by
  obtain ⟨cutoff,hCutoff,hMesh⟩ := exists_uniform_mesh_simple_inscribed_polygon_of_piecewise_readout_with_phases hγ hClosed ρ hρ hCharts
  refine ⟨cutoff,hCutoff,fun N hN ↦ ?_⟩
  obtain ⟨hCarrier,hIncidence,hReadout,_⟩ := hMesh N hN
  exact ⟨hCarrier,hIncidence,hReadout⟩

end LeanGeometry.Ilmanen1995
