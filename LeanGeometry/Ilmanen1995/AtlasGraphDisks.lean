module

public import LeanGeometry.Ilmanen1995.UniformGraphDisks
import Mathlib.Tactic.Linarith

/-! # Identifying the graph windows with the actual cut atlas

The cut atlas is used through its inclusion into the chosen filling. The
argument needs no identification between different material models.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : Measure E} {θ : E → ℝ} {Q : Set E} {A : EmbeddedShrinkerChartAtlas E}
    {r s t δ : ℝ} {p : E} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- The concentric disk descriptions hold for the particular atlas and
filling of the exhaustion, with the same mass, counts and curvature. -/
public structure HasAtlasGraphDisks (W : Measure (SurfaceVarifoldPoint E))
    (ν : Measure E) (Q : Set E) (θ : E → ℝ) (f : X → E) (A : EmbeddedShrinkerChartAtlas E)
    (p : E) (r t δ : ℝ) {m : ℕ} (V : Fin m → Measure (SurfaceVarifoldPoint E)) : Prop where
  disks : HasConcentricGraphDisks W p r t δ V
  regular : ball p t ⊆ Qᶜ
  mass : ν.restrict (ball p t) = ∑ j, (surfaceVarifoldMass (V j)).restrict (ball p t)
  whole : range A.immersion ∩ ball p t = ⋃ j, (surfaceVarifoldMass (V j)).support ∩ ball p t
  fibers : ∀ z ∈ ν.support ∩ ball p t,
    (Nat.card (A.immersion ⁻¹' {z}) : ℝ) = θ z ∧ (Nat.card (f ⁻¹' {z}) : ℝ) = θ z ∧
      θ z = (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)
  curvature : ∀ y : A.manifold, A.immersion y ∈ ball p t →
    let i := A.chosenIdx y
    Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i y)) * r ≤ 2 * δ

private theorem curvature_of_atlas_cover [BorelSpace M]
    (h : HasUniformSheetEstimates S W θ p r s δ V)
    (hA : range A.immersion ⊆ (surfaceVarifoldMass W).support)
    {Z : Set E} {τ : Z → SurfacePlane E} (hg : HasSurfaceTangentGraph W Z θ τ)
    (hr : 0 < r) (y : A.manifold) (hy : A.immersion y ∈ ball p (s/16)) :
    let i := A.chosenIdx y
    Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i y)) * r ≤ 2 * δ := by
  let i := A.chosenIdx y
  let x := A.sheetChart i y
  let G := A.G i
  have hy' : y ∈ (A.sheetChart i).source := mem_chart_source Plane y
  have hx : x ∈ A.V i := by
    have hh := (A.sheetChart i).map_source hy'
    rwa [A.sheetChart_target] at hh
  have he : G x = A.immersion y := by
    have hh : (A.sheetChart i).symm x = y := (A.sheetChart i).left_inv hy'
    rw [A.sheetChart_symm_apply i x hx] at hh
    exact congrArg A.immersion hh
  have hn := (A.isOpen_V i).mem_nhds hx
  have hG : ContDiffAt ℝ 2 G x := ((A.smooth i).contDiffAt hn).of_le (by simp)
  have hi := (A.chart i).regular.2.2 x hx
  have hinj : ∀ᶠ z in 𝓝 x, Injective (fderiv ℝ G z) := by
    filter_upwards [hn] with z hz
    exact ((A.chart i).regular.2.2 z hz).2.2.1
  have hball : G x ∈ ball p s := he.symm ▸ ball_subset_ball (by linarith [h.1.1] : s/16 ≤ s) hy
  have hcover : ∀ᶠ z in 𝓝 x, ∃ j, G z ∈ (surfaceVarifoldMass (V j)).support := by
    filter_upwards [hn, hG.continuousAt.eventually (isOpen_ball.mem_nhds hball)] with z hz hb
    exact (h.1.2.2.2 _ hb).1.mp (hA ⟨A.ιMap i ⟨z, hz⟩, rfl⟩)
  obtain ⟨j, hj, heq⟩ := exists_chartMaxNormalCurvature_eq_of_finite_cover
    (U := ball p s) hG hi.2.2.2 hinj hcover (fun j hj ↦ h.1.smooth_graph hg j ⟨hj, hball⟩)
  have hh := sqrt_chartSecondFundamentalSq_le_two_mul_chartMaxNormalCurvature hG hi.2.2.1 basis
  rw [heq, he] at hh
  rw [he] at hj
  change Real.sqrt (chartSecondFundamentalSq G basis x) * r ≤ 2 * δ
  linarith only [mul_le_mul_of_nonneg_right hh hr.le, (h.2.2 j).1 _ ⟨hj, hy⟩]

variable [TopologicalSpace X] {f : X → E} {Y : Opens X}

omit [BorelSpace E] in
private theorem atlas_fibers
    (hf : range f = ν.support)
    (b : A.manifold ≃ Y) (hw : (Y : Set X) = f ⁻¹' Qᶜ) (hb : ∀ z, f (b z).val = A.immersion z) :
    range A.immersion = ν.support \ Q ∧
    ∀ z ∈ ν.support \ Q, Nat.card (A.immersion ⁻¹' {z}) = Nat.card (f ⁻¹' {z}) := by
  have hy {x : X} : x ∈ (Y : Set X) ↔ f x ∉ Q := by rw [hw]; rfl
  constructor
  · rw [← hf]
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨_, hb u⟩, (hb u) ▸ hy.mp (b u).property⟩
    rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨u, hu⟩ := b.surjective ⟨x, hy.mpr hx⟩
    exact ⟨u, (hb u).symm.trans (congrArg f (congrArg Subtype.val hu))⟩
  intro z hz
  let g : ↥(A.immersion ⁻¹' {z}) → ↥(f ⁻¹' {z}) := fun u ↦
    ⟨(b u.val).val, (hb u.val).trans u.property⟩
  refine Nat.card_congr (Equiv.ofBijective g ?_)
  constructor
  · exact fun _ _ hu ↦ Subtype.ext (b.injective (Subtype.ext (congrArg (fun x : ↥(f ⁻¹' {z}) ↦ x.val) hu)))
  intro x
  have hx : x.val ∈ Y := hy.mpr ((show f x.val = z from x.property).symm ▸ hz.2)
  obtain ⟨u, hu⟩ := b.surjective ⟨x.val, hx⟩
  have he : (b u).val = x.val := congrArg Subtype.val hu
  exact ⟨⟨u, (hb u).symm.trans ((congrArg f he).trans x.property)⟩, Subtype.ext he⟩

/-- The marked family representing a graph window also counts the exact
fibers of the filling and its projected cut atlas at all crossing points. -/
public theorem HasUniformSheetEstimates.atlas_disks [BorelSpace M]
    (h : HasUniformSheetEstimates S W θ p r s δ V)
    (hd : HasConcentricGraphDisks W p r t δ V)
    {Z : Set E} {τ : Z → SurfacePlane E} (hg : HasSurfaceTangentGraph W Z θ τ)
    (hm : surfaceVarifoldMass W = ν)
    (hf : range f = ν.support)
    (hθ : ∀ z ∈ ν.support \ Q, (Nat.card (f ⁻¹' {z}) : ℝ) = θ z)
    (b : A.manifold ≃ Y) (hw : (Y : Set X) = f ⁻¹' Qᶜ) (hb : ∀ z, f (b z).val = A.immersion z)
    (hr : 0 < r) (ht : 0 < t) (hs : t ≤ s/16) (hq : ball p t ⊆ Qᶜ) :
    HasAtlasGraphDisks W ν Q θ f A p r t δ V := by
  obtain ⟨hA, hcard⟩ := atlas_fibers hf b hw hb
  have hc := h.1.mono ht (by linarith) le_rfl
  refine ⟨hd, hq, ?_, ?_, ?_, ?_⟩
  · rw [← hm]
    ext B hB
    rw [Measure.restrict_apply hB, sum_apply]
    simp only [Measure.restrict_apply hB]
    exact hc.2.1.mass (hB.inter measurableSet_ball) inter_subset_right
  · rw [hA, ← hm, ← hd.2.1]
    exact Subset.antisymm (inter_subset_inter_left _ sdiff_subset)
      (fun _ hz ↦ ⟨⟨hz.1,hq hz.2⟩,hz.2⟩)
  · intro z hz
    have hz' : z ∈ ν.support \ Q := ⟨hz.1,hq hz.2⟩
    rw [hcard _ hz']
    exact ⟨hθ z hz', hθ z hz',
      (hc.2.2.2 _ hz.2).2 (hm.symm ▸ hz.1)⟩
  · intro y hy
    refine curvature_of_atlas_cover h ?_ hg hr y (ball_subset_ball hs hy)
    rw [hA, hm]
    exact sdiff_subset

end LeanGeometry.Ilmanen1995
