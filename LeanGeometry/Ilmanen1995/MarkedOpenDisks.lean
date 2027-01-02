module

public import LeanGeometry.Ilmanen1995.QuantitativeSelection
public import LeanGeometry.Ilmanen1995.WindowDiskLabels
public import LeanGeometry.Ilmanen1995.PlaneSheetPowers
import Mathlib.Tactic.Positivity

/-! # Material open components and the estimates on the very same labels -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "coeff" => ((3 + 8192 * 4) * 67108864 : ℝ)

private theorem component_partition {M ι : Type*} [TopologicalSpace M] {D : ι → Set M}
    (ho : ∀ j, IsOpen (D j)) (hd : Pairwise (Disjoint on D))
    (hD : ∀ j, Nonempty (↥(D j) ≃ₜ ↥(ball (0:ℂ) 2))) {U : Set M}
    (hcov : (⋃ j, D j) = U) (j : ι) {x : M} (hx : x ∈ D j) :
    D j = connectedComponentIn U x := by
  obtain ⟨e⟩ := hD j
  have hc : IsPreconnected (D j) := by
    let : PreconnectedSpace (ball (0:ℂ) 2) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
    exact isPreconnected_iff_preconnectedSpace.mpr (e.symm.surjective.denseRange.preconnectedSpace
      e.symm.continuous)
  subst U
  refine (hc.subset_connectedComponentIn hx (subset_iUnion D j)).antisymm ?_
  let V := ⋃ k, ⋃ _ : k ≠ j, D k
  have hv : IsOpen V := isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ ho k
  have hi : Disjoint (D j) V := disjoint_iUnion_right.mpr fun k ↦
    disjoint_iUnion_right.mpr fun h ↦ hd (Ne.symm h)
  have hs : (⋃ k, D k) ⊆ D j ∪ V := by
    intro y hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp hy
    by_cases h : k = j
    · exact Or.inl (h ▸ hk)
    exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨h,hk⟩⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (ho j) hv hi
    ((connectedComponentIn_subset _ _).trans hs)
    ⟨x,mem_connectedComponentIn (mem_iUnion.mpr ⟨j,hx⟩),hx⟩

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {Λ ν : Measure E} {p y : E} {θ : E → ℝ} {Q : Set E} {f : X → E}
    {A : EmbeddedShrinkerChartAtlas E} {F : ℝ × M → E} {ρ : ℝ → Measure M}
    {k t : ℕ → ℝ} {D T C ε r : ℝ} {B : ℝ → ℝ}

/-- The open disks on each actual approximant. Components are taken in
material space, so their images may overlap for general immersions. -/
@[expose] public def IsOpenDiskPartition (X : ProperImmersedSurfaceSlice M E)
    (p : E) (u η : ℝ) {n : ℕ} (D : Fin n → Set M) : Prop :=
  Pairwise (Disjoint on D) ∧ (⋃ j, D j) = X.position ⁻¹' ball p u ∧
    (⋃ j, X.position '' D j) = range X.position ∩ ball p u ∧
    (∑ j, X.partVarifold (D j)) = X.varifold.restrict (Prod.fst ⁻¹' ball p u) ∧
    ∀ j, IsOpen (D j) ∧ IsEmbedding ((D j).domRestrict X.position) ∧
      Nonempty (↥(D j) ≃ₜ ↥(ball (0:ℂ) 2)) ∧
      Nonempty (↥(X.position '' D j) ≃ₜ ↥(ball (0:ℂ) 2)) ∧
      (∀ x ∈ D j, D j = connectedComponentIn (X.position ⁻¹' ball p u) x) ∧
      ∀ z ∈ closedBall p u, ∀ b ∈ Ioc (0:ℝ) u,
        (μHE[2] : Measure E).real (X.position '' D j ∩ ball z b) / (Real.pi*b^2) < 1+η

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]

omit [TopologicalSpace X] in
/-- Keep the material components, position-plane measures, Hausdorff
measures, total mass on the full limiting ball and the inner atlas together.
The linear estimate implies the power printed in (23) when it is defined. -/
public theorem HasMarkedGraphDisks.open_components
    (h : HasMarkedGraphDisks S W ν Q θ f A D p r ε)
    (hsel : HasGaussianBlowupSelection F ρ y T k t S W ν Λ C B)
    (hm : surfaceVarifoldMass W = ν) :
    ∃ n : ℕ, 0 < n ∧ n ≤ windowCountBound D ∧ ∃ s ∈ Ioo (r/4) (r/2),
      ∃ (V : Fin n → Measure (SurfaceVarifoldPoint E)) (φ : ℕ → ℕ)
        (u : ℕ → ℝ) (U : ℕ → Fin n → Set M),
      StrictMono φ ∧ Tendsto u atTop (𝓝 s) ∧
      (∀ i, u i ∈ Ioo (r/4) (r/2) ∧ IsOpenDiskPartition (S (φ i)) p (u i) (windowExcess D ε) (U i)) ∧
      (∀ j, VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (U i j)) atTop (V j)) ∧
      (∀ j, VagueMeasureTendsto (fun i ↦ (μHE[2] : Measure E).restrict
        ((S (φ i)).position '' U i j)) atTop (surfaceVarifoldMass (V j))) ∧
      (∑ j, V j) = W.restrict (Prod.fst ⁻¹' ball p s) ∧
      (∑ j, surfaceVarifoldMass (V j)) = ν.restrict (ball p s) ∧
      (∀ j, ∀ z ∈ ball p s, ∀ b ∈ Ioc (0:ℝ) s,
        (surfaceVarifoldMass (V j)).real (ball z b) / (Real.pi*b^2) ≤ 1+windowExcess D ε) ∧
      HasAtlasGraphDisks W ν Q θ f A p r (s/819200) (coeff*ε) V := by
  obtain ⟨_,n,hn,hn',s,hs,V,hseq,hlocal,hv,_,hg⟩ := h
  have hsm := hsel.1.2.2.2.1
  obtain ⟨φ,u,U,hφ,hu,hi,hv',hμ⟩ := hseq.open_window_labels
    (fun i ↦ (hsm i).2.2.2.2.1) (fun i ↦ (hsm i).2.2.2.2.2.1)
  refine ⟨n,hn,hn',s,hs,V,φ,u,U,hφ,hu,?_,hv',hμ,hv,?_,?_,hg⟩
  · intro i
    obtain ⟨hi',hd,hcov,hsum,hD⟩ := hi i
    refine ⟨hi',hd,hcov,?_,hsum,?_⟩
    · rw [← image_iUnion,hcov]
      exact image_preimage_eq_inter_range.trans (inter_comm _ _)
    intro j
    obtain ⟨ho,he,hU,hI,hb⟩ := hD j
    refine ⟨ho,he,hU,hI,fun _ hx ↦ component_partition (fun j ↦ (hD j).1) hd
      (fun j ↦ (hD j).2.2.1) hcov j hx,?_⟩
    intro z hz b hbb
    have hpos := hbb.1
    rw [div_lt_iff₀ (by positivity), ← mul_assoc, mul_comm (1 + _)]
    exact hb z hz b hbb
  · rw [← hm]
    ext Z hZ
    rw [sum_apply,Measure.restrict_apply hZ,surfaceVarifoldMass,Measure.map_apply measurable_fst
      (hZ.inter measurableSet_ball),preimage_inter,← Measure.restrict_apply (measurable_fst hZ),
      ← hv,sum_apply]
    simp only [surfaceVarifoldMass,Measure.map_apply measurable_fst hZ]
  intro j z hz b hb
  have hpos := hb.1
  rw [div_le_iff₀ (by positivity),← mul_assoc,mul_comm (1 + _)]
  exact (hlocal.2.2.1 j).1 z hz b hb

end LeanGeometry.Ilmanen1995
