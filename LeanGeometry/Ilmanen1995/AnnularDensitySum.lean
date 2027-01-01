module

public import LeanGeometry.Ilmanen1995.AnnularDensityAt
public import LeanGeometry.Ilmanen1995.BranchIndexPersistence
import LeanGeometry.Ilmanen1995.AnnularEndDecomposition

/-! # Area-density addition and the annular material components -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {r : ℝ} {q : E} {μ : Measure E}

/-- Count the material points either on the range or in its parametrization. -/
public theorem EmbeddedShrinkerChartAtlas.regionMeasure_range
    (A : EmbeddedShrinkerChartAtlas E) {X : Type*} {u : X → A.manifold} (hu : Injective u) :
    A.regionMeasure (range u) = (μHE[2] : Measure E).withDensity
      (fun z ↦ (Nat.card ↥((A.immersion ∘ u) ⁻¹' {z}) : ℝ≥0∞)) := by
  unfold regionMeasure
  congr 1
  funext z
  have h : BijOn u ((A.immersion ∘ u) ⁻¹' {z}) (range u ∩ A.immersion ⁻¹' {z}) := by
    refine ⟨fun a ha ↦ ⟨mem_range_self _,ha⟩,hu.injOn,?_⟩
    rintro _ ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,ha,rfl⟩
  rw [Nat.card_congr (h.equiv u)]

/-- Summing densities uses only a finite material decomposition
on a single punctured ball. No separation of ambient images is needed. -/
public theorem EmbeddedShrinkerChartAtlas.tendsto_sum_region_density
    (A : EmbeddedShrinkerChartAtlas E) (hr : 0 < r) (hq : μ {q} = 0)
    (U : Fin n → Set A.manifold) (κ : Fin n → ℕ)
    (hm : μ.restrict (ball q r \ {q}) = ∑ i, A.regionMeasure (U i))
    (hf : ∀ i, A.regionMass (U i) ≠ ⊤)
    (hl : ∀ i, Tendsto (A.regionDensityRatio (U i) q) (𝓝[>] 0) (𝓝 (κ i : ℝ))) :
    Tendsto (fun s ↦ μ.real (ball q s) / (Real.pi * s^2))
      (𝓝[>] 0) (𝓝 ((∑ i, κ i : ℕ) : ℝ)) := by
  rw [Nat.cast_sum]
  apply (tendsto_finsetSum Finset.univ (fun i _ ↦ hl i)).congr'
  filter_upwards [Ioc_mem_nhdsGT hr] with s hs
  have hfin (i : Fin n) : A.regionMeasure (U i) (ball q s) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) (lt_top_iff_ne_top.mpr (hf i))).ne
  have he : μ (ball q s) = ∑ i, A.regionMeasure (U i) (ball q s) := by
    rw [← Measure.sum_fintype] at hm
    have h := congrArg (fun m : Measure E ↦ m (ball q s)) hm
    rwa [Measure.restrict_apply measurableSet_ball,← inter_sdiff_assoc,
      inter_eq_left.mpr (ball_subset_ball hs.2),measure_sdiff_null hq,
      Measure.sum_apply _ measurableSet_ball,tsum_fintype] at h
  simp only [regionDensityRatio,Measure.real,he,ENNReal.toReal_sum (fun i _ ↦ hfin i),
    Finset.sum_div]

/-- Each of the actual annuli is a full connected component, since the
other annuli are open as well. -/
public theorem radial_annulus_component {X : Type*} [TopologicalSpace X]
    {ψ : Fin n → 𝔻* → X} {S : Set X} (he : ∀ i, IsOpenEmbedding (ψ i))
    (hp : Pairwise fun i j ↦ Disjoint (range (ψ i)) (range (ψ j)))
    (hc : S = ⋃ i, range (ψ i)) (i : Fin n) :
    ∃ x ∈ S, range (ψ i) = connectedComponentIn S x := by
  have : PreconnectedSpace 𝔻* := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_puncturedBall_complex zero_lt_one)
  let z : 𝔻* := ⟨1/2,by
    rw [Set.mem_sdiff,mem_ball,dist_zero_right]
    norm_num⟩
  let V := ⋃ j, ⋃ (_ : j ≠ i), range (ψ j)
  have hv : IsOpen V := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (he j).isOpen_range
  have hd : Disjoint (range (ψ i)) V := by
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨j,hji,hj⟩ := mem_iUnion₂.mp hx'
    exact disjoint_left.mp (hp hji) hj hx
  have hsub : range (ψ i) ⊆ S := hc.symm ▸ subset_iUnion (fun j ↦ range (ψ j)) i
  have hcover : S ⊆ range (ψ i) ∪ V := by
    rw [hc]
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    exact Or.inr (mem_iUnion₂.mpr ⟨j,h,hj⟩)
  have hz : ψ i z ∈ range (ψ i) := mem_range_self _
  refine ⟨ψ i z,hsub hz,Subset.antisymm
    ((isPreconnected_range (he i).continuous).subset_connectedComponentIn hz hsub) ?_⟩
  exact (isPreconnected_connectedComponentIn.subset_or_subset (he i).isOpen_range hv hd
    ((connectedComponentIn_subset _ _).trans hcover)).resolve_right fun h ↦
      disjoint_left.mp hd hz (h (mem_connectedComponentIn (hsub hz)))

end LeanGeometry.Ilmanen1995
