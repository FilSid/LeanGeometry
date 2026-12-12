module

public import LeanGeometry.GMT.QValued.MatchingTopology
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import LeanGeometry.GMT.QValued.Sobolev
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Reconstructing a Q-valued boundary trace from distance traces

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Definition 0.7 and §2.2. For almost every boundary point, the limits of
a countable dense family of probes determine one unordered configuration.
The filters are abstract, so the analytic existence of scalar boundary
limits and the choice of surface measure are separate questions.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Filter MeasureTheory Set Metric Topology

/-- If all distances to one dense family have finite limits along a
nontrivial filter, properness gives convergence of the map itself. -/
theorem dls_filter_limit_of_dense_probes {X Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {L : Filter X} [L.NeBot] (T : ℕ → Y) (hT : DenseRange T) (f : X → Y) (a : ℕ → ℝ)
    (ha : ∀ i, Tendsto (fun x => dist (f x) (T i)) L (𝓝 (a i))) :
    ∃ y, Tendsto f L (𝓝 y) := by
  have hb : ∀ᶠ x in L, f x ∈ closedBall (T 0) (a 0 + 1) :=
    ((ha 0).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall _ _).exists_mapClusterPt_of_frequently hb.frequently
  have he (i : ℕ) : a i = dist y (T i) := by
    let : (𝓝 y ⊓ map f L).NeBot := hy
    have hmap : Tendsto (fun z => dist z (T i)) (map f L) (𝓝 (a i)) :=
      tendsto_map'_iff.mpr (ha i)
    have hct : Tendsto (fun z => dist z (T i)) (𝓝 y) (𝓝 (dist y (T i))) :=
      tendsto_id.dist tendsto_const_nhds
    exact tendsto_nhds_unique (hmap.mono_left inf_le_right) (hct.mono_left inf_le_left)
  refine ⟨y, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hT.exists_dist_lt y (half_pos hε)
  filter_upwards [(ha i).eventually (gt_mem_nhds ((he i).trans_lt hi))] with x hx
  exact (dist_triangle_right (f x) y (T i)).trans_lt (by simpa using add_lt_add hx hi)

/-- In a proper metric space, a countable dense family of measurable
distance probes detects measurability up to null sets. -/
theorem dls_aemeasurable_of_dense_probes {X Y : Type*} [MeasurableSpace X]
    [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure X}
    (T : ℕ → Y) (hT : DenseRange T) (g : X → Y)
    (hg : ∀ i, AEMeasurable (fun y => dist (g y) (T i)) ν) : AEMeasurable g ν := by
  let P (z : Y) (i : ℕ) := dist z (T i)
  have hc : Continuous P := continuous_pi fun _ => continuous_id.dist continuous_const
  have hinj : Function.Injective P := by
    intro u v he
    have h := hT.induction_on (p := fun z => dist u z = dist v z) v
      (isClosed_eq (continuous_const.dist continuous_id) (continuous_const.dist continuous_id))
      (fun i => congrFun he i)
    exact dist_eq_zero.mp (h.trans (dist_self _))
  apply (hc.measurableEmbedding hinj).aemeasurable_comp_iff.mp
  exact AEMeasurable.of_eval hg

attribute [local instance] matchingMetric
local instance reconstructionMatchingBorel (Q : ℕ) (E : Type*) [NormedAddCommGroup E] :
    MeasurableSpace (Sym E Q) := borel _

/-- Scalar probe limits in Lᵖ give a single measurable trace with
almost-everywhere convergence of the original Q-valued map. Each probe
may have its own exceptional set. No countability of the filters or
finiteness of the measure is required. -/
theorem dls_boundary_reconstruction_all {p : ENNReal} {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ν : Measure (Source m)) (L : Source m → Filter (Source m))
    (hL : ∀ᵐ y ∂ν, (L y).NeBot) (f : Source m → Sym E Q)
    (hf : ∀ T : Sym E Q, ∃ a : Source m → ℝ, MemLp a p ν ∧
      ∀ᵐ y ∂ν, Tendsto (fun x => matchingDist (f x) T) (L y) (𝓝 (a y))) :
    ∃ g : Source m → Sym E Q, AEMeasurable g ν ∧
      (∀ T : Sym E Q, MemLp (fun y => matchingDist (g y) T) p ν) ∧
      ∀ᵐ y ∂ν, Tendsto f (L y) (𝓝 (g y)) := by
  classical
  let : BorelSpace (Sym E Q) := ⟨rfl⟩
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
  let T := TopologicalSpace.denseSeq (Sym E Q)
  have hT : DenseRange T := TopologicalSpace.denseRange_denseSeq _
  choose a ha ht using hf
  have hp (y : Source m) (h : (L y).NeBot)
      (hy : ∀ i, Tendsto (fun x => matchingDist (f x) (T i)) (L y) (𝓝 (a (T i) y))) :
      ∃ z, Tendsto f (L y) (𝓝 z) :=
    dls_filter_limit_of_dense_probes T hT f (fun i => a (T i) y) hy
  choose! g hg using hp
  have hlim : ∀ᵐ y ∂ν, Tendsto f (L y) (𝓝 (g y)) := by
    filter_upwards [hL, ae_all_iff.mpr (fun i => ht (T i))] with y h hy using hg y h hy
  have hmem (S : Sym E Q) : MemLp (fun y => matchingDist (g y) S) p ν := by
    apply (ha S).ae_eq
    filter_upwards [hL, hlim, ht S] with y h hy hyS
    exact tendsto_nhds_unique hyS (hy.dist (tendsto_const_nhds (x := S)))
  exact ⟨g, dls_aemeasurable_of_dense_probes T hT g (fun i => (hmem (T i)).aemeasurable), hmem, hlim⟩

/-- The L² specialization for Dirichlet energy, with the original argument order. -/
theorem dls_boundary_reconstruction {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ν : Measure (Source m)) (L : Source m → Filter (Source m))
    (hL : ∀ᵐ y ∂ν, (L y).NeBot) (f : Source m → Sym E Q)
    (hf : ∀ T : Sym E Q, ∃ a : Source m → ℝ, MemLp a 2 ν ∧
      ∀ᵐ y ∂ν, Tendsto (fun x => matchingDist (f x) T) (L y) (𝓝 (a y))) :
    ∃ g : Source m → Sym E Q, AEMeasurable g ν ∧
      (∀ T : Sym E Q, MemLp (fun y => matchingDist (g y) T) 2 ν) ∧
      ∀ᵐ y ∂ν, Tendsto f (L y) (𝓝 (g y)) :=
  dls_boundary_reconstruction_all (p := 2) ν L hL f hf

end LeanGeometry.QValued
