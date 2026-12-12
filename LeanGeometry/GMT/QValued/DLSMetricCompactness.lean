module

public import LeanGeometry.GMT.QValued.MatchingTopology
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.NormNum

/-! # Strong compactness from scalar distance probes

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Theorem 0.8 and the compactness argument of Proposition 4.6, p. 60.
This module proves the metric step for all 1 ≤ p < ∞. The scalar compactness
input is separate. We diagonalize over countably many distance probes.
Properness reconstructs a pointwise limit, and uniform integrability of a
single probe upgrades the resulting convergence to strong Lᵖ convergence.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

/-- Diagonalize a countable family of successive extractions. Every eventual
property of the indices in a fixed row holds eventually on the diagonal. -/
private theorem diagonal_indices (next : ℕ → (ℕ → ℕ) → ℕ → ℕ)
    (hnext : ∀ i σ, StrictMono (next i σ)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ i, ∃ σ : ℕ → ℕ, ∀ P : ℕ → Prop,
      (∀ᶠ k in atTop, P (σ (next i σ k))) → ∀ᶠ k in atTop, P (d k) := by
  let row : ℕ → ℕ → ℕ := Nat.rec id (fun i σ => σ ∘ next i σ)
  have hs (i : ℕ) : StrictMono (row i) := by
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (hnext i (row i))
  let d (k : ℕ) := row k k
  have hd : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (hs k) ((Nat.lt_succ_self k).trans_le (hnext k (row k)).le_apply)
  refine ⟨d,hd,fun i => ⟨row i,fun P hP => ?_⟩⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hP
  have later (j : ℕ) (hj : i + 1 ≤ j) : ∀ k ≥ M, P (row j k) := by
    induction j, hj using Nat.le_induction with
    | base => exact hM
    | succ j _ ih =>
      intro k hk
      exact ih _ (hk.trans (hnext j (row j)).le_apply)
  filter_upwards [eventually_ge_atTop (i+1), eventually_ge_atTop M] with k hi hk
  exact later k hi k hk

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Each row initially gives strong convergence only. A further extraction
before taking the diagonal gives almost-everywhere convergence as well. -/
private theorem simultaneous_scalar_limits {p : ℝ≥0∞} (hone : 1 ≤ p)
    (v : ℕ → ℕ → X → ℝ)
    (hc : ∀ i (σ : ℕ → ℕ), ∃ (φ : ℕ → ℕ) (u : X → ℝ), StrictMono φ ∧ MemLp u p μ ∧
      Tendsto (fun k => eLpNorm (v i (σ (φ k)) - u) p μ) atTop (𝓝 0)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ i, ∃ u : X → ℝ, MemLp u p μ ∧
      Tendsto (fun k => eLpNorm (v i (d k) - u) p μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => v i (d k) x) atTop (𝓝 (u x)) := by
  have both (i : ℕ) (σ : ℕ → ℕ) :
      ∃ (φ : ℕ → ℕ) (u : X → ℝ), StrictMono φ ∧ MemLp u p μ ∧
        Tendsto (fun k => eLpNorm (v i (σ (φ k)) - u) p μ) atTop (𝓝 0) ∧
        ∀ᵐ x ∂μ, Tendsto (fun k => v i (σ (φ k)) x) atTop (𝓝 (u x)) := by
    obtain ⟨φ,u,hφ,hu,hlim⟩ := hc i σ
    have hm : TendstoInMeasure μ (fun k => v i (σ (φ k))) atTop u :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := p) (one_pos.trans_le hone).ne' hlim
    obtain ⟨ψ,hψ,hae⟩ := hm.exists_seq_tendsto_ae
    exact ⟨φ ∘ ψ,u,hφ.comp hψ,hu,hlim.comp hψ.tendsto_atTop,hae⟩
  choose φ u hφ hu hl ha using both
  obtain ⟨d,hd,hdiag⟩ := diagonal_indices φ hφ
  refine ⟨d,hd,fun i => ?_⟩
  obtain ⟨σ,hs⟩ := hdiag i
  refine ⟨u i σ,hu i σ,?_,?_⟩
  · intro s h
    exact hs (fun m => eLpNorm (v i m - u i σ) p μ ∈ s) (hl i σ h)
  · filter_upwards [ha i σ] with x hx
    intro s h
    exact hs (fun m => v i m x ∈ s) (hx h)

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y]

/-- A single bounded probe gives a cluster point. Distances to a dense
sequence then force the entire sequence to tend to that point. -/
private theorem point_limit_of_dense_probes (T : ℕ → Y) (hT : DenseRange T)
    (z : ℕ → Y) (u : ℕ → ℝ)
    (hu : ∀ i, Tendsto (fun k => dist (z k) (T i)) atTop (𝓝 (u i))) :
    ∃ y : Y, Tendsto z atTop (𝓝 y) := by
  have hb : ∀ᶠ k in atTop, z k ∈ closedBall (T 0) (u 0 + 1) :=
    ((hu 0).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  obtain ⟨y,_,φ,hφ,hy⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hb.frequently
  refine ⟨y,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i,hi⟩ := hT.exists_dist_lt y (half_pos hε)
  have he : u i = dist y (T i) :=
    tendsto_nhds_unique ((hu i).comp hφ.tendsto_atTop) (hy.dist tendsto_const_nhds)
  filter_upwards [(hu i).eventually (gt_mem_nhds (he.trans_lt hi))] with k hk
  exact (dist_triangle_right (z k) y (T i)).trans_lt (by simpa using add_lt_add hk hi)

variable [MeasurableSpace Y] [BorelSpace Y] [IsFiniteMeasure μ]

/-- The triangle inequality transfers uniform integrability from distances
to one fixed point to distances from the pointwise limit. -/
private theorem strong_limit_of_probe {p : ℝ≥0∞} (hone : 1 ≤ p) (htop : p ≠ ∞)
    (z : ℕ → X → Y) (hm : ∀ n, AEMeasurable (z n) μ)
    (F : X → Y) (hF : AEMeasurable F μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun n => z n x) atTop (𝓝 (F x)))
    (P : Y) (hP : ∀ n, MemLp (fun x => dist (z n x) P) p μ)
    (hFP : MemLp (fun x => dist (F x) P) p μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => dist (z n x) P - dist (F x) P) p μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => dist (z n x) (F x)) p μ) atTop (𝓝 0) := by
  let d (n : ℕ) (x : X) := dist (z n x) (F x)
  have hd (n : ℕ) : AEStronglyMeasurable (d n) μ := ((hm n).dist hF).aestronglyMeasurable
  have hu := unifIntegrable_of_tendsto_Lp hone htop hP hFP hlim
  have hu' : UnifIntegrable d p μ := by
    apply (hu.add (unifIntegrable_const hone htop hFP) hone).ae_mono hd
    intro n
    apply Eventually.of_forall
    intro x
    change ‖dist (z n x) (F x)‖ₑ ≤ ‖dist (z n x) P + dist (F x) P‖ₑ
    rw [enorm_le_iff_norm_le,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact dist_triangle_right _ _ _
  have hzero : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 ((0 : X → ℝ) x)) := by
    filter_upwards [hae] with x hx
    exact tendsto_iff_dist_tendsto_zero.mp hx
  simpa only [sub_zero] using
    tendsto_Lp_finite_of_tendsto_ae hone htop hd (MemLp.zero ..) hu' hzero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : ℕ}
attribute [local instance] matchingMetric
local instance matchingBorel (Q : ℕ) (E : Type*) [NormedAddCommGroup E] :
    MeasurableSpace (Sym E Q) := borel _

/-- For a sequence of unordered maps, strong Lᵖ subsequential compactness of
each scalar distance probe implies strong Lᵖ subsequential compactness in the
matching metric. The selected subsequence is independent of the probe. -/
theorem dls_metric_compactness_all {p : ℝ≥0∞} (hone : 1 ≤ p) (htop : p ≠ ∞)
    (f : ℕ → X → Sym E Q)
    (hm : ∀ n, AEMeasurable (f n) μ)
    (hlp : ∀ n T, MemLp (fun x => matchingDist (f n x) T) p μ)
    (hcompact : ∀ (σ : ℕ → ℕ) (T : Sym E Q), ∃ (φ : ℕ → ℕ) (u : X → ℝ),
      StrictMono φ ∧ MemLp u p μ ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (f (σ (φ k)) x) T - u x) p μ)
        atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (F : X → Sym E Q), StrictMono φ ∧ AEMeasurable F μ ∧
      (∀ T, MemLp (fun x => matchingDist (F x) T) p μ) ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (f (φ k) x) (F x)) p μ)
        atTop (𝓝 0) := by
  classical
  let : BorelSpace (Sym E Q) := ⟨rfl⟩
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
  let T := TopologicalSpace.denseSeq (Sym E Q)
  have hT : DenseRange T := TopologicalSpace.denseRange_denseSeq _
  let v (i n : ℕ) (x : X) := matchingDist (f n x) (T i)
  obtain ⟨φ,hφ,h⟩ := simultaneous_scalar_limits (μ := μ) hone v (fun i σ => hcompact σ (T i))
  choose u hu hl ha using h
  have hpt (x : X) (hx : ∀ i, Tendsto (fun k => v i (φ k) x) atTop (𝓝 (u i x))) :
      ∃ y, Tendsto (fun k => f (φ k) x) atTop (𝓝 y) :=
    point_limit_of_dense_probes T hT (fun k => f (φ k) x) (fun i => u i x) hx
  choose! F hF using hpt
  have hae : ∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (F x)) := by
    filter_upwards [ae_all_iff.mpr ha] with x hx using hF x hx
  have hmeas : AEMeasurable F μ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun k => hm (φ k)) hae
  have he : u 0 =ᵐ[μ] fun x => dist (F x) (T 0) := by
    filter_upwards [ha 0,hae] with x hx hy
    exact tendsto_nhds_unique hx (hy.dist tendsto_const_nhds)
  have h0 := (hu 0).ae_eq he
  refine ⟨φ,F,hφ,hmeas,?_,?_⟩
  · intro S
    have hc : MemLp (fun _ : X => dist (T 0) S) p μ := memLp_const _
    apply (h0.add hc).mono' (hmeas.dist aemeasurable_const).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖dist (F x) S‖ ≤ dist (F x) (T 0) + dist (T 0) S
    rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
    exact dist_triangle _ _ _
  · apply strong_limit_of_probe hone htop (fun k => f (φ k)) (fun k => hm (φ k)) F hmeas hae (T 0)
      (fun k => hlp (φ k) (T 0)) h0
    refine (hl 0).congr' (Eventually.of_forall fun k => eLpNorm_congr_ae ?_)
    filter_upwards [he] with x hx using congrArg (fun r => v 0 (φ k) x - r) hx

/-- For a sequence of unordered maps, strong L² subsequential compactness of
each scalar distance probe implies strong L² subsequential compactness in the
matching metric. The selected subsequence is independent of the probe. -/
theorem dls_metric_compactness (f : ℕ → X → Sym E Q)
    (hm : ∀ n, AEMeasurable (f n) μ)
    (hlp : ∀ n T, MemLp (fun x => matchingDist (f n x) T) 2 μ)
    (hcompact : ∀ (σ : ℕ → ℕ) (T : Sym E Q), ∃ (φ : ℕ → ℕ) (u : X → ℝ),
      StrictMono φ ∧ MemLp u 2 μ ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (f (σ (φ k)) x) T - u x) 2 μ)
        atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (F : X → Sym E Q), StrictMono φ ∧ AEMeasurable F μ ∧
      (∀ T, MemLp (fun x => matchingDist (F x) T) 2 μ) ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (f (φ k) x) (F x)) 2 μ)
        atTop (𝓝 0) :=
  dls_metric_compactness_all (by norm_num) (by norm_num) f hm hlp hcompact

end LeanGeometry.QValued
