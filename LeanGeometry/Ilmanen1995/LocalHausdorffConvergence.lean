module

public import LeanGeometry.Ilmanen1995.VagueLocalMassBounds
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! # Local convergence of closed sets under vague convergence -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology Metric
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X]

/-- Local Hausdorff convergence. Points in the compact observation window
are tested against the entire opposite set, in both directions. This
allows the limit to be empty when the sets escape every compact. -/
@[expose] public def TendstoLocallyHausdorff (A : ℕ → Set X) (B : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    K ∩ A j ⊆ thickening ε B ∧ K ∩ B ⊆ thickening ε (A j)

private theorem compact_uniform {A D : ℕ → Set X} (B : Set X)
    (hu : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ z : ℕ → X,
      (∀ i, z i ∈ A (φ i)) → ∀ x, Tendsto z atTop (𝓝 x) → x ∈ B)
    (hl : ∀ x ∈ B, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (ball x ε ∩ D j).Nonempty)
    {K : Set X} (hk : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, K ∩ A j ⊆ thickening ε (D j) := by
  by_contra hn
  choose φ hφ hfail using frequently_atTop.mp (not_eventually.mp hn)
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  choose z hz hz' using fun i ↦ not_subset.mp (hfail i)
  obtain ⟨x,_,ψ,hψ,hx⟩ := hk.tendsto_subseq (x := z) (fun i ↦ (hz i).1)
  have hφψ := ht.comp hψ.tendsto_atTop
  have hb := hu (φ ∘ ψ) hφψ _ (fun i ↦ (hz (ψ i)).2) x hx
  obtain ⟨j,hj,y,hy,hy'⟩ := ((hx.eventually (ball_mem_nhds x (half_pos hε))).and
    (hφψ.eventually (hl x hb _ (half_pos hε)))).exists
  apply hz' (ψ j)
  refine mem_thickening_iff.mpr ⟨y,hy',?_⟩
  have hj' : dist (z (ψ j)) x < ε/2 := hj
  have hyx : dist y x < ε/2 := hy
  linarith [dist_triangle (z (ψ j)) x y,dist_comm x y]

/-- A sequential upper support bound suffices under vague convergence.
The lower bound follows from positive mass on each open ball. -/
public theorem VagueMeasureTendsto.tendstoLocallyHausdorff
    [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → Measure X} {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    (h : VagueMeasureTendsto μ atTop ν)
    (hu : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ z : ℕ → X,
      (∀ i, z i ∈ (μ (φ i)).support) → ∀ x, Tendsto z atTop (𝓝 x) → x ∈ ν.support) :
    TendstoLocallyHausdorff (fun j ↦ (μ j).support) ν.support := by
  intro K hk ε hε
  refine (compact_uniform (A := fun j ↦ (μ j).support) (D := fun _ ↦ ν.support)
    ν.support hu ?_ hk hε).and
    (compact_uniform (A := fun _ ↦ ν.support) (D := fun j ↦ (μ j).support)
      ν.support ?_ (fun _ hx _ hδ ↦ h.eventually_support_meets_ball hx hδ) hk hε)
  · exact fun x hx δ hδ ↦ Eventually.of_forall fun _ ↦ ⟨x,mem_ball_self hδ,hx⟩
  · exact fun _ _ _ hz _ ht ↦ Measure.isClosed_support.mem_of_tendsto ht (Eventually.of_forall hz)

end LeanGeometry.Ilmanen1995
