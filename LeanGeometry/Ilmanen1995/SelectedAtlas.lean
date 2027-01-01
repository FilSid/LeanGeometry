module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
public import LeanGeometry.Ilmanen1995.SecondCountableManifoldShrink
import all LeanGeometry.Ilmanen1995.AtlasMaterialCoverage

/-! # Keeping the regular atlas on the final projected subsequence

Restriction of the component labels preserves overlap in both directions.
The reverse implication uses the material points approaching each sheet:
distinct labels cannot become equal on an empty neighborhood on a subsequence.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

namespace UnconditionalShrinkerAtlasData

/-- After restricting the material slices to the projection indices, the
same gluing data work on the entire sequence, with identity diagonal. -/
@[expose] public def onProjectedSequence (H : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {j : ℕ → ℕ} (hj : StrictMono j) :
    UnconditionalShrinkerAtlasData M E (S ∘ (H.diag ∘ j)) W ν θ Q where
  diag := id
  strictMono_diag := strictMono_id
  atlas := H.atlas
  range_eq := H.range_eq
  fiber_finite := H.fiber_finite
  fiber_mult := H.fiber_mult
  isCompact_preimage := H.isCompact_preimage
  compSet i n := H.compSet i (j n)
  tailIdx := H.tailIdx
  sheetVarifold := H.sheetVarifold
  D_eq_support := H.D_eq_support
  tendsto_compSet i := by
    have hv : VagueMeasureTendsto
        (fun k ↦ (S (H.diag k)).partVarifold (H.compSet i k)) atTop (H.sheetVarifold i) := by
      intro f hf hc
      rw [← tendsto_add_atTop_iff_nat (H.tailIdx i)]
      simpa only [Nat.add_comm] using H.tendsto_compSet i f hf hc
    have ha : StrictMono (fun n ↦ H.tailIdx i + n) := fun _ _ h ↦ Nat.add_lt_add_left h _
    exact hv.comp (hj.comp ha).tendsto_atTop
  O_iff_local_eq i l z := by
    constructor
    · intro hz
      obtain ⟨hmem,r,hr,hb,he⟩ := (H.O_iff_local_eq i l z).mp hz
      exact ⟨hmem,r,hr,hb,hj.tendsto_atTop.eventually he⟩
    rintro ⟨hmem,r,hr,_,he⟩
    by_contra hn
    obtain ⟨s,hs,hd⟩ := H.O_compl_eventually_disjoint i l z hmem hn
    have hh := H.eventually_sheet_hits i hmem.1 (lt_min hr hs)
    obtain ⟨n, hn, hd', x, hi, hx⟩ :=
      (he.and (hj.tendsto_atTop.eventually (hd.and hh))).exists
    have hx' : x ∈ H.compSet l (j n) ∩ (S (H.diag (j n))).position ⁻¹' ball z r := by
      simp only [Function.comp_apply, id_eq] at hn
      rw [← hn]
      exact ⟨hi,ball_subset_ball (min_le_left ..) hx⟩
    exact Set.notMem_empty x (hd' ▸
      (show x ∈ H.compSet i (j n) ∩ H.compSet l (j n) ∩ (S (H.diag (j n))).position ⁻¹' ball z s
        from ⟨⟨hi,hx'.1⟩,ball_subset_ball (min_le_right ..) hx⟩))
  O_imp_area_lower i l z hz := by
    obtain ⟨r,hr,hb,he⟩ := H.O_imp_area_lower i l z hz
    exact ⟨r,hr,hb,hj.tendsto_atTop.eventually he⟩
  smooth_graph_at := H.smooth_graph_at
  eventually_embedded_compSet i := by
    obtain ⟨r,hr,he⟩ := H.eventually_embedded_compSet i
    exact ⟨r,hr,hj.tendsto_atTop.eventually he⟩
  O_compl_eventually_disjoint i l z hz hn := by
    obtain ⟨r,hr,he⟩ := H.O_compl_eventually_disjoint i l z hz hn
    exact ⟨r,hr,hj.tendsto_atTop.eventually he⟩

end UnconditionalShrinkerAtlasData


/-- A single smooth model of the original material carries the gluing
data for the actual selected slices, without a further change of indices. -/
@[expose] public def HasSelectedAtlas (S : ℕ → ProperImmersedSurfaceSlice M E)
    (W : Measure (SurfaceVarifoldPoint E)) (ν : ℝ → Measure E) (θ : E → ℝ)
    (Q : Set E) (A : EmbeddedShrinkerChartAtlas E) : Prop :=
  ∃ (M₀ : Type) (_ : TopologicalSpace M₀) (_ : T2Space M₀)
    (_ : SecondCountableTopology M₀) (_ : ChartedSpace Plane M₀)
    (_ : IsManifold IP ∞ M₀) (_ : MeasurableSpace M₀) (_ : BorelSpace M₀)
    (_ : Nonempty M₀) (e : Diffeomorph IP IP M₀ M ∞)
    (H : UnconditionalShrinkerAtlasData M₀ E (fun n ↦ (S n).pullback e) W ν θ Q),
      H.atlas = A ∧ H.diag = id

end LeanGeometry.Ilmanen1995
