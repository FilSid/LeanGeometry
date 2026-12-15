module

public import LeanGeometry.Ilmanen1995.LabeledMaterialCuts
public import LeanGeometry.Ilmanen1995.VagueCompactness
public import LeanGeometry.Ilmanen1995.VagueLocalMassBounds
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts

/-! # Simultaneous extraction of all marked components with a positive exterior remainder -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal NNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E} {p : E}
    {a r b s : ℝ} {m : ℕ} {D : Set M}

variable {X : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {A : ℕ → Fin m → Set M} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {t : ℕ → ℝ}

private theorem extract_parts {ι : Type*} [Countable ι]
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (A : ℕ → ι → Set M) :
    ∃ (V : ι → Measure (SurfaceVarifoldPoint E)) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ j, (V j).Regular) ∧
      ∀ j, VagueMeasureTendsto (fun i ↦ (X (φ i)).partVarifold (A (φ i) j)) atTop (V j) := by
  apply exists_vague_subseq_of_uniform_compact_mass_countable
    (fun i j ↦ (X i).partVarifold (A i j))
  intro j K hK
  let := fun i ↦ (X i).isFiniteMeasureOnCompacts_varifold
  let : ∀ i, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (X i).varifold) :=
    fun i ↦ isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  obtain ⟨C,hC⟩ := hv.surfaceVarifoldMass.exists_uniform_compact_mass
    (hK.image continuous_fst) 0
  refine ⟨C,fun i ↦ (part_le K).trans ?_⟩
  specialize hC i
  rw [surfaceVarifoldMass,Measure.map_apply measurable_fst (hK.image continuous_fst).measurableSet]
    at hC
  exact (measure_mono (show K ⊆ Prod.fst ⁻¹' (Prod.fst '' K) from
    fun _ hq ↦ mem_image_of_mem _ hq)).trans hC

private theorem part_preimage (Y : ProperImmersedSurfaceSlice M E) (B : Set E)
    (hB : MeasurableSet B) :
    Y.partVarifold (Y.position ⁻¹' B) = Y.varifold.restrict (Prod.fst ⁻¹' B) := by
  let f := fun x ↦ (Y.position x,Y.tangentPlane x)
  have hf : Measurable f :=
    Y.proper.continuous.measurable.prodMk Y.continuous_tangentPlane.measurable
  exact (Measure.restrict_map hf (measurable_fst hB)).symm

private theorem total_of_parts [W.Regular] [∀ j, (V j).Regular]
    {R : Measure (SurfaceVarifoldPoint E)} [R.Regular]
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hc : ∀ j, VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop (V j))
    (ho : VagueMeasureTendsto
      (fun i ↦ (X i).varifold.restrict (Prod.fst ⁻¹' Metric.closedBall p (t i))ᶜ) atTop R) :
    (∑ j, V j) + R = W ∧ R (Prod.fst ⁻¹' Metric.ball p s) = 0 := by
  let hf : ∀ i j, IsFiniteMeasureOnCompacts ((X i).partVarifold (A i j)) :=
    fun _ _ ↦ part_finite
  let := fun i ↦ (X i).isFiniteMeasureOnCompacts_varifold
  let : IsFiniteMeasureOnCompacts (∑ j, V j) := by
    constructor
    intro K hK
    rw [sum_apply]
    exact ENNReal.sum_lt_top.mpr (fun _ _ ↦ hK.measure_lt_top)
  let : IsFiniteMeasureOnCompacts ((∑ j, V j) + R) := by
    constructor
    intro K hK
    rw [add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top,hK.measure_lt_top⟩
  constructor
  · refine VagueMeasureTendsto.unique ?_ hv
    intro f hfc hfk
    have hi {μ : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts μ] :
        Integrable f μ := hfc.integrable_of_hasCompactSupport hfk
    rw [integral_add_measure hi hi,integral_finsetSum_measure (fun _ _ ↦ hi)]
    refine ((tendsto_finsetSum _ (fun j _ ↦ hc j f hfc hfk)).add (ho f hfc hfk)).congr
      (fun i ↦ ?_)
    dsimp
    rw [← integral_finsetSum_measure (fun _ _ ↦ hi),(hl i).sum_partVarifold,
      ← integral_add_measure hi hi,
      Measure.restrict_add_restrict_compl (measurable_fst Metric.isClosed_closedBall.measurableSet)]
  · apply nonpos_iff_eq_zero.mp
    rw [(Metric.isOpen_ball.preimage continuous_fst).measure_eq_iSup_isCompact]
    refine iSup_le fun K ↦ iSup_le fun hk ↦ iSup_le fun hK ↦ ?_
    obtain ⟨u,hu,hsub⟩ := compact_in_limit_ball (p := p) (s := s) (hK.image continuous_fst)
      (image_subset_iff.mpr hk)
    refine (measure_mono (image_subset_iff.mp hsub)).trans ?_
    apply measure_open_le_of_vague_tendsto ho (Metric.isOpen_ball.preimage continuous_fst)
    filter_upwards [hts.eventually (Ioi_mem_nhds hu)] with i hi
    rw [Measure.restrict_apply (measurable_fst Metric.isOpen_ball.measurableSet),
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right_iff_subset.mpr (preimage_mono ((Metric.ball_subset_ball (le_of_lt (show u < t i from hi))).trans
        Metric.ball_subset_closedBall))),measure_empty]

/-- Extract all labeled components together. The remaining positive
measure is supported outside the limiting open ball. -/
public theorem IsComponentLabeling.exists_joint_limit [W.Regular]
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W) :
    ∃ (φ : ℕ → ℕ) (V : Fin m → Measure (SurfaceVarifoldPoint E))
        (R : Measure (SurfaceVarifoldPoint E)),
      StrictMono φ ∧ (∀ j, (V j).Regular) ∧ R.Regular ∧
      (∀ j, VagueMeasureTendsto (fun i ↦ (X (φ i)).partVarifold (A (φ i) j)) atTop (V j)) ∧
      (∑ j, V j) + R = W ∧ R (Prod.fst ⁻¹' Metric.ball p s) = 0 := by
  let B (i : ℕ) : Option (Fin m) → Set M
    | none => (X i).position ⁻¹' (Metric.closedBall p (t i))ᶜ
    | some j => A i j
  obtain ⟨Z,φ,hφ,hZ,hc⟩ := extract_parts hv B
  let V (j : Fin m) := Z (some j)
  let : ∀ j, (V j).Regular := fun j ↦ hZ (some j)
  let := hZ none
  have ho : VagueMeasureTendsto
      (fun i ↦ (X (φ i)).varifold.restrict (Prod.fst ⁻¹' Metric.closedBall p (t (φ i)))ᶜ)
      atTop (Z none) := by
    have hh := hc none
    simp only [B,part_preimage _ _ Metric.isClosed_closedBall.measurableSet.compl] at hh
    exact hh
  have hp : ∀ j, VagueMeasureTendsto
      (fun i ↦ (X (φ i)).partVarifold (A (φ i) j)) atTop (V j) := fun j ↦ hc (some j)
  exact ⟨φ,V,Z none,hφ,inferInstance,inferInstance,hp,total_of_parts
    (X := X ∘ φ) (A := A ∘ φ) (t := t ∘ φ) (hv.comp hφ.tendsto_atTop) (fun i ↦ hl (φ i))
    (hts.comp hφ.tendsto_atTop) hp ho⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
