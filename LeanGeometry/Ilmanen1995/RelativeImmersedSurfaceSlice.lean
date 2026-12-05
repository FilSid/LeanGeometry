module

public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
public import LeanGeometry.Ilmanen1995.RelativeProperCutGraph
import LeanGeometry.Ilmanen1995.MaterialKernelCompactMass

/-! # A smooth material immersion proper into its open ambient ball -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same chart data and induced area as a proper material slice, with
properness relative to the original Euclidean open ball. -/
public structure RelativeImmersedSurfaceSlice (M E : Type*) [TopologicalSpace M]
    [ChartedSpace Plane M] [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) (R : ℝ) where
  charts : ℕ → OpenPartialHomeomorph M Plane
  inverse : ℕ → Plane → M
  cover : ∀ x, ∃ i, x ∈ (charts i).source
  immersion : M → Metric.ball y R
  proper : IsProperMap immersion
  chartSmooth : ∀ i, ContMDiffOn IP IP ∞ (charts i).symm (charts i).target
  inverseMeasurable : ∀ i, Measurable (inverse i)
  inverse_eq : ∀ i, EqOn (inverse i) (charts i).symm (charts i).target
  transitions : ∀ i j, ContDiffOn ℝ 2 ((charts i).symm.trans (charts j))
    ((charts i).symm.trans (charts j)).source
  smooth : ∀ i, ContDiffOn ℝ 3 ((fun x ↦ (immersion x : E)) ∘ inverse i) (charts i).target
  frameIndependent : ∀ i z, z ∈ (charts i).target →
    LinearIndependent ℝ (fun j ↦ fderiv ℝ ((fun x ↦ (immersion x : E)) ∘ inverse i) z (frame j))
  area : Measure M
  area_compact_finite : IsFiniteMeasureOnCompacts area
  area_chart : ∀ i, area.restrict (charts i).source =
    (volume.withDensity (coareaAreaDensity ((fun x ↦ (immersion x : E)) ∘ inverse i)
      (charts i).target)).map (inverse i)

namespace RelativeImmersedSurfaceSlice

variable {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

/-- The original position is Euclidean, even though properness is relative. -/
@[expose] public def position (x : M) : E := S.immersion x

public theorem continuous_position : Continuous S.position :=
  continuous_subtype_val.comp S.proper.continuous

public theorem image_position_subset_ball : range S.position ⊆ Metric.ball y R :=
  range_subset_iff.mpr fun x ↦ (S.immersion x).property

/-- Properness into the outer open ball supplies the actual compact closed
cuts strictly inside it. -/
public theorem isCompact_preimage_closedBall [FiniteDimensional ℝ E]
    {r : ℝ} (hrR : r < R) :
    IsCompact (S.position ⁻¹' Metric.closedBall y r) :=
  S.proper.isCompact_preimage (IsInducing.subtypeVal.isCompact_preimage'
    (isCompact_closedBall _ _) ((Metric.closedBall_subset_ball hrR).trans_eq Subtype.range_coe.symm))

/-- In any native chart, dropping the auxiliary height recovers the
original immersion, so the graph preserves rank. -/
public theorem graphFrameIndependent {a : ℝ} (hR : 0 < R) (i : ℕ)
    {z : Plane} (hz : z ∈ (S.charts i).target) :
    LinearIndependent ℝ
      (fun j ↦ fderiv ℝ ((relativeCutGraph y a R ∘ S.position) ∘ S.inverse i) z (frame j)) := by
  let X := S.position ∘ S.inverse i
  let Y := (relativeCutGraph y a R ∘ S.position) ∘ S.inverse i
  let P := WithLp.fstL 2 ℝ E ℝ
  have hY : ContDiffOn ℝ 3 Y (S.charts i).target :=
    (contDiffOn_relativeCutGraph y a R hR).comp (S.smooth i) (fun w _ ↦ (S.immersion (S.inverse i w)).property)
  have hY' : DifferentiableAt ℝ Y z :=
    (hY.differentiableOn (by decide)).differentiableAt ((S.charts i).open_target.mem_nhds hz)
  have hPX : P ∘ Y = X := rfl
  have hD : ∀ v, P (fderiv ℝ Y z v) = fderiv ℝ X z v := by
    intro v
    rw [← hPX]
    exact (DFunLike.congr_fun (P.hasFDerivAt.comp z hY'.hasFDerivAt).fderiv v).symm
  apply LinearIndependent.of_comp P.toLinearMap
  change LinearIndependent ℝ (fun j ↦ P (fderiv ℝ Y z (frame j)))
  have hLI : LinearIndependent ℝ (fun j ↦ fderiv ℝ X z (frame j)) :=
    S.frameIndependent i z hz
  simpa only [hD] using hLI

set_option maxHeartbeats 900000 in
/-- Produce the auxiliary proper slice with the exact original material
charts. It will be used only on compact cuts where the height vanishes
on an open neighborhood. -/
public theorem exists_properCutGraphSlice [T2Space M] [BorelSpace M] [LocallyCompactSpace M]
    [FiniteDimensional ℝ E] {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    ∃ T : ProperImmersedSurfaceSlice M (WithLp 2 (E × ℝ)),
      T.position = relativeCutGraph y a R ∘ S.position ∧
      T.charts = S.charts ∧ T.inverse = S.inverse ∧
      (∀ i, ContDiffOn ℝ 3 (T.position ∘ T.inverse i) (T.charts i).target) := by
  let X := relativeCutGraph y a R ∘ S.position
  have hX (i : ℕ) : ContDiffOn ℝ 3 (X ∘ S.inverse i) (S.charts i).target :=
    (contDiffOn_relativeCutGraph y a R (ha.trans_lt haR)).comp (S.smooth i)
      (fun z _ ↦ (S.immersion (S.inverse i z)).property)
  have hF (i : ℕ) : ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ X (S.inverse i z.2))
      ((univ : Set ℝ) ×ˢ (S.charts i).target) :=
    ((hX i).of_le (by decide)).comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2)
  have hCover : (⋃ i, (S.charts i).source) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (S.cover x)
  obtain ⟨μ,_,hChart,hMass⟩ := exists_material_gramArea_kernel_restrict_compactMass isOpen_univ
    S.charts hCover (fun i j ↦ (S.transitions i j).of_le (by decide))
    S.inverse S.inverseMeasurable S.inverse_eq (fun (_,x) ↦ X x) hF
  let T : ProperImmersedSurfaceSlice M (WithLp 2 (E × ℝ)) :=
    { charts := S.charts
      inverse := S.inverse
      cover := S.cover
      position := X
      proper := isProperMap_relativeCutGraph ha haR S.proper
      chartSmooth := S.chartSmooth
      inverseMeasurable := S.inverseMeasurable
      inverse_eq := S.inverse_eq
      transitions := S.transitions
      smooth := fun i ↦ (hX i).of_le (by decide)
      frameIndependent := fun i _ hz ↦ S.graphFrameIndependent (a := a) (ha.trans_lt haR) i hz
      area := μ 0
      area_compact_finite := isFiniteMeasureOnCompacts_of_uniform_material_mass hMass (mem_univ (0 : ℝ))
      area_chart := hChart 0 (mem_univ _) }
  exact ⟨T,rfl,rfl,rfl,hX⟩

end RelativeImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
