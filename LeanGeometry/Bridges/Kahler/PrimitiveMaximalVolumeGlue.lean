module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeOverlap

/-! # Gluing positive-volume measures across maximal charts -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

/-- The measure on the manifold obtained from a maximal chart's density. -/
@[expose] noncomputable def maximalChartVolume (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (c : ℝ) : @Measure X (borel X) := by
  let _ : MeasurableSpace X := borel X
  let a := maximalEuclideanChart z
  exact ((volume.restrict a.target).withDensity (maximalVolumeWeight Ω z c)).map a.symm

/-- Maximal chart measures agree on the intersection of their domains. -/
theorem maximalChartVolume_overlap (Ω : PositiveVolume n X) (c : ℝ)
    {z u : OpenPartialHomeomorph X V(n)}
    (hz : z ∈ maximalAtlas I(n) ω X) (hu : u ∈ maximalAtlas I(n) ω X) :
    letI : MeasurableSpace X := borel X
    (maximalChartVolume Ω z c).restrict u.source =
      (maximalChartVolume Ω u c).restrict z.source := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let a := maximalEuclideanChart z
  let b := maximalEuclideanChart u
  let T := a.symm.trans b
  let F : E(n) → E(n) := T
  let νa := (volume.restrict a.target).withDensity (maximalVolumeWeight Ω z c)
  let νb := (volume.restrict b.target).withDensity (maximalVolumeWeight Ω u c)
  have ha : AEMeasurable a.symm νa :=
    (ContinuousOn.aemeasurable a.symm.continuousOn a.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hb : AEMeasurable b.symm νb :=
    (ContinuousOn.aemeasurable b.symm.continuousOn b.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  change (νa.map a.symm).restrict b.source = (νb.map b.symm).restrict a.source
  rw [Measure.restrict_map_of_aemeasurable ha b.open_source.measurableSet,
    Measure.restrict_map_of_aemeasurable hb a.open_source.measurableSet]
  have heqa : νa.restrict (a.symm ⁻¹' b.source) =
      (volume.restrict T.source).withDensity (maximalVolumeWeight Ω z c) := by
    dsimp only [νa]
    rw [restrict_withDensity', Measure.restrict_restrict' a.open_target.measurableSet]
    congr 2
    ext q
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_comm
  have heqb : νb.restrict (b.symm ⁻¹' a.source) =
      (volume.restrict T.target).withDensity (maximalVolumeWeight Ω u c) := by
    dsimp only [νb]
    rw [restrict_withDensity', Measure.restrict_restrict' b.open_target.measurableSet]
    congr 2
    ext q
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_comm
  rw [heqa, heqb]
  let ν := (volume.restrict T.source).withDensity (maximalVolumeWeight Ω z c)
  have hT : AEMeasurable F ν :=
    (ContinuousOn.aemeasurable T.continuousOn T.open_source.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hmap : ν.map F = (volume.restrict T.target).withDensity (maximalVolumeWeight Ω u c) :=
    maximalVolumeWeight_transition Ω c hz hu
  have hbs : AEMeasurable b.symm (ν.map F) := by
    rw [hmap]
    exact (ContinuousOn.aemeasurable (b.symm.continuousOn.mono (by
      intro q hq
      exact hq.1)) T.open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← hmap, hbs.map_map_of_aemeasurable hT]
  apply Measure.map_congr
  have hs : ∀ᵐ q ∂ν, q ∈ T.source :=
    (ae_restrict_mem T.open_source.measurableSet).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hs] with q hq
  have hq' : q ∈ a.target ∧ a.symm q ∈ b.source := hq
  exact (b.left_inv hq'.2).symm

end LeanGeometry.Kahler
