module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeChange
import LeanGeometry.Bridges.Kahler.DirectImageGluing

/-! # Recovering coordinate changes from a measure

On overlapping coordinate domains the local pushforwards are related by
the transition map. For continuous densities this forces the pointwise
Jacobian law. No reference volume on the manifold is required.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Function Filter Set
open scoped ENNReal Topology

section

variable {X A B : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    {ν : Measure X}

private theorem aemeasurable_of_ae_mem_source (a : OpenPartialHomeomorph X A)
    (ha : ∀ᵐ x ∂ν, x ∈ a.source) : AEMeasurable a ν := by
  have h := a.continuousOn.aemeasurable (μ := ν) a.open_source.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem ha] at h

/-- A measure supported almost everywhere in the source of a chart
can be recovered from its local pushforward by the inverse chart. -/
theorem map_symm_map_of_ae_mem_source (a : OpenPartialHomeomorph X A)
    (ha : ∀ᵐ x ∂ν, x ∈ a.source) : (ν.map a).map a.symm = ν := by
  have hm := aemeasurable_of_ae_mem_source a ha
  have hi : ∀ᵐ y ∂ν.map a, y ∈ a.symm.source :=
    (ae_map_iff hm a.open_target.measurableSet).mpr (ha.mono fun _ hx ↦ a.map_source hx)
  rw [(aemeasurable_of_ae_mem_source a.symm hi).map_map_of_aemeasurable hm]
  exact (Measure.map_congr (g := id) (ha.mono fun _ hx ↦ a.left_inv hx)).trans Measure.map_id

omit [MeasurableSpace B] [BorelSpace B] in
private theorem restrict_map_transition_source (ν : Measure X)
    (a : OpenPartialHomeomorph X A) (b : OpenPartialHomeomorph X B) :
    ((ν.restrict a.source).map a).restrict (a.symm.trans b).source =
      (ν.restrict (a.source ∩ b.source)).map a := by
  have hm := a.continuousOn.aemeasurable (μ := ν) a.open_source.measurableSet
  rw [Measure.restrict_map_of_aemeasurable hm (a.symm.trans b).open_source.measurableSet,
    Measure.restrict_restrict' a.open_source.measurableSet]
  have he : a ⁻¹' (a.symm.trans b).source ∩ a.source = a.source ∩ b.source := by
    ext x
    change ((a x ∈ a.target ∧ a.symm (a x) ∈ b.source) ∧ x ∈ a.source) ↔ _
    constructor
    · rintro ⟨⟨_,h⟩,hx⟩
      exact ⟨hx, (a.left_inv hx) ▸ h⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨a.map_source hx, by rwa [a.left_inv hx]⟩,hx⟩
  rw [he]

/-- The chart measures arising from a single measure are related on
the entire overlap by the coordinate transition. -/
theorem map_transition_of_restrict_map (ν : Measure X)
    (a : OpenPartialHomeomorph X A) (b : OpenPartialHomeomorph X B) :
    let T := a.symm.trans b
    (((ν.restrict a.source).map a).restrict T.source).map T =
      ((ν.restrict b.source).map b).restrict T.target := by
  let T := a.symm.trans b
  have h₁ := restrict_map_transition_source ν a b
  have h₂ := restrict_map_transition_source ν b a
  change _ = ((ν.restrict b.source).map b).restrict (b.symm.trans a).source
  rw [h₂, inter_comm b.source, h₁]
  have ha : AEMeasurable a (ν.restrict (a.source ∩ b.source)) :=
    (a.continuousOn.mono inter_subset_left).aemeasurable
      (a.open_source.inter b.open_source).measurableSet
  have ht : AEMeasurable T ((ν.restrict (a.source ∩ b.source)).map a) := by
    rw [← h₁]
    exact T.continuousOn.aemeasurable T.open_source.measurableSet
  rw [ht.map_map_of_aemeasurable ha]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (a.open_source.inter b.open_source).measurableSet] with x hx
  exact congrArg b (a.left_inv hx.1)

end

local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

/-- Two continuous nonnegative coordinate densities obey the Jacobian
law pointwise when the associated measures are transported into one
another by the differentiable coordinate change. -/
theorem eqOn_density_mul_jacobian {d : ℕ} (T : OpenPartialHomeomorph E(d) E(d))
    (hd : ∀ p ∈ T.source, DifferentiableAt ℝ T p)
    {J f g : E(d) → ℝ} (hc : ContinuousOn J T.source)
    (hj : ∀ p ∈ T.source, J p = |(fderiv ℝ T p).det|)
    (hf : ContinuousOn f T.source) (hg : ContinuousOn g T.target)
    (hf0 : ∀ p ∈ T.source, 0 ≤ f p) (hg0 : ∀ p ∈ T.target, 0 ≤ g p)
    (he : ((volume.restrict T.source).withDensity (ENNReal.ofReal ∘ f)).map T =
      (volume.restrict T.target).withDensity (ENNReal.ofReal ∘ g)) :
    EqOn f (fun p ↦ J p * g (T p)) T.source := by
  classical
  let ρ := T.target.indicator (ENNReal.ofReal ∘ g)
  have hm : Measurable ρ :=
    (ENNReal.continuous_ofReal.comp_continuousOn hg).measurable_piecewise
      (g := fun _ ↦ 0) continuousOn_const T.open_target.measurableSet
  have h := map_withDensity_real_jacobian T T.source T.open_source hd T.injOn ρ hm
  rw [T.image_source_eq_target] at h
  let D := fun p ↦ J p * g (T p)
  have hmap : ((volume.restrict T.source).withDensity (ENNReal.ofReal ∘ f)).map T =
      ((volume.restrict T.source).withDensity (ENNReal.ofReal ∘ D)).map T := by
    refine he.trans (Eq.trans ?_ (h.symm.trans ?_))
    · apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem T.open_target.measurableSet] with p hp
      exact (indicator_of_mem hp _).symm
    · apply congrArg (Measure.map T)
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem T.open_source.measurableSet] with p hp
      dsimp only [D,ρ,comp_apply]
      rw [indicator_of_mem (T.map_source hp), comp_apply, hj p hp, ENNReal.ofReal_mul (abs_nonneg _)]
  have hs (a : E(d) → ℝ) : ∀ᵐ p ∂(volume.restrict T.source).withDensity (ENNReal.ofReal ∘ a),
      p ∈ T.source :=
    (ae_restrict_mem T.open_source.measurableSet).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
  have hm' := congrArg (Measure.map T.symm) hmap
  rw [map_symm_map_of_ae_mem_source T (hs f), map_symm_map_of_ae_mem_source T (hs D)] at hm'
  let ν := volume.withDensity (ENNReal.ofReal ∘ f)
  have he' : ν.restrict T.source =
      (volume.restrict T.source).withDensity (ENNReal.ofReal ∘ f) :=
    restrict_withDensity T.open_source.measurableSet _
  have hD : ContinuousOn D T.source := hc.mul (hg.comp T.continuousOn T.mapsTo)
  have hD0 (p : E(d)) (hp : p ∈ T.source) : 0 ≤ D p :=
    mul_nonneg ((hj p hp).symm ▸ abs_nonneg _) (hg0 _ (T.map_source hp))
  exact fun _ hp ↦ eqOn_inter_of_density T.open_source T.open_source hf hD hf0 hD0
    he' (he'.trans hm') ⟨hp,hp⟩

end LeanGeometry.Kahler
