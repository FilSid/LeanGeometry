module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeSliceWeight

/-! # Fiber mass in adapted chart coordinates -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {q : X → V(m)} {y : V(m)}
  {P : V(n) ≃L[ℂ] (V(m) × V(r))}
  [ChartedSpace V(r) {x // q x = y}] [IsManifold I(r) ω {x // q x = y}]
  (A : Chart r {x // q x = y} → OpenPartialHomeomorph X V(n))
  (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
  {z : OpenPartialHomeomorph X V(n)} {u : OpenPartialHomeomorph {x // q x = y} V(r)}

/-- On a set contained in an adapted chart, the fiber mass is the vertical
coordinate integral of the fiber chart density. -/
theorem fiber_mass_chart_integral (Ω : PositiveVolume n X)
    (h : IsFiberSlice q y P z u) (cr : ℝ) (S : Set X) (hSz : S ⊆ z.source)
    (ρ : X → ℝ≥0∞) (hS : @MeasurableSet X (borel X) S)
    (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ)
    (μ : @Measure {x // q x = y} (borel {x // q x = y}))
    (hμ : letI : MeasurableSpace {x // q x = y} := borel _
      μ.restrict u.source = maximalChartVolume (inducedFiberVolume Ω A hA) u cr) :
    letI : MeasurableSpace {x // q x = y} := borel _
    let b := maximalEuclideanChart u
    (∫⁻ x, (S.indicator ρ) x.val ∂μ) =
      ∫⁻ v, b.target.indicator (fun v ↦
        maximalVolumeWeight (inducedFiberVolume Ω A hA) u cr v *
          (S.indicator ρ) (b.symm v).val) v ∂volume := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace {x // q x = y} := borel _
  let : BorelSpace {x // q x = y} := ⟨rfl⟩
  let b := maximalEuclideanChart u
  let g : {x // q x = y} → ℝ≥0∞ := fun x ↦ (S.indicator ρ) x.val
  let j := maximalVolumeWeight (inducedFiberVolume Ω A hA) u cr
  have hg : Measurable g := (hρ.indicator hS).comp continuous_subtype_val.measurable
  have hj : Measurable j := maximalVolumeWeight_measurable _ u (fiber_slice_mem_maximalAtlas A hA h) cr
  have hsupport : g = u.source.indicator g := by
    funext x
    by_cases hx : x ∈ u.source
    · rw [Set.indicator_of_mem hx]
    · have hnot : x.val ∉ S := fun hs ↦ hx ((h.2.2.1 x).mpr (hSz hs))
      simp only [g, Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot]
  calc
    (∫⁻ x, g x ∂μ) = ∫⁻ x in u.source, g x ∂μ := by
      conv_lhs => rw [hsupport]
      exact lintegral_indicator u.open_source.measurableSet g
    _ = ∫⁻ x, g x ∂maximalChartVolume (inducedFiberVolume Ω A hA) u cr := by rw [hμ]
    _ = ∫⁻ v in b.target, j v * g (b.symm v) ∂volume := by
      change (∫⁻ x, g x ∂(((volume.restrict b.target).withDensity j).map b.symm)) = _
      have hb : AEMeasurable b.symm ((volume.restrict b.target).withDensity j) :=
        (ContinuousOn.aemeasurable b.symm.continuousOn b.open_target.measurableSet).mono_ac
          (withDensity_absolutelyContinuous _ _)
      rw [lintegral_map' hg.aemeasurable hb]
      change (∫⁻ v, (g ∘ b.symm) v ∂(volume.restrict b.target).withDensity j) = _
      exact lintegral_withDensity_eq_lintegral_mul₀' hj.aemeasurable.restrict
        (hg.comp_aemeasurable hb)
    _ = ∫⁻ v, b.target.indicator (fun v ↦ j v * g (b.symm v)) v ∂volume := by
      rw [lintegral_indicator b.open_target.measurableSet]

end LeanGeometry.Kahler
