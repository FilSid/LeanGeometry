module

public import LeanGeometry.Geometry.Kahler.DirectFamilyChart
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeProjection
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeFormula

/-! # Pushforward in a holomorphic trivialization, one chart at a time

The positive Haar factor comes from the fixed linear splitting. The other
factor is the ratio of the ambient and vertical real volume constants.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory KAWA Filter Function IsManifold Set
open scoped ContDiff Manifold Topology ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : OpenPartialHomeomorph (V(d) × N) X)
    {s : Set V(d)} (hs : T.source = s ×ˢ univ)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (Θ : PositiveVolume n X) (Ω : V(d) → PositiveVolume r N)

variable (e : Chart r N) (hΩ : ∀ y ∈ s, ∀ (e : Chart r N) v, v ∈ e.val.target →
    (Ω y).density e v = Θ.atlasDensity (directFamilyChart P T e) (T (y,e.val.symm v)))

omit [IsManifold I(n) ω X] in
include hs hΩ in
private theorem slice_weight (x₀ : X) (g : X → ℝ≥0∞) (y : E(d)) (v : E(r)) :
    let z := directFamilyChart P T e
    let a := maximalEuclideanChart z
    let b := maximalEuclideanChart e.val
    let t := (euclideanSplit P).symm (y,v)
    a.target.indicator (fun p ↦ maximalVolumeWeight Θ z (2 ^ n) p *
      g (maximalChartInverse z x₀ p)) t =
      ((euclideanModelEquiv d).symm ⁻¹' s).indicator (fun y ↦
        let u := (euclideanModelEquiv d).symm y
        ENNReal.ofReal (2 ^ n / 2 ^ r) *
          b.target.indicator (fun p ↦ maximalVolumeWeight (Ω u) e.val (2 ^ r) p *
            g (T (u,b.symm p))) v) y := by
  intro z a b t
  let u := (euclideanModelEquiv d).symm y
  let w := (euclideanModelEquiv r).symm v
  have hsplit : P ((euclideanModelEquiv n).symm t) = (u,w) := by
    unfold t
    rw [euclideanSplit_symm_apply, (euclideanModelEquiv n).symm_apply_apply, P.apply_symm_apply]
  have ht : t ∈ a.target ↔ u ∈ s ∧ v ∈ b.target := by
    change (euclideanModelEquiv n).symm t ∈ z.target ↔ u ∈ s ∧ w ∈ e.val.target
    rw [mem_directFamilyChart_target, hsplit, hs]
    exact ⟨fun h ↦ ⟨h.2.1,h.1⟩, fun h ↦ ⟨h.2,h.1,trivial⟩⟩
  by_cases hy : y ∈ (euclideanModelEquiv d).symm ⁻¹' s
  · rw [indicator_of_mem hy]
    dsimp only
    by_cases hv : v ∈ b.target
    · have ht' := ht.mpr ⟨hy,hv⟩
      have hi : a.symm t = T (u,b.symm v) := by
        change z.symm ((euclideanModelEquiv n).symm t) = _
        rw [directFamilyChart_symm_apply, hsplit]
        rfl
      have he : b.symm v ∈ e.val.source := e.val.map_target hv
      have hd : (Ω u).atlasDensity e.val (b.symm v) =
          Θ.atlasDensity z (T (u,b.symm v)) := by
        rw [(Ω u).atlasDensity_eq (subset_maximalAtlas e.property) he e he,
          canonicalTransition_self he, map_one, one_mul,
          hΩ u hy e _ (e.val.map_source he), e.val.left_inv he]
      rw [indicator_of_mem ht', indicator_of_mem hv, maximalChartInverse_apply z x₀ ht',
        maximalVolumeWeight_apply Θ z _ ht', maximalVolumeWeight_apply _ e.val _ hv]
      change ENNReal.ofReal (2 ^ n * Θ.atlasDensity z (a.symm t)) * g (a.symm t) =
        ENNReal.ofReal (2 ^ n / 2 ^ r) *
          (ENNReal.ofReal (2 ^ r * (Ω u).atlasDensity e.val (b.symm v)) * g (T (u,b.symm v)))
      rw [hi, hd, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
        div_mul_cancel₀ _ (by positivity)]
    · rw [indicator_of_notMem (fun h ↦ hv (ht.mp h).2), indicator_of_notMem hv, mul_zero]
  · rw [indicator_of_notMem (fun h ↦ hy (ht.mp h).1), indicator_of_notMem hy]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

variable [T2Space N] [SigmaCompactSpace N] {b : ↥(closedForms r N)}
    (hb : IsPositiveForm b)

private theorem integral_chart (Ω₀ : PositiveVolume r N) (g : N → ℝ≥0∞)
    (hg : Measurable g) (hsupp : ∀ x ∉ e.val.source, g x = 0) :
    let a := maximalEuclideanChart e.val
    (∫⁻ p, a.target.indicator (fun v ↦ maximalVolumeWeight Ω₀ e.val (2 ^ r) v *
      g (a.symm v)) p ∂volume) = ∫⁻ x, g x ∂hb.measureOfVolume Ω₀ := by
  intro a
  let j := maximalVolumeWeight Ω₀ e.val (2 ^ r)
  have he := subset_maximalAtlas (I := I(r)) (n := ω) e.property
  have hj : Measurable j := maximalVolumeWeight_measurable Ω₀ e.val he (2 ^ r)
  have heq : g = e.val.source.indicator g := by
    funext x
    by_cases hx : x ∈ e.val.source
    · exact (indicator_of_mem hx g).symm
    · rw [indicator_of_notMem hx, hsupp x hx]
  conv_rhs => rw [heq, lintegral_indicator e.val.open_source.measurableSet,
    hb.measureOfVolume_maximalChart Ω₀ e.val he]
  rw [lintegral_indicator a.open_target.measurableSet]
  change _ = ∫⁻ x, g x ∂(((volume.restrict a.target).withDensity j).map a.symm)
  have ha : AEMeasurable a.symm ((volume.restrict a.target).withDensity j) :=
    (ContinuousOn.aemeasurable a.symm.continuousOn a.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [lintegral_map' hg.aemeasurable ha]
  exact (lintegral_withDensity_eq_lintegral_mul₀' hj.aemeasurable.restrict
    (hg.comp_aemeasurable ha)).symm

variable [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
    (hw : IsPositiveForm w)

include hs hT hR hΩ in
/-- On a measurable piece in one chart the weighted pushforward is a
fiber integral. Its extension by zero to the whole base is measurable. -/
theorem directFamily_map_chart (Z : X → V(d)) (hZ : @Measurable X V(d) (borel X) _ Z)
    (hbase : ∀ x ∈ T.target, (T.symm x).1 = Z x) (x₀ : X)
    {k : ℝ} (hk : 0 < k)
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(d)).prod (volume : Measure E(r))))
    (S : Set X) (hS : @MeasurableSet X (borel X) S) (hSe : S ⊆ (directFamilyChart P T e).source)
    (ρ : X → ℝ≥0∞) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace N := borel N
    let J := (euclideanModelEquiv d).symm
    let D := (J ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) *
      ∫⁻ x, (S.indicator ρ) (T (J y,x)) ∂hb.measureOfVolume (Ω (J y)))
    Measurable D ∧ (((hw.measureOfVolume Θ).withDensity ρ).restrict S).map
      (euclideanModelEquiv d ∘ Z) = (volume : Measure E(d)).withDensity D := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  intro J D
  let z := directFamilyChart P T e
  let a := maximalEuclideanChart z
  let L := euclideanSplit P
  let W := a.target.indicator (fun t ↦ maximalVolumeWeight Θ z (2 ^ n) t *
    (S.indicator ρ) (maximalChartInverse z x₀ t))
  let H := fun y : E(d) ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume
  have hz := directFamilyChart_mem_maximalAtlas P T e hT hR
  have hq : ∀ x ∈ z.source, (P (z x)).1 = Z x := by
    intro x hx
    rw [directFamilyChart_apply, P.apply_symm_apply]
    exact hbase x ((mem_directFamilyChart_source P T e).mp hx).1
  have hp := maximalChartVolume_projection_of_map_volume P hmap Z hZ z hz hq Θ (2 ^ n)
    x₀ S ρ hS hρ
  have hd : H = D := by
    funext y
    have hwgt := slice_weight P T hs Θ Ω e hΩ x₀ (S.indicator ρ) y
    by_cases hy : y ∈ J ⁻¹' s
    · let g := fun x ↦ (S.indicator ρ) (T (J y,x))
      have hy' (x : N) : (J y,x) ∈ T.source := by rw [hs]; exact ⟨hy,trivial⟩
      have hc : Continuous (fun x ↦ T (J y,x)) :=
        T.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) hy'
      have hg : Measurable g := (hρ.indicator hS).comp hc.measurable
      have hsupp (x : N) (hx : x ∉ e.val.source) : g x = 0 := by
        apply indicator_of_notMem
        intro ht
        have hh := ((mem_directFamilyChart_source P T e).mp (hSe ht)).2
        rw [T.left_inv (hy' x)] at hh
        exact hx hh
      change ENNReal.ofReal k * (∫⁻ v, W (L.symm (y,v)) ∂volume) = _
      rw [lintegral_congr hwgt]
      simp only [indicator_of_mem hy, D, J]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, integral_chart e hb (Ω (J y)) g hg hsupp,
        ← mul_assoc, ← ENNReal.ofReal_mul hk.le, mul_div_assoc]
    · have hzero (v : E(r)) : W (L.symm (y,v)) = 0 :=
        (hwgt v).trans (indicator_of_notMem hy _)
      change ENNReal.ofReal k * (∫⁻ v, W (L.symm (y,v)) ∂volume) = _
      rw [show D y = 0 from indicator_of_notMem hy _, lintegral_congr hzero, lintegral_zero,
        mul_zero]
  have heq : ((hw.measureOfVolume Θ).withDensity ρ).restrict S =
      ((maximalChartVolume Θ z (2 ^ n)).withDensity ρ).restrict S := by
    rw [restrict_withDensity hS, restrict_withDensity hS, ← hw.measureOfVolume_maximalChart Θ z hz,
      Measure.restrict_restrict_of_subset hSe]
  rw [heq, ← hd]
  exact hp

end LeanGeometry.Kahler
