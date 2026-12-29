module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeFiberMatch
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeEmpty
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeProjection

/-! # Local disintegration of a positive volume over an adapted chart -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

/-- The exact coefficient of local disintegration is the splitting's Haar
factor times the quotient of the ambient and fiber real volume factors. -/
theorem local_fiber_disintegration_of_map_volume {n m r : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    [T2Space X] [SigmaCompactSpace X]
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) (q : X → V(m))
    (hqmeas : @Measurable X V(m) (borel X) _ q)
    [∀ y : E(m), ChartedSpace V(r) {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), IsManifold I(r) ω {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), T2Space {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), SigmaCompactSpace {x // q x = (euclideanModelEquiv m).symm y}]
    (A : ∀ y : E(m), Chart r {x // q x = (euclideanModelEquiv m).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv m).symm y) P (A y e) e.val)
    (w : ↥(closedForms n X)) (hw : IsPositiveForm w)
    (wf : ∀ y : E(m), ↥(closedForms r {x // q x = (euclideanModelEquiv m).symm y}))
    (hwf : ∀ y, IsPositiveForm (wf y))
    {k : ℝ} (hk : 0 < k)
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r)))) :
    ∀ (z : OpenPartialHomeomorph X V(n)),
      z ∈ maximalAtlas I(n) ω X → (∀ x ∈ z.source, (P (z x)).1 = q x) →
      ∀ (_x₀ : X) (Ω : PositiveVolume n X) (S : Set X) (ρ : X → ℝ≥0∞),
      @MeasurableSet X (borel X) S → S ⊆ z.source → @Measurable X ℝ≥0∞ (borel X) _ ρ →
      letI : MeasurableSpace X := borel X
      let μf := fun y : E(m) ↦ (hwf y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
      let D := fun y : E(m) ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) *
        ∫⁻ x, (S.indicator ρ) x.val ∂μf y
      AEMeasurable D (volume : Measure E(m)) ∧
        (((hw.measureOfVolume Ω).withDensity ρ).restrict S).map
          (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity D := by
  let cn := (2 : ℝ) ^ n
  let cr := (2 : ℝ) ^ r
  have hcn : 0 < cn := pow_pos zero_lt_two n
  have hcr : 0 < cr := pow_pos zero_lt_two r
  have hprojection := maximalChartVolume_projection_of_map_volume (X := X) P hmap
  intro z hz hq x₀ Ω S ρ hS hSz hρ
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let a := maximalEuclideanChart z
  let L := euclideanSplit P
  let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z cn t *
    (S.indicator ρ) (maximalChartInverse z x₀ t))
  let μf := fun y : E(m) ↦ (hwf y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
  let D := fun y : E(m) ↦ ENNReal.ofReal (k * cn / cr) *
    ∫⁻ x, (S.indicator ρ) x.val ∂μf y
  let H := fun y : E(m) ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume
  have hp := hprojection q hqmeas z hz hq Ω cn x₀ S ρ hS hρ
  have hD : H = D := by
    funext y
    let v := (euclideanModelEquiv m).symm y
    have hy : euclideanModelEquiv m v = y := (euclideanModelEquiv m).apply_symm_apply y
    by_cases hex : ∃ x : {x // q x = v}, x.val ∈ z.source
    · obtain ⟨x,hx⟩ := hex
      have hq' : ∀ p ∈ z.source, q p ∈ (chartAt V(m) v).source ∧
          (P (z p)).1 = chartAt V(m) v (q p) := by
        intro p hp
        simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_source, mem_univ,
          true_and, OpenPartialHomeomorph.refl_apply, id_eq] using hq p hp
      obtain ⟨u,_,hu⟩ := exists_fiber_slice_of_chart x hx hz hq'
      have hμ := (hwf y).measureOfVolume_maximalChart (inducedFiberVolume Ω (A y) (hA y)) u
        (fiber_slice_mem_maximalAtlas (A y) (hA y) hu)
      have hm := fiber_mass_eq_product_integral (A y) (hA y) Ω hu hq hcn hcr x₀
        S hSz ρ hS hρ (μf y) hμ
      rw [hy] at hm
      change ENNReal.ofReal k * (∫⁻ v, W (L.symm (y,v)) ∂volume) = _
      rw [hm, ← mul_assoc, ← ENNReal.ofReal_mul hk.le]
      congr 1
      rw [mul_div_assoc]
    · have hno : ∀ x, q x = v → x ∉ z.source := by
        intro x hx hxs
        exact hex ⟨⟨x,hx⟩,hxs⟩
      have hzero : ∀ t : E(r), W (L.symm (y,t)) = 0 := by
        intro t
        have ht := maximalVolumeWeight_empty_fiber Ω hq hno cn x₀ S ρ t
        rwa [hy] at ht
      have hmzero : (∫⁻ x, (S.indicator ρ) x.val ∂μf y) = 0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [] with x
        have hx : x.val ∉ S := fun hs ↦ hno x.val x.property (hSz hs)
        exact Set.indicator_of_notMem hx ρ
      change ENNReal.ofReal k * (∫⁻ t, W (L.symm (y,t)) ∂volume) =
        ENNReal.ofReal (k * cn / cr) * (∫⁻ x, (S.indicator ρ) x.val ∂μf y)
      simp only [hzero, lintegral_zero, hmzero, mul_zero]
  have hres : ((hw.measureOfVolume Ω).withDensity ρ).restrict S =
      ((maximalChartVolume Ω z cn).withDensity ρ).restrict S := by
    calc
      _ = ((hw.measureOfVolume Ω).restrict S).withDensity ρ := restrict_withDensity hS ρ
      _ = (((hw.measureOfVolume Ω).restrict z.source).restrict S).withDensity ρ := by
        rw [Measure.restrict_restrict_of_subset hSz]
      _ = ((maximalChartVolume Ω z cn).restrict S).withDensity ρ := by rw [hw.measureOfVolume_maximalChart Ω z hz]
      _ = _ := (restrict_withDensity hS ρ).symm
  constructor
  · change AEMeasurable D (volume : Measure E(m))
    rw [← hD]
    exact hp.1.aemeasurable
  · change (((hw.measureOfVolume Ω).withDensity ρ).restrict S).map
      (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity D
    rw [hres, ← hD]
    exact hp.2

/-- A chartwise disintegration with the actual induced fiber measures.
The same positive constant works for all weights and chart pieces. -/
theorem exists_local_fiber_disintegration {n m r : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    [T2Space X] [SigmaCompactSpace X]
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) (q : X → V(m))
    (hqmeas : @Measurable X V(m) (borel X) _ q)
    [∀ y : E(m), ChartedSpace V(r) {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), IsManifold I(r) ω {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), T2Space {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), SigmaCompactSpace {x // q x = (euclideanModelEquiv m).symm y}]
    (A : ∀ y : E(m), Chart r {x // q x = (euclideanModelEquiv m).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv m).symm y) P (A y e) e.val)
    (w : ↥(closedForms n X)) (hw : IsPositiveForm w)
    (wf : ∀ y : E(m), ↥(closedForms r {x // q x = (euclideanModelEquiv m).symm y}))
    (hwf : ∀ y, IsPositiveForm (wf y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : OpenPartialHomeomorph X V(n)),
      z ∈ maximalAtlas I(n) ω X → (∀ x ∈ z.source, (P (z x)).1 = q x) →
      ∀ (_x₀ : X) (Ω : PositiveVolume n X) (S : Set X) (ρ : X → ℝ≥0∞),
      @MeasurableSet X (borel X) S → S ⊆ z.source → @Measurable X ℝ≥0∞ (borel X) _ ρ →
      letI : MeasurableSpace X := borel X
      let μf := fun y : E(m) ↦ (hwf y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
      let D := fun y : E(m) ↦ ENNReal.ofReal C *
        ∫⁻ x, (S.indicator ρ) x.val ∂μf y
      AEMeasurable D (volume : Measure E(m)) ∧
        (((hw.measureOfVolume Ω).withDensity ρ).restrict S).map
          (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity D := by
  obtain ⟨k, hk, hmap⟩ := euclideanSplit_map_volume P
  exact ⟨k * 2 ^ n / 2 ^ r, div_pos (mul_pos hk (pow_pos zero_lt_two n))
    (pow_pos zero_lt_two r),
    local_fiber_disintegration_of_map_volume P q hqmeas A hA w hw wf hwf hk hmap⟩

end LeanGeometry.Kahler
