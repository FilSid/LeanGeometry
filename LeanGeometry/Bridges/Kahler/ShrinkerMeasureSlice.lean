module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureContinuity
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeDisintegration

/-! # Continuous weighted fiber integrals on one adapted chart -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

private theorem continuous_chart_weight (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X)
    (x₀ : X) {c : ℝ} (hc : 0 < c) (ρ : X → ℝ)
    (hρ : Continuous ρ) (hK : HasCompactSupport ρ) (hS : tsupport ρ ⊆ z.source) :
    let a := maximalEuclideanChart z
    let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z c t *
      (z.source.indicator (fun x ↦ ENNReal.ofReal (ρ x))) (maximalChartInverse z x₀ t))
    Continuous W ∧ (∀ t, W t ≠ ⊤) ∧ HasCompactSupport W := by
  intro a W
  let f := fun t ↦ ENNReal.ofReal (c * Ω.atlasDensity z (a.symm t) * ρ (a.symm t))
  have he (t : E(n)) (ht : t ∈ a.target) : W t = f t := by
    have hts : a.symm t ∈ z.source := a.map_target ht
    unfold W f
    rw [indicator_of_mem ht, maximalVolumeWeight_apply Ω z c ht, maximalChartInverse_apply z x₀ ht,
      indicator_of_mem hts, ENNReal.ofReal_mul (mul_pos hc (Ω.atlasDensity_pos hz hts)).le]
  have hcomp : IsCompact (a '' tsupport ρ) :=
    IsCompact.image_of_continuousOn hK (a.continuousOn.mono hS)
  have hsub : tsupport W ⊆ a '' tsupport ρ := by
    apply closure_minimal _ hcomp.isClosed
    intro t ht
    have ht' : t ∈ a.target := by
      by_contra hn
      exact ht (indicator_of_notMem hn _)
    have hρ' : a.symm t ∈ tsupport ρ := by
      by_contra hn
      apply ht
      rw [he t ht']
      simp only [f, image_eq_zero_of_notMem_tsupport hn, mul_zero, ENNReal.ofReal_zero]
    exact ⟨a.symm t, hρ', a.right_inv ht'⟩
  refine ⟨?_, ?_, hcomp.of_isClosed_subset isClosed_closure hsub⟩
  · apply continuous_of_tsupport
    intro t ht
    have ht' : t ∈ a.target := by
      obtain ⟨x,hx,rfl⟩ := hsub ht
      exact a.map_source (hS hx)
    have hat : ContinuousAt (fun t ↦ Ω.atlasDensity z (a.symm t)) t := by
      have h := (Ω.atlasDensity_maximal_smooth hz (show (euclideanModelEquiv n).symm t ∈ z.target
        from ht')).comp t (euclideanModelEquiv n).symm.contDiff.contDiffAt
      exact h.continuousAt
    have hf : ContinuousAt f t := ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.mul hat).mul (hρ.continuousAt.comp (a.continuousAt_symm ht')))
    exact hf.congr (EventuallyEq.symm ((a.open_target.eventually_mem ht').mono he))
  · intro t
    by_cases ht : t ∈ a.target
    · rw [he t ht]
      exact ENNReal.ofReal_ne_top
    · rw [show W t = 0 from indicator_of_notMem ht _]
      exact ENNReal.zero_ne_top

/-- A weight supported compactly in one adapted chart yields a continuous
fiber integral on the entire base, including where the fiber misses the chart. -/
theorem continuous_lintegral_inducedFiberVolume_of_tsupport
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (q : X → V(d))
    [∀ y : E(d), ChartedSpace V(r) {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), IsManifold I(r) ω {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), T2Space {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), SigmaCompactSpace {x // q x = (euclideanModelEquiv d).symm y}]
    (A : ∀ y : E(d), Chart r {x // q x = (euclideanModelEquiv d).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val)
    (b : ∀ y : E(d), ↥(closedForms r {x // q x = (euclideanModelEquiv d).symm y}))
    (hb : ∀ y, IsPositiveForm (b y)) (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X)
    (hq : ∀ x ∈ z.source, (P (z x)).1 = q x)
    (ρ : X → ℝ) (hρ : Continuous ρ) (hK : HasCompactSupport ρ) (hS : tsupport ρ ⊆ z.source) :
    let μ := fun y : E(d) ↦ (hb y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
    Continuous (fun y ↦ ∫⁻ x, ENNReal.ofReal (ρ x.val) ∂μ y) := by
  intro μ
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let F := fun y : E(d) ↦ {x // q x = (euclideanModelEquiv d).symm y}
  let : ∀ y, MeasurableSpace (F y) := fun _ ↦ borel _
  rcases isEmpty_or_nonempty X with hX | ⟨hX⟩
  · have he (y : E(d)) : (∫⁻ x, ENNReal.ofReal (ρ x.val) ∂μ y) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      exact ae_of_all _ fun x ↦ isEmptyElim x.val
    simp_rw [he]
    exact continuous_const
  let x₀ := Classical.choice hX
  let c := (2 : ℝ) ^ r
  have hc : 0 < c := pow_pos zero_lt_two r
  let a := maximalEuclideanChart z
  let L := euclideanSplit P
  let f := fun x ↦ ENNReal.ofReal (ρ x)
  let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z c t *
    (z.source.indicator f) (maximalChartInverse z x₀ t))
  obtain ⟨hcW,htop,hcK⟩ := continuous_chart_weight Ω z hz x₀ hc ρ hρ hK hS
  have hcont : Continuous (fun y ↦ ∫⁻ v, W (L.symm (y,v)) ∂volume) :=
    continuous_lintegral_compact_product volume (W ∘ L.symm)
      (hcW.comp L.symm.continuous) (fun _ ↦ htop _) (hcK.comp_homeomorph L.symm.toHomeomorph)
  have hf : z.source.indicator f = f := by
    funext x
    by_cases hx : x ∈ z.source
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp only [f, image_eq_zero_of_notMem_tsupport (mt (@hS x) hx), ENNReal.ofReal_zero]
  have he (y : E(d)) : (∫⁻ u, W (L.symm (y,u)) ∂volume) =
      ∫⁻ x, ENNReal.ofReal (ρ x.val) ∂μ y := by
    let v := (euclideanModelEquiv d).symm y
    have hy : euclideanModelEquiv d v = y := (euclideanModelEquiv d).apply_symm_apply y
    by_cases hex : ∃ x : F y, x.val ∈ z.source
    · obtain ⟨x,hx⟩ := hex
      have hq' : ∀ p ∈ z.source, q p ∈ (chartAt V(d) v).source ∧
          (P (z p)).1 = chartAt V(d) v (q p) := by
        intro p hp
        simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_source, mem_univ,
          true_and, OpenPartialHomeomorph.refl_apply, id_eq] using hq p hp
      obtain ⟨u,_,hu⟩ := exists_fiber_slice_of_chart x hx hz hq'
      have hμ := (hb y).measureOfVolume_maximalChart (inducedFiberVolume Ω (A y) (hA y)) u
        (fiber_slice_mem_maximalAtlas (A y) (hA y) hu)
      have hm := fiber_mass_eq_product_integral (A y) (hA y) Ω hu hq hc hc x₀
        z.source (Subset.rfl) f z.open_source.measurableSet hρ.measurable.ennreal_ofReal (μ y) hμ
      rw [hy, div_self hc.ne', ENNReal.ofReal_one, one_mul] at hm
      exact hm.trans (lintegral_congr fun x ↦ congrFun hf x.val)
    · have hno : ∀ x, q x = v → x ∉ z.source := fun x hx hxz ↦ hex ⟨⟨x,hx⟩,hxz⟩
      have hzero (t : E(r)) : W (L.symm (y,t)) = 0 := by
        have hz' := maximalVolumeWeight_empty_fiber Ω hq hno c x₀ z.source f t
        rwa [hy] at hz'
      have hfzero (x : F y) : ENNReal.ofReal (ρ x.val) = 0 :=
        (congrFun hf x.val).symm.trans (indicator_of_notMem (hno _ x.property) _)
      simp only [hzero, hfzero, lintegral_zero]
  exact (funext he ▸ hcont)

end LeanGeometry.Kahler
