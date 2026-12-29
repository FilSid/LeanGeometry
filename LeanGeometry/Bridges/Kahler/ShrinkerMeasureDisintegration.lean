module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFiber
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeGlobal

/-! # Disintegration over the base with the induced Kähler metric on every fiber -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold Matrix
open scoped Manifold ContDiff Topology ENNReal ComplexOrder
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] [Nonempty X]
  {w : ↥(closedForms n X)}

/-- Projecting the top horizontal coefficient against any nonnegative
measurable weight gives the weighted metric volumes of the actual fibers,
with only the standard Euclidean base factor 2^d remaining. -/
theorem IsPositiveForm.map_horizontalMixedDensity_eq_fiber_integral
    (hw : IsPositiveForm w) (σ : Fin n ≃ Fin d ⊕ Fin r)
    (T : Finset (Fin n)) (hT : T.card = d)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (q : X → V(d))
    (hq : ∀ (g : Chart n X) z, z ∈ g.val.target → ContDiffAt ℂ ω (q ∘ g.val.symm) z)
    [∀ y : E(d), ChartedSpace V(r) {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), IsManifold I(r) ω {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), SigmaCompactSpace {x // q x = (euclideanModelEquiv d).symm y}]
    (A : ∀ y : E(d), Chart r {x // q x = (euclideanModelEquiv d).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val)
    (b : ∀ y : E(d), ↥(closedForms r {x // q x = (euclideanModelEquiv d).symm y}))
    (hb : ∀ y, IsPositiveForm (b y))
    (hpull : ∀ y (e : Chart r {x // q x = (euclideanModelEquiv d).symm y}) (g : Chart n X) v,
      v ∈ e.val.target → (e.val.symm v).val ∈ g.val.source →
      ∀ u t, (b y).val e v ![u,t] =
        w.val g (g.val (e.val.symm v).val)
          ![fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v u,
            fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v t])
    (z : X → OpenPartialHomeomorph X V(n))
    (hz : ∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
      ∀ p ∈ (z x).source, (P (z x p)).1 = q p)
    (ρ : X → ℝ≥0∞) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ) :
    letI : MeasurableSpace X := borel X
    let Q := ∑ i, ddC n X (smoothProjectionSq q hq i)
    let M := (hw.measureOfVolume hw.volume).withDensity
      (fun x ↦ ENNReal.ofReal (horizontalMixedDensity w Q w T x))
    let D := fun y : E(d) ↦ ENNReal.ofReal ((2 : ℝ) ^ d) *
      ∫⁻ x, ρ x.val ∂(hb y).measureOfVolume (hb y).volume
    AEMeasurable D (MeasureTheory.volume : Measure E(d)) ∧
      (M.withDensity ρ).map (fun x ↦ euclideanModelEquiv d (q x)) =
        (MeasureTheory.volume : Measure E(d)).withDensity D := by
  intro Q M D
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let F := fun y : E(d) ↦ {x // q x = (euclideanModelEquiv d).symm y}
  let : ∀ y, MeasurableSpace (F y) := fun _ ↦ borel _
  let : ∀ y, BorelSpace (F y) := fun _ ↦ ⟨rfl⟩
  let : ∀ y, T2Space (F y) := fun _ ↦ inferInstance
  let k := Complex.normSq (LinearMap.det
    ((orderedSplit σ).trans P.symm).toLinearEquiv.toLinearMap)
  let m := fun x ↦ ENNReal.ofReal (horizontalMixedDensity w Q w T x)
  have hm : Measurable m := by
    have hQ (g : Chart n X) (z : V(n)) (hz : z ∈ g.val.target) :
        (metricMatrix Q g z).PosSemidef := by
      rw [show metricMatrix Q g z = _ from metricMatrix_flat_pullback q hq g hz]
      exact posSemidef_conjTranspose_mul_self _
    exact (hw.horizontalMixedDensity_nonneg Q w hQ hw T).1.measurable.ennreal_ofReal
  have hqc : Continuous q := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    obtain ⟨hx, -, hp⟩ := hz x
    exact (P.continuous.continuousAt.comp ((z x).continuousAt hx)).fst.congr
      (((z x).open_source.eventually_mem hx).mono hp)
  have hs := euclideanSplit_map_volume_eq σ P
  have hd := fiber_disintegration_of_map_volume P q hqc.measurable A hA w hw b hb z hz
    hs.1 hs.2 hw.volume (m * ρ) (hm.mul hρ)
  let μf := fun y : E(d) ↦ (hb y).measureOfVolume (inducedFiberVolume hw.volume (A y) (hA y))
  have hnr : n = d + r := by
    simpa only [Fintype.card_fin, Fintype.card_sum] using Fintype.card_congr σ
  have hc : k * 2 ^ n / 2 ^ r = 2 ^ d * k := by
    rw [hnr, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero r two_ne_zero), mul_comm]
  have he : D = fun y : E(d) ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) *
      ∫⁻ x, (m * ρ) x.val ∂μf y := by
    funext y
    have hμ : (hb y).measureOfVolume (hb y).volume =
        ENNReal.ofReal k • (μf y).withDensity (fun x ↦ m x.val) :=
      hw.fiber_vertical_measure σ T hT hq (A y) (hA y) (hb y) (hpull y)
    have hi : Measurable (Subtype.val : F y → X) := continuous_subtype_val.measurable
    have hm' : Measurable (fun x : F y ↦ m x.val) := hm.comp hi
    have hρ' : Measurable (fun x : F y ↦ ρ x.val) := hρ.comp hi
    dsimp only [D]
    rw [hμ, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ hm' hρ', hc,
      ENNReal.ofReal_mul (pow_nonneg zero_le_two d), mul_assoc]
    rfl
  rw [he]
  change AEMeasurable _ _ ∧
    (((hw.measureOfVolume hw.volume).withDensity m).withDensity ρ).map _ = _
  rw [← withDensity_mul _ hm hρ]
  exact hd

end LeanGeometry.Kahler
