module

public import LeanGeometry.Bridges.Kahler.ConeVolume
public import LeanGeometry.Geometry.Kahler.ChartRepresentative
import LeanGeometry.Geometry.Kahler.RealGram
import LeanGeometry.Bridges.Kahler.GradientDivergence
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Positive volume in Euclidean coordinates

On each preferred chart the reference metric cancels out of the
volume density. The real metric is twice the real part of the Hermitian form.
In complex dimension n this gives the exact coefficient 2^n relative
to Euclidean volume, regardless of the auxiliary real basis.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff ENNReal ComplexOrder

private theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {p : A → B} (hp : AEMeasurable p μ) {r : B → ℝ≥0∞} (hr : Measurable r) :
    (μ.map p).withDensity r = (μ.withDensity (r ∘ p)).map p := by
  ext1 s hs
  rw [withDensity_apply _ hs, Measure.restrict_map_of_aemeasurable hp hs,
    lintegral_map' hr.aemeasurable hp.restrict,
    Measure.map_apply_of_aemeasurable (hp.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply₀ _ (hp.nullMeasurable hs)]
  rfl

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Eu" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "τ" => (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := Eu))
local notation "D" => DifferentialGeometry.Analysis.Integration.Measure.Chart.chartDensity

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem metric_restrict_chart (hw : IsPositiveForm w) (p : X) :
    (riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)).restrict
      (chartAt V p).source =
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure
        (realMetricOfPositive w hw) p := by
  let g := realMetricOfPositive w hw
  let U := (chartAt V p).source
  let ν := DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure g p
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V X
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace V X
  have : LocallyCompactSpace U := (chartAt V p).open_source.locallyCompactSpace
  let K := fun j ↦ Subtype.val '' compactCovering U j
  have hK : ⋃ j, K j = U := by
    simp only [K, ← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
  have hs : ∀ᵐ x ∂ν, x ∈ U := by
    have h := chartLocalMeasure_apply_of_disjoint_source g p
      (chartAt V p).open_source.measurableSet.compl (show Disjoint Uᶜ U from disjoint_compl_left)
    simpa only [mem_compl_iff, not_not] using measure_eq_zero_iff_ae_notMem.mp h
  change (riemannianVolumeMeasure J X g).restrict U = ν
  rw [← Measure.restrict_eq_self_of_ae_mem hs, ← hK, Measure.restrict_iUnion_congr]
  intro j
  exact riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g p
    ((isCompact_compactCovering U j).image continuous_subtype_val)
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)

private noncomputable def basisDensity (n : ℕ) : ℝ :=
  let b := (chartModelBasis (EuclideanSpace ℂ (Fin n))).map (euclideanModelEquiv n).symm.toLinearEquiv
  Real.sqrt (realGram b 1).det

private theorem basisDensity_pos (n : ℕ) : 0 < basisDensity n :=
  Real.sqrt_pos.mpr (realGram_posDef ((chartModelBasis (EuclideanSpace ℂ (Fin n))).map
    (euclideanModelEquiv n).symm.toLinearEquiv) Matrix.PosDef.one).det_pos

omit [T2Space X] [SigmaCompactSpace X] in
private theorem volume_coefficient (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (p : X) {x : X} (hx : x ∈ (chartAt V p).source) :
    D (realMetricOfPositive w hw) p x * Real.exp (volumeLogRatio Ω hw.volume x) =
      basisDensity n * Ω.density (achart V p) (chartAt V p x) := by
  let e := achart V p
  have hz := e.val.map_source hx
  have hr := volumeLogRatio_chart Ω hw.volume e hz
  rw [e.val.left_inv hx, hw.volume_apply _ hz] at hr
  rw [hr, Real.exp_log (div_pos (Ω.positive e _ hz) (hw.det_pos e hz)),
    DifferentialGeometry.Analysis.Integration.Measure.Chart.chartDensity,
    hw.chartGramMatrix_eq_realGram p hx,
    show chartAt V p x = e.val x from rfl, realGram_density _ (hw.posDef (achart V p) hz),
    mul_assoc, mul_div_cancel₀ _ (hw.det_pos e hz).ne']
  rfl

private theorem volume_on_chart (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (p : X) :
    let a := euclideanChart (achart V p)
    letI : MeasurableSpace Eu := borel Eu
    (hw.measureOfVolume Ω).restrict a.source =
      (((τ).restrict a.target).withDensity (fun y ↦ ENNReal.ofReal
        (basisDensity n * Ω.density (achart V p) (S y)))).map a.symm := by
  intro a
  let : MeasurableSpace Eu := borel Eu
  let : BorelSpace Eu := ⟨rfl⟩
  let g := realMetricOfPositive w hw
  let T := (extChartAt J p).target
  have ht : T = a.target := by
    unfold T
    rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
    rfl
  let ρ := fun y : Eu ↦ ENNReal.ofReal (D g p (a.symm y))
  let r := fun x ↦ ENNReal.ofReal (Real.exp (volumeLogRatio Ω hw.volume x))
  have hr : Measurable r :=
    (volumeLogRatio Ω hw.volume).contMDiff.continuous.rexp.measurable.ennreal_ofReal
  have hρ : AEMeasurable ρ ((τ).restrict T) := aemeasurable_chartDensity_symm_pullback g p
  have ha : AEMeasurable a.symm ((τ).restrict T) :=
    aemeasurable_extChartAt_symm_restrict_target (I := J) p
  rw [IsPositiveForm.measureOfVolume, restrict_withDensity a.open_source.measurableSet]
  change ((riemannianVolumeMeasure J X g).restrict (chartAt V p).source).withDensity r = _
  rw [metric_restrict_chart hw p]
  change ((((τ).restrict T).withDensity ρ).map a.symm).withDensity r = _
  rw [map_density (ha.mono_ac (withDensity_absolutelyContinuous _ _)) hr,
    ← withDensity_mul₀ hρ (hr.comp_aemeasurable ha), ← ht]
  apply congrArg (Measure.map a.symm)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target (I := J) p)] with y hy
  have hy' : y ∈ a.target := ht ▸ hy
  have hx : a.symm y ∈ (chartAt V p).source := a.map_target hy'
  have he : chartAt V p (a.symm y) = S y := (chartAt V p).right_inv hy'
  have h := volume_coefficient hw Ω p hx
  rw [he] at h
  change ENNReal.ofReal (D g p (a.symm y)) * ENNReal.ofReal (Real.exp _) = _
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, h]

section
private noncomputable local instance : MeasurableSpace Eu := borel Eu
private local instance : BorelSpace Eu := ⟨rfl⟩
private theorem basisDensity_smul_modelHaar : ENNReal.ofReal (basisDensity n) • (τ) =
    ENNReal.ofReal ((2 : ℝ) ^ n) • (volume : Measure Eu) := by
  let b := chartModelBasis Eu
  let G := Matrix.of (fun i j ↦ inner ℝ (b i) (b j))
  have hG : realGram (b.map (S).toLinearEquiv) 1 = (2 : ℝ) • G := by
    ext i j
    simp only [realGram, Matrix.of_apply, Matrix.one_mulVec, Matrix.smul_apply, G, smul_eq_mul,
      Module.Basis.map_apply]
    rw [PiLp.inner_apply, dotProduct, Complex.re_sum]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [mul_comm]
    rfl
  have hr : Module.finrank ℝ Eu = n * 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ Eu, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin, mul_comm]
  have h : ENNReal.ofReal (Real.sqrt G.det) • b.addHaar = (volume : Measure Eu) := by
    simpa only [withDensity_const] using addHaar_withDensity_sqrt_det_gramMatrix_eq_volume b
  change ENNReal.ofReal (Real.sqrt (realGram (b.map (S).toLinearEquiv) 1).det) • b.addHaar = _
  rw [hG, Matrix.det_smul, Fintype.card_fin, congrArg ((2 : ℝ) ^ ·) hr, pow_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg zero_le_two _), ENNReal.ofReal_mul (pow_nonneg zero_le_two _),
    mul_smul, h]
end

private theorem change_haar [m : MeasurableSpace Eu] [hm : BorelSpace Eu]
    {A : Type*} [MeasurableSpace A] (U : Set Eu) (d : Eu → ℝ) (b : Eu → A) :
    (letI : MeasurableSpace Eu := borel Eu
     (((τ).restrict U).withDensity (fun y ↦ ENNReal.ofReal
       (basisDensity n * d y))).map b) =
    ((volume.restrict U).withDensity (fun y ↦ ENNReal.ofReal (2 ^ n * d y))).map b := by
  have h : m = borel Eu := hm.measurable_eq
  subst m
  let : MeasurableSpace Eu := borel Eu
  let : BorelSpace Eu := ⟨rfl⟩
  have hscale (μ : Measure Eu) (c : ℝ) (hc : 0 < c) :
      (μ.restrict U).withDensity (fun y ↦ ENNReal.ofReal (c * d y)) =
        ((ENNReal.ofReal c • μ).restrict U).withDensity (fun y ↦ ENNReal.ofReal (d y)) := by
    rw [Measure.restrict_smul, withDensity_smul_measure,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_congr_ae
    exact Eventually.of_forall fun y ↦ ENNReal.ofReal_mul hc.le
  apply congrArg (Measure.map b)
  rw [hscale (τ) _ (basisDensity_pos n), hscale volume _ (pow_pos zero_lt_two n),
    basisDensity_smul_modelHaar]

/-- In the convention ω = i g_{j k̄} dz^j ∧ dż^k, the positive volume with
complex density Ω has Euclidean density 2^n Ω. The factor includes n = 0. -/
theorem IsPositiveForm.measureOfVolume_chart (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (p : X) :
    letI : MeasurableSpace X := borel X
    let a := euclideanChart (achart V p)
    (hw.measureOfVolume Ω).restrict a.source =
      ((MeasureTheory.volume.restrict a.target).withDensity (fun y ↦ ENNReal.ofReal
        (2 ^ n * Ω.density (achart V p) (S y)))).map a.symm := by
  exact (volume_on_chart hw Ω p).trans (change_haar _ _ _)

/-- In every preferred Euclidean chart, the measure of an arbitrary
positive volume is the pushforward of its own density times the same
positive constant. The constant is independent of the reference form,
the volume and the chart. -/
theorem exists_measureOfVolume_chart (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
      [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
      {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (p : X),
      letI : MeasurableSpace X := borel X
      let a := euclideanChart (achart (Fin n → ℂ) p)
      (hw.measureOfVolume Ω).restrict a.source =
        ((MeasureTheory.volume.restrict a.target).withDensity (fun y ↦ ENNReal.ofReal
          (c * Ω.density (achart (Fin n → ℂ) p) ((euclideanModelEquiv n).symm y)))).map a.symm := by
  exact ⟨2 ^ n, pow_pos zero_lt_two n, fun {_} _ _ _ _ _ {_} hw Ω p ↦
    hw.measureOfVolume_chart Ω p⟩

/-- Local coordinates for integration and weak equations. -/
theorem IsPositiveForm.exists_smooth_measure_density (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) (p : X) :
    letI : MeasurableSpace X := borel X
    let a := euclideanChart (achart V p)
    ∃ d : Eu → ℝ, (∀ y ∈ a.target, 0 < d y) ∧ ContDiffOn ℝ ∞ d a.target ∧
      (hw.measureOfVolume Ω).restrict a.source =
        ((MeasureTheory.volume.restrict a.target).withDensity
          (fun y ↦ ENNReal.ofReal (d y))).map a.symm := by
  intro a
  obtain ⟨c, hc, h⟩ := exists_measureOfVolume_chart n
  refine ⟨fun y ↦ c * Ω.density (achart V p) (S y), fun y hy ↦
    mul_pos hc (Ω.positive _ _ hy), ?_, h hw Ω p⟩
  intro y hy
  exact (contDiffAt_const.mul ((Ω.smooth (achart V p) _ hy).comp y
    (S).contDiff.contDiffAt)).contDiffWithinAt

end LeanGeometry.Kahler
