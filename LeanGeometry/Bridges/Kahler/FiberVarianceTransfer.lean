module

public import LeanGeometry.Bridges.Kahler.FiberVarianceIBP
import LeanGeometry.Bridges.Kahler.PositiveVolumeChart
import LeanGeometry.Bridges.Kahler.FiberVarianceGluing
import LeanGeometry.Bridges.Kahler.FiberVarianceLocalizationTestFunction
import LeanGeometry.Bridges.Kahler.FiberVarianceSymbolDistribution

/-! # Smoothness of the weak kernel of the weighted fiber Laplacian adjoint

In Euclidean coordinates the unknown for the transpose equation is the
conjugate times the local density. Test only inside the chart target so
that the values of the inverse partial homeomorphism outside it play no role.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff ENNReal ComplexConjugate Distributions Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem density_transfer {μ : Measure X} (a : OpenPartialHomeomorph X E)
    {d : E → ℝ} (hpos : ∀ y ∈ a.target, 0 < d y) (hd : ContinuousOn d a.target)
    (hm : μ.restrict a.source = ((MeasureTheory.volume.restrict a.target).withDensity
      (fun y ↦ ENNReal.ofReal (d y))).map a.symm)
    {G : X → ℂ} (hG : Integrable G μ) :
    IntegrableOn (fun y ↦ (d y : ℂ) * G (a.symm y)) a.target ∧
    (∫ y in a.target, (d y : ℂ) * G (a.symm y)) = ∫ x in a.source, G x ∂μ := by
  let ν := (MeasureTheory.volume : Measure E).restrict a.target
  let ρ (y : E) := ENNReal.ofReal (d y)
  have hρ : AEMeasurable ρ ν := (hd.aemeasurable a.open_target.measurableSet).ennreal_ofReal
  have hfin : ∀ᵐ y ∂ν, ρ y < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have ha : AEMeasurable a.symm (ν.withDensity ρ) :=
    (a.continuousOn_symm.aemeasurable a.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hg : Integrable G (μ.restrict a.source) := hG.restrict
  rw [hm] at hg
  have he : (fun y ↦ (ρ y).toReal • G (a.symm y)) =ᵐ[ν] fun y ↦ (d y : ℂ) * G (a.symm y) := by
    filter_upwards [ae_restrict_mem a.open_target.measurableSet] with y hy
    rw [show (ρ y).toReal = d y from ENNReal.toReal_ofReal (hpos y hy).le, Complex.real_smul]
  constructor
  · exact ((integrable_withDensity_iff_integrable_smul₀' hρ hfin).mp
      (hg.comp_aemeasurable ha)).congr he
  · rw [hm, integral_map ha hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]
    exact integral_congr_ae he.symm

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T2Space X] {w : ↥(closedForms n X)}

/-- The weighted Laplacian preserves compact support. -/
theorem hasCompactSupport_fiberLaplacian (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    {u : FunC} (hu : HasCompactSupport (u : X → ℂ)) : HasCompactSupport (hw.fiberLaplacian Ω u) := by
  refine HasCompactSupport.of_support_subset_isCompact hu ?_
  intro x hx
  exact by_contra fun h ↦ hx (hw.fiberLaplacian_eq_zero_of_eventuallyEq_zero Ω
    (notMem_tsupport_iff_eventuallyEq.mp h))

section
variable [SigmaCompactSpace X]

private theorem chart_tests (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (g : X → ℂ) (hg : Integrable (fun x ↦ conj (g x)) (hw.measureOfVolume Ω))
    (ht : ∀ u : FunC, HasCompactSupport (u : X → ℂ) →
      (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0)
    (e : Chart n X) {d : E → ℝ} (hpos : ∀ y ∈ (euclideanChart e).target, 0 < d y)
    (hd : ContinuousOn d (euclideanChart e).target)
    (hm : (hw.measureOfVolume Ω).restrict (euclideanChart e).source =
      ((MeasureTheory.volume.restrict (euclideanChart e).target).withDensity
        (fun y ↦ ENNReal.ofReal (d y))).map (euclideanChart e).symm)
    (U : Opens E) (hU : U ≤ potentialDomain e ⊤) (η : 𝓓(U, ℝ)) :
    (∫ y in (U : Set E), hw.chartFiberLaplacian Ω e η y *
      ((d y : ℂ) * conj (g ((euclideanChart e).symm y)))) = 0 := by
  let a := euclideanChart e
  let q := euclideanModelEquiv n
  have hs : (U : Set E) ⊆ a.target := fun _ hy ↦ (hU hy).1
  have hi : (U : Set E) ⊆ q '' e.val.target := fun y hy ↦
    ⟨q.symm y, hs hy, q.apply_symm_apply y⟩
  obtain ⟨u, hu, hz⟩ := exists_euclidean_chart_test e hi η
  let G (x : X) := conj (g x) * hw.fiberLaplacian Ω u x
  have hc : HasCompactSupport (u : X → ℂ) := by
    have hsub : q ⁻¹' tsupport η ⊆ e.val.target := by
      intro z hz
      obtain ⟨w, hw, he⟩ := hi (η.tsupport_subset hz)
      exact q.injective he ▸ hw
    have hk := (q.toHomeomorph.isCompact_preimage.mpr η.hasCompactSupport).image_of_continuousOn
      (e.val.continuousOn_symm.mono hsub)
    refine HasCompactSupport.of_support_subset_isCompact hk ?_
    intro x hx
    exact by_contra fun h ↦ hx (hz x h).self_of_nhds
  have hG : Integrable G (hw.measureOfVolume Ω) :=
    hg.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (hw.smooth_fiberLaplacian Ω u).continuous (hw.hasCompactSupport_fiberLaplacian Ω hc)
  have hsupport (x : X) (hx : x ∉ a.source ∩ a ⁻¹' (U : Set E)) : G x = 0 := by
    have hzero : (u : X → ℂ) =ᶠ[𝓝 x] 0 := by
      apply hz
      rintro ⟨z, hz', rfl⟩
      have hzu : q z ∈ (U : Set E) := η.tsupport_subset hz'
      have hzt : z ∈ e.val.target := by
        have hh : q.symm (q z) ∈ e.val.target := hs hzu
        rwa [q.symm_apply_apply] at hh
      apply hx
      refine ⟨e.val.map_target hzt, ?_⟩
      change q (e.val (e.val.symm z)) ∈ (U : Set E)
      rwa [e.val.right_inv hzt]
    exact mul_eq_zero_of_right _ (hw.fiberLaplacian_eq_zero_of_eventuallyEq_zero Ω hzero)
  have hvan : (∫ y in a.target, (d y : ℂ) * G (a.symm y)) = 0 := by
    rw [(density_transfer a hpos hd hm hG).2,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
        hsupport x (fun h ↦ hx h.1))]
    exact ht u hc
  rw [← hvan, ← Measure.restrict_restrict_of_subset hs, ← integral_indicator U.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem a.open_target.measurableSet] with y hy
  by_cases hyU : y ∈ (U : Set E)
  · rw [indicator_of_mem hyU]
    have he : hw.fiberLaplacian Ω u (a.symm y) = hw.chartFiberLaplacian Ω e η y :=
      hw.fiberLaplacian_apply_of_eventuallyEq Ω u e (show q.symm y ∈ e.val.target from hy)
        (hu _ hy)
    dsimp only [G]
    rw [he]
    ring
  · rw [indicator_of_notMem hyU, hsupport (a.symm y) (fun h ↦ hyU (by
        have h' : a (a.symm y) ∈ (U : Set E) := h.2
        rwa [a.right_inv hy] at h')), mul_zero]

/-- An element of the orthogonal complement of the range of the weighted
fiber Laplacian on compactly supported smooth functions
has a smooth representative. -/
theorem exists_smooth_ae_of_compact_fiberLaplacian_tests (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (g : X → ℂ) (hg : MemLp g 2 (hw.measureOfVolume Ω))
    (ht : ∀ u : FunC, HasCompactSupport (u : X → ℂ) →
      (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0) :
    ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ) := by
  let := hw.measureOfVolume_isOpenPosMeasure_of_sigmaCompact Ω
  have hgi : Integrable (fun x ↦ conj (g x)) (hw.measureOfVolume Ω) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hg.integrable (by norm_num))
  apply exists_smooth_ae_of_chart_density_of_sigmaCompact
  intro p
  let e := achart V p
  let a := euclideanChart e
  obtain ⟨d, hpos, hd, hm⟩ := hw.exists_smooth_measure_density Ω p
  refine ⟨d, hpos, hd, hm, ?_⟩
  have hsub : (potentialDomain e ⊤ : Set E) ⊆ a.target := fun _ hy ↦ hy.1
  have hloc := ((density_transfer a hpos hd.continuousOn hm hgi).1.mono_set
    hsub).locallyIntegrableOn
  have hp : a p ∈ potentialDomain e ⊤ :=
    ⟨a.map_source (mem_chart_source V p), mem_univ _⟩
  obtain ⟨W, r, ho, hpW, hW, hr, he⟩ := hw.exists_smooth_ae_of_chartFiberLaplacian_tests
    Ω e hloc (hw.chart_tests Ω g hgi ht e hpos hd.continuousOn hm) hp
  exact ⟨W, r, ho, hpW, hW.trans hsub, hr, he⟩

end

variable [CompactSpace X]

/-- An element of the orthogonal complement of the range of the weighted
fiber Laplacian on smooth functions has a smooth representative. -/
theorem exists_smooth_ae_of_fiberLaplacian_tests (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) (g : X → ℂ) (hg : MemLp g 2 (hw.measureOfVolume Ω))
    (ht : ∀ u, (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0) :
    ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ) := by
  let := hw.measureOfVolume_finite Ω
  exact hw.exists_smooth_ae_of_compact_fiberLaplacian_tests Ω g hg fun u _ ↦ ht u

end LeanGeometry.Kahler.IsPositiveForm
