module

public import LeanGeometry.Bridges.Kahler.PrimitiveCriterion
public import LeanGeometry.Bridges.Kahler.ConeVolume
import Mathlib.MeasureTheory.Function.Jacobian
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureRestriction

/-! # Projected densities in embedded charts

A single density family in linear coordinates determines representatives on
every regular base ball. The absolute real Jacobian of the inverse chart is
independent of flow time, so the logarithmic concavity passes to each ball.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff ENNReal
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E(" k ")" => EuclideanSpace ℂ (Fin k)

private theorem map_density_on_chart {d : ℕ} {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] {μ : Measure X} {ν : Measure U} {D : Set X} {ι : U → X}
    (hι : Measurable ι) (hν : ν.map ι = μ.restrict D) (hD : MeasurableSet D)
    {Q : X → E(d)} (hQ : Measurable Q) {P : U → E(d)} (hP : Measurable P)
    {B : Set E(d)} (hB : MeasurableSet B) {F : E(d) → E(d)}
    (hF : ∀ y ∈ B, DifferentiableAt ℝ F y) (hi : InjOn F B)
    (hpre : Q ⁻¹' (F '' B) ⊆ D) (hp : ∀ x, P x ∈ B) (he : ∀ x, F (P x) = Q (ι x))
    {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) {M : E(d) → ℝ}
    (hmap : (μ.withDensity ρ).map Q = volume.withDensity (fun y ↦ ENNReal.ofReal (M y))) :
    (ν.withDensity (ρ ∘ ι)).map P = (volume.restrict B).withDensity
      (fun y ↦ ENNReal.ofReal (|(fderiv ℝ F y).det| * M (F y))) := by
  have hweight : (ν.withDensity (ρ ∘ ι)).map ι = (μ.withDensity ρ).restrict D := by
    rw [restrict_withDensity hD, ← hν]
    ext1 s hs
    rw [withDensity_apply _ hs, Measure.restrict_map hι hs, lintegral_map hρ hι,
      Measure.map_apply hι hs, withDensity_apply _ (hι hs)]
    rfl
  ext1 s hs
  have hsB := hs.inter hB
  have hder : ∀ y ∈ s ∩ B, HasFDerivWithinAt F (fderiv ℝ F y) (s ∩ B) y :=
    fun y hy ↦ (hF y hy.2).hasFDerivAt.hasFDerivWithinAt
  have hi' := hi.mono (inter_subset_right (s := s))
  have hA := measurable_image_of_fderivWithin hsB hder hi'
  have hq : Q ⁻¹' (F '' (s ∩ B)) ⊆ D :=
    (preimage_mono (image_mono inter_subset_right)).trans hpre
  have hset : P ⁻¹' s = ι ⁻¹' (Q ⁻¹' (F '' (s ∩ B))) := by
    ext x
    constructor
    · exact fun hx ↦ ⟨P x, ⟨hx, hp x⟩, he x⟩
    · rintro ⟨y, ⟨hy, hyB⟩, hyx⟩
      change P x ∈ s
      exact (hi hyB (hp x) (hyx.trans (he x).symm)) ▸ hy
  rw [Measure.map_apply hP hs, hset, ← Measure.map_apply hι (hQ hA), hweight,
    Measure.restrict_apply (hQ hA), inter_eq_left.mpr hq, ← Measure.map_apply hQ hA,
    hmap, withDensity_apply _ hA, withDensity_apply _ hs, Measure.restrict_restrict hs,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsB hder hi']
  simp only [ENNReal.ofReal_mul (abs_nonneg _)]

private theorem concaveOn_log_const_mul {f : ℝ → ℝ} (hp : ∀ t, 0 < f t)
    (hc : ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (f t))) (c : ℝ) :
    ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (c * f t)) := by
  by_cases hz : c = 0
  · simp only [hz, zero_mul]
    exact concaveOn_const _ (convex_Ici _)
  simp only [Real.log_mul hz (hp _).ne']
  exact (concaveOn_const _ (convex_Ici _)).add hc


variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}

/-- Log-concavity of global projected densities implies the corresponding
criterion in every embedded chart on the regular locus of a linear base. -/
theorem IsPositiveForm.hasConcaveProjectionDensities_of_global (hw : IsPositiveForm w)
    {π : X → V(d)} (hπ : Continuous π) (ρ : ℝ → X → ℝ) (hρ : ∀ t, Continuous (ρ t))
    (M : ℝ → V(d) → ℝ) (hM : ∀ t, Continuous (M t)) (hp : ∀ t y, 0 < M t y)
    (hc : ∀ y, ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (M t y)))
    (hmap :
      letI : MeasurableSpace X := borel X
      ∀ t, ((hw.measureOfVolume hw.volume).withDensity (fun x ↦ ENNReal.ofReal (ρ t x))).map
        (euclideanModelEquiv d ∘ π) =
          (MeasureTheory.volume : Measure E(d)).withDensity
            (fun y ↦ ENNReal.ofReal (M t ((euclideanModelEquiv d).symm y)))) :
    HasConcaveProjectionDensities hw ρ π id d := by
  intro g B U hU₀ hUσ _ hB hU
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let e := euclideanModelEquiv d
  let F : E(d) → E(d) := e ∘ g.symm ∘ e.symm
  let P := fun x : U ↦ e (g (π x.val))
  have hF (y : E(d)) (hy : y ∈ B) : DifferentiableAt ℝ F y := by
    have h := (hB y hy).2.2.2.1
    rw [g.right_inv (hB y hy).1] at h
    have hg : DifferentiableAt ℝ g.symm (e.symm y) :=
      (h.differentiableAt (by simp)).restrictScalars ℝ
    exact e.differentiableAt.comp y (hg.comp y e.symm.differentiableAt)
  have hi : InjOn F B := by
    intro y hy z hz he
    exact e.symm.injective (g.symm.injOn (hB y hy).1 (hB z hz).1 (e.injective he))
  have hpre : (e ∘ π) ⁻¹' (F '' (B : Set E(d))) ⊆ (U : Set X) := by
    rintro x ⟨y, hy, he⟩
    have h : g.symm (e.symm y) = π x := e.injective he
    apply (hU x).mpr
    rw [← h, g.right_inv (hB y hy).1, e.apply_symm_apply]
    exact ⟨g.map_target (hB y hy).1, hy⟩
  have hP : Measurable P := by
    refine (e.continuous.comp (f := fun x : U ↦ g (π x.val)) ?_).measurable
    exact continuous_iff_continuousAt.mpr fun x ↦
      (g.continuousAt ((hU x.val).mp x.property).1).comp (f := π ∘ Subtype.val)
        (hπ.comp continuous_subtype_val).continuousAt
  have he (x : U) : F (P x) = e (π x.val) := by
    unfold F P
    rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply,
      g.left_inv ((hU x.val).mp x.property).1]
  let J := fun y ↦ |(fderiv ℝ F y).det|
  let m := fun t y ↦ M t (e.symm (F y))
  refine ⟨fun t y ↦ J y * m t y, ?_, ?_, ?_⟩
  · intro t _
    have hJ : Measurable J :=
      continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
        (measurable_fderiv ℝ F))
    have hFc : ContinuousOn F B :=
      fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt
    have hm : ContinuousOn (m t) B := (hM t).comp_continuousOn
      (e.symm.continuous.comp_continuousOn hFc)
    exact hJ.aemeasurable.mul (hm.aemeasurable B.isOpen.measurableSet)
  · exact ae_of_all _ fun y ↦ concaveOn_log_const_mul (fun t ↦ hp t (e.symm (F y)))
      (hc (e.symm (F y))) (J y)
  · intro t _
    have h := hmap t
    rw [hw.measureOfVolume_volume] at h
    exact map_density_on_chart continuous_subtype_val.measurable
      (hw.map_volume_restrictClosed U) U.isOpen.measurableSet
      (e.continuous.comp hπ).measurable hP B.isOpen.measurableSet hF hi hpre
      (fun x ↦ ((hU x.val).mp x.property).2) he (hρ t).measurable.ennreal_ofReal
      (M := M t ∘ e.symm) h

end LeanGeometry.Kahler
