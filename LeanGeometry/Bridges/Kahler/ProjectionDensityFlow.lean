module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFlow
public import LeanGeometry.Geometry.Kahler.LogVolumeOrbit
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Ring

/-! # The density of normalized transport on a Euclidean base

Take the pullback in Xu–Zhang Lemma 3.3 by pushing the measure forward
at negative time. Change of variables uses the real Jacobian at positive
time, which is the squared modulus of the complex determinant.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter Set
open Real (exp)
open scoped ContDiff Manifold ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {d : ℕ}

/-- A holomorphic homeomorphism pulls back any Euclidean density by
multiplying its composition with the squared complex Jacobian. -/
theorem map_withDensity_of_holomorphic_homeomorph
    (F : V(d) ≃ₜ V(d)) (hF : Differentiable ℂ F) (m : V(d) → ℝ≥0∞) :
    let e := euclideanModelEquiv d
    ((MeasureTheory.volume : Measure E(d)).withDensity (m ∘ e.symm)).map (e ∘ F.symm ∘ e.symm) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (Complex.normSq (fderiv ℂ F (e.symm y)).toLinearMap.det) * m (F (e.symm y))) := by
  intro e
  let L := (e.symm.toHomeomorph.trans F).trans e.toHomeomorph
  have hL (y : E(d)) : DifferentiableAt ℝ L y :=
    e.differentiableAt.comp y (((hF _).restrictScalars ℝ).comp y e.symm.differentiableAt)
  have hd (y : E(d)) : (fderiv ℝ L y).det =
      Complex.normSq (fderiv ℂ F (e.symm y)).toLinearMap.det := by
    have hcomp := e.hasFDerivAt.comp (e.symm y) ((hF _).restrictScalars ℝ).hasFDerivAt
    have ht := hcomp.comp y e.symm.hasFDerivAt
    have he : (fderiv ℝ L y).toLinearMap = e.toLinearEquiv.toLinearMap.comp
        ((fderiv ℝ F (e.symm y)).toLinearMap.comp e.symm.toLinearEquiv.toLinearMap) :=
      congrArg ContinuousLinearMap.toLinearMap ht.fderiv
    change LinearMap.det _ = _
    rw [he]
    refine (LinearMap.det_conj (fderiv ℝ F (e.symm y)).toLinearMap e.toLinearEquiv).trans ?_
    rw [(hF _).fderiv_restrictScalars ℝ]
    change LinearMap.det ((fderiv ℂ F (e.symm y)).toLinearMap.restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  change ((MeasureTheory.volume : Measure E(d)).withDensity (m ∘ e.symm)).map L.symm = _
  ext1 s hs
  rw [Measure.map_apply L.symm.continuous.measurable hs, withDensity_apply _
    (L.symm.continuous.measurable hs), withDensity_apply _ hs, L.preimage_symm,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun x _ ↦ (hL x).hasFDerivAt.hasFDerivWithinAt) L.injective.injOn]
  refine lintegral_congr fun y ↦ ?_
  rw [hd, abs_of_nonneg (Complex.normSq_nonneg _)]
  change _ * m (e.symm (e (F (e.symm y)))) = _
  rw [e.symm_apply_apply]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- The normalized scalar transport projects to the pullback density
on the same base, for any descended holomorphic flow. -/
theorem IsPositiveForm.map_scalarTransport_eq_holomorphicDensity (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    {π : X → V(d)} (hπ : Continuous π)
    (Ψ : Flow ℝ V(d)) (hΨ : ∀ t, Differentiable ℂ (Ψ t))
    (heq : ∀ t x, π (Φ t x) = Ψ t (π x))
    {r : ℕ} (hn : n = d + r) {m : V(d) → ℝ}
    (hμ : letI : MeasurableSpace X := borel X
          (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ π) =
            (MeasureTheory.volume : Measure E(d)).withDensity
              (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y)))) :
    letI : MeasurableSpace X := borel X
    ∀ t : ℝ, ((hw.measureOfVolume hw.volume).withDensity
      (fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) t x))).map (euclideanModelEquiv d ∘ π) =
        (MeasureTheory.volume : Measure E(d)).withDensity (fun y ↦
          let z := (euclideanModelEquiv d).symm y
          ENNReal.ofReal (exp (-2 * a * d * t) *
            (Complex.normSq (fderiv ℂ (Ψ t) z).toLinearMap.det * m (Ψ t z)))) := by
  intro t
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let e := euclideanModelEquiv d
  have h := hw.map_scalarTransport_eq_of_equivariant he Φ hγ hreg hπ Ψ heq
    (S := univ) MeasurableSet.univ (fun _ _ _ ↦ mem_univ _) hn t
  simp only [Measure.restrict_univ, ← hw.measureOfVolume_volume] at h
  rw [← BorelSpace.measurable_eq (α := V(d))] at h
  let L := e ∘ Ψ (-t) ∘ e.symm
  have hL : Measurable L :=
    (e.continuous.comp ((Ψ.continuous_toFun _).comp e.symm.continuous)).measurable
  have hc : e ∘ Ψ (-t) = L ∘ e := by
    funext z
    simp only [L, Function.comp_apply, e.symm_apply_apply]
  have hD := map_withDensity_of_holomorphic_homeomorph (Ψ.toHomeomorph t)
    (hΨ t) (ENNReal.ofReal ∘ m)
  rw [← Measure.map_map e.continuous.measurable hπ.measurable, h,
    Measure.map_smul _ e.continuous.measurable.aemeasurable,
    Measure.map_map e.continuous.measurable (Ψ.continuous_toFun _).measurable, hc,
    ← Measure.map_map hL e.continuous.measurable, Measure.map_map e.continuous.measurable
      hπ.measurable, hμ]
  refine (congrArg (fun μ : Measure E(d) ↦ ENNReal.ofReal (exp (-2 * a * d * t)) • μ)
    hD).trans ?_
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  rfl

/-- For arbitrary real weights the Jacobian gives the trace term in
the affine normalization of Xu–Zhang Lemma 3.3. -/
theorem IsPositiveForm.map_scalarTransport_eq_diagonalDensity (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    {π : X → V(d)} (hπ : Continuous π) (rate : Fin d → ℝ)
    (heq : ∀ t x, π (Φ t x) = diagonalFlow (fun j ↦ (rate j : ℂ)) t (π x))
    {r : ℕ} (hn : n = d + r) {m : V(d) → ℝ}
    (hμ : letI : MeasurableSpace X := borel X
          (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ π) =
            (MeasureTheory.volume : Measure E(d)).withDensity
              (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y)))) :
    letI : MeasurableSpace X := borel X
    ∀ t : ℝ, ((hw.measureOfVolume hw.volume).withDensity
      (fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) t x))).map (euclideanModelEquiv d ∘ π) =
        (MeasureTheory.volume : Measure E(d)).withDensity (fun y ↦
          ENNReal.ofReal (exp ((2 * (∑ j, rate j) - 2 * a * d) * t) *
            m (diagonalFlow (fun j ↦ (rate j : ℂ)) t ((euclideanModelEquiv d).symm y)))) := by
  intro t
  let Ψ := diagonalFlow (fun j ↦ (rate j : ℂ))
  have hΨ (s : ℝ) : Differentiable ℂ (Ψ s) :=
    differentiable_pi.mpr fun j ↦
      (differentiable_const (Complex.exp ((rate j : ℂ) * s))).mul (differentiable_apply j)
  rw [hw.map_scalarTransport_eq_holomorphicDensity he Φ hγ hreg hπ Ψ hΨ heq hn hμ t]
  congr 1
  funext y
  simp only [Ψ, normSq_det_fderiv_diagonalFlow, Complex.ofReal_re, ← mul_assoc, ← Real.exp_add]
  congr 3
  ring

end LeanGeometry.Kahler
