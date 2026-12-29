module

public import LeanGeometry.Bridges.Kahler.PrimitiveFibers
public import LeanGeometry.Bridges.Kahler.SmoothVolumeLimit
import Mathlib.Topology.Instances.Matrix

/-! # The smooth limit and its horizontal Ricci kernel

For the regular projection criterion of Xu–Zhang §3, compute the real
trace of the complex Hessian of the unscaled limit G. Any vector in the
image of the projection has full limiting length almost everywhere.
Monotonicity puts these vectors in the Ricci kernel. Extend the product
of the Ricci and projection matrices by continuity, without assuming
that the pointwise matrix limit is continuous.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set MeasureTheory
open Real (exp)
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem scaled_trace_of_primitive (ha : 0 < a) (G p : FunR)
    (hp : ∀ x, p x = G x / a) (e : Chart n X) (z : V)
    (ht : ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace = (d : ℂ)) :
    2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X G) e z).trace.re = 2 * a * d := by
  have hG : G = a • p := by
    apply ContMDiffMap.ext
    intro x
    change G x = a * p x
    rw [hp, mul_div_cancel₀ _ ha.ne']
  rw [hG, map_smul, metricMatrix_smul, Matrix.mul_smul, trace_smul, ht, Complex.smul_re,
    Complex.natCast_re, smul_eq_mul, mul_assoc]

private theorem ricci_mul_projection_of_ae (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X)
    (ha : ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      metricMatrix hw.ricci e z * P = 0) :
    ∀ z ∈ e.val.target, let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      metricMatrix hw.ricci e z * P = 0 := by
  let D := potentialDomain e ⊤
  let T (y : E) := let z := (euclideanModelEquiv n).symm y
    metricMatrix hw.ricci e z * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z)
  have hc : ContinuousOn T D := by
    intro y hy
    let z := (euclideanModelEquiv n).symm y
    have hz : z ∈ e.val.target := hy.1
    have hi : ContinuousAt Ring.inverse (metricMatrix w e z).det := by
      simp only [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hw.posDef e hz).det_pos.ne'
    have hA := (continuousAt_matrix_inv _ hi).comp (metricMatrix_smooth w e hz).continuousAt
    have hB := (metricMatrix_smooth (ddC n X p) e hz).continuousAt
    have hR := (metricMatrix_smooth hw.ricci e hz).continuousAt
    have hmul : Continuous (fun m : M × M ↦ m.1 * m.2) := continuous_fst.matrix_mul continuous_snd
    have hT := hmul.continuousAt.comp (hR.prodMk_nhds (hA.mul hB))
    exact (hT.comp (euclideanModelEquiv n).symm.continuousAt).continuousWithinAt
  have he : T =ᵐ[volume.restrict D] fun _ ↦ (0 : M) := ha
  intro z hz
  have hmem : euclideanModelEquiv n z ∈ D :=
    ⟨show (euclideanModelEquiv n).symm (euclideanModelEquiv n z) ∈ e.val.target by
      rwa [ContinuousLinearEquiv.symm_apply_apply], trivial⟩
  have h := Measure.eqOn_open_of_ae_eq he D.isOpen hc continuousOn_const hmem
  simpa only [T, ContinuousLinearEquiv.symm_apply_apply] using h

private theorem mul_projection_eq_zero {A B R : M} (hA : A.PosDef)
    (hp : (A⁻¹ * B) ^ 2 = A⁻¹ * B)
    (hR : ∀ v : V, (star v ⬝ᵥ (B *ᵥ v)).re = (star v ⬝ᵥ (A *ᵥ v)).re → R *ᵥ v = 0) :
    R * (A⁻¹ * B) = 0 := by
  let P := A⁻¹ * B
  have hAP : A * P = B := A.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hBP : B * P = B := by
    change P ^ 2 = P at hp
    rw [← hAP, Matrix.mul_assoc, ← sq, hp]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← mulVec_mulVec, zero_mulVec]
  apply hR
  change (star (P *ᵥ v) ⬝ᵥ (B *ᵥ (P *ᵥ v))).re = (star (P *ᵥ v) ⬝ᵥ (A *ᵥ (P *ᵥ v))).re
  rw [mulVec_mulVec, mulVec_mulVec, hBP, hAP]

attribute [local instance] realEuclideanModel_manifold
variable {r m : ℕ} {Y : Type*} [TopologicalSpace Y] {π : X → Y} {i : Y → Fin m → ℂ}
    [T3Space X] [PreconnectedSpace X]

/-- With the two regular fiber estimates, the same flow yields the
smooth limit, real Laplacian, projection and its Ricci vanishing. -/
theorem IsKahlerRicciShrinker.smooth_limit_of_regular_fibers
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Function.Surjective π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (hbound : 0 < d → ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (hlog : 0 < d →
      HasConcaveProjectionDensities hs.positive (hs.positive.scalarTransport Φ (a * r)) π i d) :
    ∃ (b : ℝ) (G p : FunR), (∀ x, p x = G x / a) ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, 0 ≤ G x) ∧ (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      ∀ e : Chart n X,
        (∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
          let z := (euclideanModelEquiv n).symm y
          limUnder atTop (rescaledMetricMatrix w Φ a e z) = metricMatrix (ddC n X p) e z) ∧
        ∀ z ∈ e.val.target,
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
          hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z ∧
          2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X G) e z).trace.re = 2 * a * d ∧
          metricMatrix hs.positive.ricci e z * P = 0 := by
  have hv := hs.horizontalVolumeEquality_of_regular_fibers hR Φ hγ σ hπ honto hi hh hregular
    hC hbound hlog
  obtain ⟨b, G, p, hp, hlim, hnonneg, hscale, hsq, ht⟩ := hs.smooth_limit_of_volume_eq hR Φ hγ hv
  obtain ⟨Ψ, _, hΨ, hd⟩ := hs.exists_gradient_flow hR
  have hflow := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
  subst Ψ
  refine ⟨b, G, p, hp, hlim, hnonneg, hscale, hsq, fun e ↦ ⟨(ht e).1, ?_⟩⟩
  have hRic := ricci_mul_projection_of_ae hs.positive p e (by
    filter_upwards [(ht e).1, ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet]
      with y hy hyD
    let z := (euclideanModelEquiv n).symm y
    have hz : z ∈ e.val.target := hyD.1
    refine mul_projection_eq_zero (hs.positive.posDef e hz) ((ht e).2 z hz).1 ?_
    intro v he
    apply hs.ricci_mulVec_eq_zero_of_limit_eq hR Φ hγ hd e hz v
    rw [hy]
    exact he)
  intro z hz
  obtain ⟨hP, htr, hgrad⟩ := (ht e).2 z hz
  exact ⟨hP, htr, hgrad, scaled_trace_of_primitive hs.scale_pos G p hp e z htr, hRic z hz⟩

end LeanGeometry.Kahler
