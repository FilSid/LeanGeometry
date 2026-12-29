module

public import LeanGeometry.Bridges.Kahler.HorizontalRicci
public import LeanGeometry.Geometry.Kahler.ChartRepresentative
import LeanGeometry.Geometry.Kahler.PrimitiveVelocity
import Mathlib.LinearAlgebra.Trace

/-! # Compactness from an almost everywhere projection

If the complex projection rank is positive, the Ricci determinant
vanishes almost everywhere in each chart. Continuity contradicts a
single point of positive Ricci curvature. At rank zero the rescaled
metric vanishes almost everywhere. Its pairing with the gradient
then forces the proper limit potential to vanish everywhere.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Matrix MeasureTheory Filter Set Real
open scoped Manifold ContDiff ComplexOrder Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem zero_of_trace_zero {P : Mat} (hp : P ^ 2 = P) (ht : P.trace = 0) : P = 0 := by
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, ← sq, hp]
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero h
    ((Matrix.trace_toLin'_eq P).trans ht)

private theorem singular_of_positive_trace {W A R : Mat} (hw : W.PosDef)
    (hp : (W⁻¹ * A) ^ 2 = W⁻¹ * A) (ht : (W⁻¹ * A).trace ≠ 0)
    (hr : ∀ v : V, (star v ⬝ᵥ (A *ᵥ v)).re = (star v ⬝ᵥ (W *ᵥ v)).re → R *ᵥ v = 0) :
    R.det = 0 := by
  let P := W⁻¹ * A
  have hP : P ≠ 0 := fun h ↦ ht (by rw [show W⁻¹ * A = 0 from h, trace_zero])
  obtain ⟨u,hu⟩ := not_forall.mp (mt Matrix.ext_iff_mulVec.mpr hP)
  rw [zero_mulVec] at hu
  have he : W * P = A := W.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hw.det_pos.ne')
  have hfix : A * P = A := by
    change P ^ 2 = P at hp
    rw [← he, Matrix.mul_assoc, ← sq, hp]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨P *ᵥ u,hu,hr _ ?_⟩
  rw [mulVec_mulVec, mulVec_mulVec, hfix, he]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

private theorem zero_of_ae_zero_in_chart {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Zero Y]
    (e : Chart n X) (p : V → Y) (hc : ∀ z ∈ e.val.target, ContinuousAt p z)
    (he : ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤), p ((euclideanModelEquiv n).symm y) = 0)
    {z : V} (hz : z ∈ e.val.target) : p z = 0 := by
  let D := potentialDomain e ⊤
  have hc' : ContinuousOn (p ∘ (euclideanModelEquiv n).symm) D :=
    fun _ hy ↦ ((hc _ hy.1).comp (euclideanModelEquiv n).symm.continuousAt).continuousWithinAt
  have he' : (p ∘ (euclideanModelEquiv n).symm) =ᵐ[volume.restrict D] fun _ ↦ (0 : Y) := he
  have hmem : euclideanModelEquiv n z ∈ D :=
    ⟨show (euclideanModelEquiv n).symm (euclideanModelEquiv n z) ∈ e.val.target by
      rwa [ContinuousLinearEquiv.symm_apply_apply], trivial⟩
  have h := Measure.eqOn_open_of_ae_eq he' D.isOpen hc' continuousOn_const hmem
  simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- A positive Ricci point forces compactness when the rescaled metric
has an almost everywhere projection of constant rank and the rescaled
potential has a proper pointwise limit. -/
theorem compactSpace_of_ae_projection (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (hp : ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v])
    (b : ℝ) (G : X → ℝ) (hproper : IsProperMap G)
    (hlim : ∀ x, Tendsto (fun s ↦ exp (-2 * a * s) * (f (Φ s x) + b)) atTop (𝓝 (G x)))
    {d : ℕ} (hae : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let P := (metricMatrix w e z)⁻¹ * limUnder atTop (rescaledMetricMatrix w Φ a e z)
      P ^ 2 = P ∧ P.trace = (d : ℂ)) : CompactSpace X := by
  have hd : d = 0 := by
    by_contra h
    obtain ⟨e,z,hz,hpos⟩ := hp
    have hdet : (metricMatrix hs.positive.ricci e z).det = 0 := by
      refine zero_of_ae_zero_in_chart e (fun y ↦ (metricMatrix hs.positive.ricci e y).det)
        (fun _ hy ↦ (metricMatrix_det_contDiffAt _ e hy).continuousAt) ?_ hz
      filter_upwards [hae e, ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy hyD
      have ht := hy.2.trans_ne (Nat.cast_ne_zero.mpr h)
      exact singular_of_positive_trace (hs.positive.posDef e hyD.1) hy.1 ht
        (hs.ricci_mulVec_eq_zero_of_limit_eq hR Φ hγ hreg e hyD.1)
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h₀ := hpos v hv
    rw [metricMatrix_eval _ e hz, mulVec_smul, he, smul_zero, dotProduct_zero,
      Complex.zero_im, mul_zero] at h₀
    exact lt_irrefl _ h₀
  subst d
  have hg (x : X) : G x = 0 := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    rw [← e.val.left_inv hx]
    refine zero_of_ae_zero_in_chart e (G ∘ e.val.symm)
      (fun _ hz ↦ hproper.continuous.continuousAt.comp (e.val.continuousAt_symm hz)) ?_
      (e.val.map_source hx)
    filter_upwards [hae e, ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy hyD
    let z := (euclideanModelEquiv n).symm y
    have hz : z ∈ e.val.target := hyD.1
    let Q := hs.positive.chartGradient f e z
    let A := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    have hp₀ := zero_of_trace_zero hy.1 (hy.2.trans Nat.cast_zero)
    have hA : A = 0 := by
      rw [← (metricMatrix w e z).mul_nonsing_inv_cancel_left A
        (isUnit_iff_ne_zero.mpr (hs.positive.posDef e hz).det_pos.ne'), hp₀, Matrix.mul_zero]
    have hm := hs.antitone_rescaled_pullbackPairing hR Φ hγ hreg e hz
    have ht := hs.positive.tendsto_rescaled_gradient_pairing f Φ hγ e hz
      (fun t q hq ↦ (hreg t e q z hz hq).1) (hlim (e.val.symm z))
      (hm Q).1 (fun t ↦ ((hm Q).2 t).1)
    have hq := (tendsto_rescaledMetricMatrix w Φ a e hz
      (fun v ↦ ⟨(hm v).1,fun t ↦ ((hm v).2 t).1⟩)).2.2.2.2.1 Q (Complex.I • Q)
    have he := tendsto_nhds_unique ht hq
    unfold A at hA
    rw [hA, zero_mulVec, dotProduct_zero, Complex.zero_im, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_pos zero_lt_two hs.scale_pos).ne'
  have hset : G ⁻¹' ({0} : Set ℝ) = univ := Set.eq_univ_of_forall hg
  exact ⟨hset ▸ hproper.isCompact_preimage isCompact_singleton⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
