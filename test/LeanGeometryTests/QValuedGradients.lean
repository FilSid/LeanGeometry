module

import LeanGeometry.GMT.QValued
import Mathlib.Util.AssertNoSorry

/-! Tests for DLS Theorem 2.4 and Propositions 2.20, 4.1 and 4.2.
The Euclidean embedding and distortion are chosen before the Sobolev data. -/

noncomputable section
namespace LeanGeometryTests.QValuedGradients
open LeanGeometry.QValued TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n N Q : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {f : Source m → Sym (Source n) Q}
local notation "μ" => volume.restrict (Ω : Set (Source m))

-- The common function ψ works for every test, also at p = 1 and ∞.
example (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p) :
    MemMetricSobolev Ω p f ↔ ∃ ψ : Source m → ℝ, MemLp ψ p μ ∧ 0 ≤ᵐ[μ] ψ ∧
      ∀ (φ : Sym (Source n) Q → ℝ) (K : ℝ≥0), LipschitzWith K φ →
        MemLp (φ ∘ f) p μ ∧ ∃ V : Source m → Source m, MemLp V p μ ∧
          (∀ j, IsWeakPartial Ω (φ ∘ f) (fun x => V x j) j) ∧
          ∀ᵐ x ∂μ, ‖V x‖ ≤ K * ψ x :=
  dls_proposition_4_1 hb hp

example [NeZero n] [NeZero Q] :
    ∃ (N : ℕ) (C : ℝ≥0) (ξ : Sym (Source n) Q → Source N),
      0 < C ∧ Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      (∀ a b, dist a b ≤ C * dist (ξ a) (ξ b)) ∧
      ∀ (m : ℕ) (Ω : Opens (Source m)), IsBounded (Ω : Set (Source m)) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : Source m → Sym (Source n) Q,
        (MemMetricSobolev Ω p f ↔ ∃ G, DLSVectorGradient Ω p (ξ ∘ f) G) ∧
        (MemMetricSobolev Ω p f →
          ∃ b G, IsLeastSobolevBound Ω p f b ∧ DLSVectorGradient Ω p (ξ ∘ f) G ∧
            ∀ᵐ x ∂volume.restrict (Ω : Set (Source m)),
              dlsGradientSize (fun j y => ‖G j y‖) x ≤ dlsGradientSize b x ∧
              dlsGradientSize b x ≤ C * dlsGradientSize (fun j y => ‖G j y‖) x) :=
  dls_theorem_2_4 Q n

-- For every representative of the vector derivative the actual integral
-- of the sum of the squares is the Dirichlet energy.
example (hb : IsBounded (Ω : Set (Source m))) {ξ : Sym (Source n) Q → Source N}
    (hi : Function.Injective ξ) (hξ : LipschitzWith 1 ξ)
    (hloc : ∀ a, ∃ δ > (0 : ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t)
    (hf : MemMetricSobolev Ω 2 f) :
    (∃ G, DLSVectorGradient Ω 2 (ξ ∘ f) G) ∧
      ∀ G, DLSVectorGradient Ω 2 (ξ ∘ f) G →
        HasDirichletEnergy Ω f (∫ x in (Ω : Set (Source m)), ∑ j, ‖G j x‖ ^ 2) := by
  obtain ⟨_,F,_,hF,_,hD⟩ := dls_proposition_2_20 hb hi hξ hloc hf
  refine ⟨⟨F,hF⟩,fun G hG => ?_⟩
  have he : (fun x => ∑ j, ‖G j x‖ ^ 2) =ᵐ[μ] (fun x => ∑ j, ‖F j x‖ ^ 2) := by
    filter_upwards [ae_all_iff.mpr (hG.ae_eq hF)] with x hx
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]
  rwa [integral_congr_ae he]

example {m n Q : ℕ} {Ω : Set (Source m)} {p : ℝ≥0∞}
    {f : Source m → Sym (Source n) Q} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hf : MemMetricSobolev Ω p f) :
    ∃ b, IsLeastSobolevBound Ω p f b ∧
      ∀ T : ℕ → Sym (Source n) Q, DenseRange T →
      ∃ g : Fin m → ℕ → Source m → ℝ,
        (∀ j k, MemLp (g j k) p (volume.restrict Ω) ∧
          IsWeakPartial Ω (fun x => matchingDist (f x) (T k)) (g j k) j) ∧
        (∀ j, b j =ᵐ[volume.restrict Ω] (fun x => ⨆ k, |g j k x|)) ∧
        (∀ j (c : Source m → ℝ), (∀ k, ∀ᵐ x ∂volume.restrict Ω, |g j k x| ≤ c x) →
          b j ≤ᵐ[volume.restrict Ω] c) := by
  obtain ⟨b,hb,_,hs⟩ := dls_proposition_4_2 hΩ hbd hf
  refine ⟨b,hb,fun T hT => ?_⟩
  choose g hg using fun j k => (hb.1.2 (T k)).2 j
  have hw := fun j k => And.intro (hg j k).1 (hg j k).2.1
  have he := hs T hT g hw
  refine ⟨g,hw,he,fun j c hc => ?_⟩
  filter_upwards [he j,ae_all_iff.mpr hc] with x hx hcx using hx.trans_le (ciSup_le hcx)

example (X : Type*) [MetricSpace X] [CompleteSpace X] [SeparableSpace X] :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B),
      CompleteSpace B ∧ SeparableSpace B ∧ ∃ i : X → B, Isometry i :=
  dls_separable_banach_embedding X

example (m n Q : ℕ) {p : ℝ} (hp : 1 ≤ p) (hm : p < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 < r → ∀ (c : Source m) (K : ℝ≥0)
      (f : Source m → Sym (EuclideanSpace ℝ (Fin n)) Q),
      MemMetricSobolev (ball c r) (ENNReal.ofReal p) f →
      LipschitzOnWith K f (ball c r) → ∃ b, IsLeastSobolevBound (ball c r) (ENNReal.ofReal p) f b ∧
      ∀ z ∈ ball c r, ∫ x in ball c r, matchingDist (f x) (f z) ^ p ≤
        C * r ^ (p + m - 1) * ∫ x in ball c r,
          (Real.sqrt (∑ j, (b j x)^2)) ^ p * ‖x-z‖ ^ (1 - (m : ℝ)) := by
  obtain ⟨C,hC,h⟩ := dls_lemma_4_11 (E := EuclideanSpace ℝ (Fin n)) m hp hm
  exact ⟨C,hC,fun r hr c => h r hr c Q⟩

end LeanGeometryTests.QValuedGradients

assert_no_sorry LeanGeometry.QValued.dls_aemeasurable_of_dense_probes
assert_no_sorry LeanGeometry.QValued.dls_separable_banach_embedding
assert_no_sorry LeanGeometry.QValued.dls_segment_kernel_bound
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.riesz_bound
assert_no_sorry LeanGeometry.QValued.dls_lemma_4_11
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.le_lipschitzOn
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.lipschitz_probe_gradient
assert_no_sorry LeanGeometry.QValued.dls_scalar_segment_rpow
assert_no_sorry LeanGeometry.QValued.dls_riesz_weight_integrable
assert_no_sorry LeanGeometry.QValued.dls_scalar_riesz_bound
assert_no_sorry LeanGeometry.QValued.dls_sobolev_bound_iff_dense
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.isLeastSobolevBound_iSup
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_2
assert_no_sorry LeanGeometry.QValued.dls_dominated_subseq
assert_no_sorry LeanGeometry.QValued.dls_dominated_weak_partial
assert_no_sorry LeanGeometry.QValued.dls_dominated_weak_partial_of_bound
assert_no_sorry LeanGeometry.QValued.IsWeakPartial.line
assert_no_sorry LeanGeometry.QValued.dls_partial_of_line
assert_no_sorry LeanGeometry.QValued.DLSScalarBound
assert_no_sorry LeanGeometry.QValued.DLSScalarBound.affine
assert_no_sorry LeanGeometry.QValued.dls_posPart_partial
assert_no_sorry LeanGeometry.QValued.DLSScalarBound.min
assert_no_sorry LeanGeometry.QValued.dls_partial_zero_on_level
assert_no_sorry LeanGeometry.QValued.dls_partial_eq_on
assert_no_sorry LeanGeometry.QValued.DLSScalarBound.of_countable_coincidence
assert_no_sorry LeanGeometry.QValued.dls_scalarBound_of_inf
assert_no_sorry LeanGeometry.QValued.dls_lipschitz_of_distance_bounds
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.lipschitz_test
assert_no_sorry LeanGeometry.QValued.dls_scalar_gradient_bound
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_1
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.ae_eq
assert_no_sorry LeanGeometry.QValued.dls_vectorGradient_of_coordinates
assert_no_sorry LeanGeometry.QValued.dls_norm_witness
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.inner
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.dist
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.lipschitz_test
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.vectorGradient
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.vectorGradient_le
assert_no_sorry LeanGeometry.QValued.dls_factor_distance
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.sobolevBound
assert_no_sorry LeanGeometry.QValued.dlsGradientSize
assert_no_sorry LeanGeometry.QValued.dlsGradientSize_le_mul
assert_no_sorry LeanGeometry.QValued.dls_sobolev_iff_vectorGradient
assert_no_sorry LeanGeometry.QValued.dls_extrinsic_gradient_bounds
assert_no_sorry LeanGeometry.QValued.dls_theorem_2_4
assert_no_sorry LeanGeometry.QValued.dls_countable_isometry_cover
assert_no_sorry LeanGeometry.QValued.dls_white_partial_eq
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_20
assert_no_sorry LeanGeometry.QValued.dls_white_energy_embedding
assert_no_sorry LeanGeometry.QValued.dls_filter_limit_of_dense_probes
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.le_local_lipschitz
