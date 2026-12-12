module

public import LeanGeometry.GMT.QValued.DLSTheorem08
import LeanGeometry.GMT.QValued.DLSLipschitzTest

/-! # Classical traces of real tests and Euclidean embeddings

De Lellis–Spadaro, Propositions 2.10 and 4.5, exponent two. For each
real Lipschitz test we construct a scalar Sobolev element and identify
the value of the continuous linear trace operator on that element.
Injective Lipschitz embeddings can be tested coordinate by coordinate.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Filter Bornology Set TauCeti
open scoped NNReal
attribute [local instance] matchingMetric
local instance matchingTraceMeasurable (Q : ℕ) (E : Type*) [NormedAddCommGroup E] :
    MeasurableSpace (Sym E Q) := borel _

variable {n N Q : ℕ} {Ω : Opens (Source (n+1))}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => Source (n+1)
variable {f a b : Source (n+1) → Sym E Q} {K : ℝ≥0} {φ : Sym E Q → ℝ}

/-- Changing the boundary value on a surface-null set preserves the trace. -/
theorem HasSobolevTrace.congr_boundary (ha : HasSobolevTrace Ω f a)
    (he : a =ᵐ[dlsBoundaryMeasure Ω] b) : HasSobolevTrace Ω f b := by
  have hp := boundary_ae_eq_iff_probes.mp he
  exact ⟨ha.1.congr he,fun T => (ha.2.1 T).ae_eq (hp T),
    fun T => (ha.2.2 T).congr EventuallyEq.rfl (hp T)⟩

/-- DLS (4.11) for a single real Lipschitz test at exponent two. -/
theorem HasSobolevTrace.classical_test (ha : HasSobolevTrace Ω f a)
    (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω 2 f)
    (hφ : LipschitzWith K φ) :
    ∃ w : W1p volume Ω 2, (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] φ ∘ f ∧
      (dlsScalarTrace h hb w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] φ ∘ a := by
  obtain ⟨b,hb'⟩ := hf.2.2
  obtain ⟨hu,hg⟩ := hb'.lipschitz_test (Ω := Ω) hf.1 hb hφ
  choose g hg hd _ using hg
  obtain ⟨w,hw,_⟩ := dls_w1p_of_weak_partials (Ω := Ω) hu hg hd
  exact ⟨w,hw,(dls_ballAverage_iff_trace h hb hw).mp
    (ha.lipschitz_trace hb (h.scalarTraceExists hb) hf hφ).2⟩

/-- The trace is characterized by all real Lipschitz tests. No measurability
of the proposed trace needs to be assumed. -/
theorem dls_proposition_4_5_iff_two (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω 2 f) :
    HasSobolevTrace Ω f a ↔ ∀ {K : ℝ≥0} (φ : Sym E Q → ℝ), LipschitzWith K φ →
      ∃ w : W1p volume Ω 2, (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] φ ∘ f ∧
        (dlsScalarTrace h hb w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] φ ∘ a := by
  refine ⟨fun ha _ _ hφ => ha.classical_test h hb hf hφ,fun ht => ?_⟩
  obtain ⟨b,hb',_⟩ := h.trace_exists hb hf
  apply hb'.congr_boundary
  apply boundary_ae_eq_iff_probes.mpr
  intro T
  have hl : LipschitzWith 1 (fun x => matchingDist x T) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact dist_dist_dist_le_left x y T
  obtain ⟨w,hw,ht'⟩ := ht _ hl
  exact (hb'.2.2 T).unique ((dls_ballAverage_iff_trace h hb hw).mpr ht')

/-- DLS 2.10 for p = 2. It suffices to compare the scalar traces of the
coordinates of any injective Lipschitz map into a Euclidean space. -/
theorem dls_proposition_2_10_embedding_two (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω 2 f)
    {ξ : Sym E Q → Source N} (hξ : LipschitzWith K ξ) (hi : Function.Injective ξ) :
    HasSobolevTrace Ω f a ↔ ∀ i : Fin N, ∃ w : W1p volume Ω 2,
      (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] (fun x => ξ (f x) i) ∧
      (dlsScalarTrace h hb w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] fun x => ξ (a x) i := by
  have hl (i : Fin N) : LipschitzWith K (fun x => ξ x i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply le_trans _ (hξ.dist_le_mul x y)
    rw [dist_eq_norm,dist_eq_norm]
    exact PiLp.norm_apply_le (ξ x - ξ y) i
  refine ⟨fun ha i => ha.classical_test h hb hf (hl i),fun ht => ?_⟩
  obtain ⟨b,hb',_⟩ := h.trace_exists hb hf
  apply hb'.congr_boundary
  have he (i : Fin N) : ∀ᵐ x ∂dlsBoundaryMeasure Ω, ξ (b x) i = ξ (a x) i := by
    obtain ⟨w,hw,ht'⟩ := ht i
    exact (hb'.lipschitz_trace hb (h.scalarTraceExists hb) hf (hl i)).2.unique
      ((dls_ballAverage_iff_trace h hb hw).mpr ht')
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact hi (PiLp.ext fun i => hx i)

end LeanGeometry.QValued
