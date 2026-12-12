module

public import LeanGeometry.GMT.QValued.DLSTraceAll
import LeanGeometry.GMT.QValued.DLSLipschitzTest

/-! # The Q-valued trace for all Sobolev exponents

DLS Definition 0.7, Propositions 2.10 and 4.5. We reconstruct the
boundary map from the scalar mean traces of distance functions. Its
interior density limit determines the trace of every Lipschitz test.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Filter Bornology Set TauCeti
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric matchingBorel

variable {m n N Q : ℕ} {p : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E]

section Boundary

variable {Ω : Opens (Source m)} {f a b : Source m → Sym E Q}

/-- Definition 0.7 at exponent p. The distance functions are tested
separately, so their boundary exceptional sets may be different. -/
@[expose] def HasSobolevTraceAt (Ω : Opens (Source m)) (p : ℝ≥0∞)
    (f a : Source m → Sym E Q) : Prop :=
  AEMeasurable a (dlsBoundaryMeasure Ω) ∧
    (∀ T, MemLp (fun x => matchingDist (a x) T) p (dlsBoundaryMeasure Ω)) ∧
    ∀ T, HasBallAverageTrace Ω (dlsBoundaryMeasure Ω)
      (fun x => matchingDist (f x) T) (fun x => matchingDist (a x) T)

/-- This specializes definitionally to the trace used for minimizers. -/
theorem hasSobolevTraceAt_two :
    HasSobolevTraceAt Ω 2 f a ↔ HasSobolevTrace Ω f a := Iff.rfl

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasSobolevTraceAt.unique (ha : HasSobolevTraceAt Ω p f a)
    (hb : HasSobolevTraceAt Ω p f b) : a =ᵐ[dlsBoundaryMeasure Ω] b :=
  boundary_ae_eq_iff_probes.mpr fun T => (ha.2.2 T).unique (hb.2.2 T)

theorem HasSobolevTraceAt.congr_boundary (ha : HasSobolevTraceAt Ω p f a)
    (he : a =ᵐ[dlsBoundaryMeasure Ω] b) : HasSobolevTraceAt Ω p f b := by
  have hp := boundary_ae_eq_iff_probes.mp he
  exact ⟨ha.1.congr he,fun T => (ha.2.1 T).ae_eq (hp T),
    fun T => (ha.2.2 T).congr EventuallyEq.rfl (hp T)⟩

variable [Fact (1 ≤ p)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem exists_probe_mean (hex : ScalarTraceExistsAt Ω p)
    (hf : MemMetricSobolev Ω p f) (T : Sym E Q) :
    ∃ u : Source m → ℝ, MemLp u p (dlsBoundaryMeasure Ω) ∧
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (fun x => matchingDist (f x) T) u := by
  obtain ⟨b,hb⟩ := hf.2.2
  choose g hg hd _ using (hb.2 T).2
  obtain ⟨w,hw,_⟩ := dls_w1p_of_weak_partials_all (Ω := Ω) (hb.2 T).1 hg hd
  obtain ⟨u,hu,ht⟩ := hex w
  exact ⟨u,hu,ht.congr hw EventuallyEq.rfl⟩

/-- The scalar traces determine an actual Q-valued Lᵖ boundary map. At
almost every boundary point the whole map has an interior density limit. -/
theorem dls_sobolev_trace_exists_all (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExistsAt Ω p) (hf : MemMetricSobolev Ω p f) :
    ∃ a, HasSobolevTraceAt Ω p f a ∧
      ∀ᵐ y ∂dlsBoundaryMeasure Ω, Tendsto f (dlsInteriorDensity Ω y) (𝓝 (a y)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨b,hb⟩ := hf.2.2
  choose u hu ht using exists_probe_mean hex hf
  have hn := (dls_ae_frontier Ω).mono fun _ hy => dlsInteriorDensity_neBot hy
  have hlim (T : Sym E Q) : ∀ᵐ y ∂dlsBoundaryMeasure Ω,
      Tendsto (fun x => matchingDist (f x) T) (dlsInteriorDensity Ω y) (𝓝 (u T y)) :=
    (ht T).mono fun _ hy => dlsInteriorDensity_tendsto ((hb.2 T).1.integrable hf.1) hy
  obtain ⟨a,hm,ha,hf'⟩ := dls_boundary_reconstruction_all (p := p) _ _ hn f
    (fun T => ⟨u T,hu T,hlim T⟩)
  refine ⟨a,⟨hm,ha,fun T => ?_⟩,hf'⟩
  have he : u T =ᵐ[dlsBoundaryMeasure Ω] fun y => matchingDist (a y) T := by
    filter_upwards [hn,hlim T,hf'] with y hy h₁ h₂
    exact tendsto_nhds_unique h₁ (h₂.dist (tendsto_const_nhds (x := T)))
  exact ((ht T).congr EventuallyEq.rfl he).ballAverage
    (dls_ae_frontier Ω) ((hb.2 T).1.integrable hf.1)

end Boundary

variable {Ω : Opens (Source (n+1))} [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f a : Source (n+1) → Sym E Q} {K : ℝ≥0} {φ : Sym E Q → ℝ} [Fact (1 ≤ p)]
local notation "X" => Source (n+1)

/-- Existence and uniqueness modulo surface measure in Proposition 2.10. -/
theorem IsDLSLipschitzDomain.trace_exists_at (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω p f) :
    ∃ a, HasSobolevTraceAt Ω p f a ∧
      ∀ b, HasSobolevTraceAt Ω p f b → b =ᵐ[dlsBoundaryMeasure Ω] a := by
  obtain ⟨a,ha,_⟩ := dls_sobolev_trace_exists_all hb (h.scalarTraceExistsAt hb p) hf
  exact ⟨a,ha,fun _ h' => h'.unique ha⟩

/-- At surface-a.e. point the interior density limit is exactly the trace. -/
theorem hasSobolevTraceAt_iff_density (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω p f) :
    HasSobolevTraceAt Ω p f a ↔
      ∀ᵐ y ∂dlsBoundaryMeasure Ω, Tendsto f (dlsInteriorDensity Ω y) (𝓝 (a y)) := by
  obtain ⟨b,hb',ht⟩ := dls_sobolev_trace_exists_all hb (h.scalarTraceExistsAt hb p) hf
  constructor
  · intro ha
    filter_upwards [ht,hb'.unique ha] with y hy he
    rwa [← he]
  · intro ha
    apply hb'.congr_boundary
    filter_upwards [dls_ae_frontier Ω,ht,ha] with y hy ht' ha'
    have := dlsInteriorDensity_neBot hy
    exact tendsto_nhds_unique ht' ha'

/-- DLS (4.11) as an identity for the classical scalar trace operator. -/
theorem HasSobolevTraceAt.classical_test (ha : HasSobolevTraceAt Ω p f a)
    (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω p f)
    (hφ : LipschitzWith K φ) :
    ∃ w : W1p volume Ω p, (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] φ ∘ f ∧
      (dlsScalarTraceAt h hb p w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] φ ∘ a := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨b,hb'⟩ := hf.2.2
  obtain ⟨hu,hg⟩ := hb'.lipschitz_test (Ω := Ω) hf.1 hb hφ
  choose g hg hd _ using hg
  obtain ⟨w,hw,_⟩ := dls_w1p_of_weak_partials_all (Ω := Ω) hu hg hd
  refine ⟨w,hw,?_⟩
  have ht := (dlsScalarTraceAt_mean h hb w).congr hw EventuallyEq.rfl
  have hlim := (hasSobolevTraceAt_iff_density h hb hf).mp ha
  filter_upwards [dls_ae_frontier Ω,ht,hlim] with y hy ht' hl
  have := dlsInteriorDensity_neBot hy
  exact tendsto_nhds_unique (dlsInteriorDensity_tendsto (hu.integrable hf.1) ht')
    (hφ.continuous.continuousAt.tendsto.comp hl)

/-- The trace is characterized by all real Lipschitz tests. No measurability
of the proposed trace needs to be assumed. -/
theorem dls_proposition_4_5_iff (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω p f) :
    HasSobolevTraceAt Ω p f a ↔ ∀ {K : ℝ≥0} (φ : Sym E Q → ℝ), LipschitzWith K φ →
      ∃ w : W1p volume Ω p, (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] φ ∘ f ∧
        (dlsScalarTraceAt h hb p w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] φ ∘ a := by
  refine ⟨fun ha _ _ hφ => ha.classical_test h hb hf hφ,fun ht => ?_⟩
  obtain ⟨b,hb',_⟩ := h.trace_exists_at hb hf
  apply hb'.congr_boundary
  apply boundary_ae_eq_iff_probes.mpr
  intro T
  have hl : LipschitzWith 1 (fun x => matchingDist x T) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact dist_dist_dist_le_left x y T
  obtain ⟨w,hw,ht'⟩ := ht _ hl
  exact (hb'.2.2 T).unique ((dls_ballAverage_iff_trace_all h hb hw).mpr ht')

/-- DLS 2.10 for all p. It suffices to compare the scalar traces of the
coordinates of any injective Lipschitz map into a Euclidean space. -/
theorem dls_proposition_2_10_embedding (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω p f)
    {ξ : Sym E Q → Source N} (hξ : LipschitzWith K ξ) (hi : Function.Injective ξ) :
    HasSobolevTraceAt Ω p f a ↔ ∀ i : Fin N, ∃ w : W1p volume Ω p,
      (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] (fun x => ξ (f x) i) ∧
      (dlsScalarTraceAt h hb p w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] fun x => ξ (a x) i := by
  have hl (i : Fin N) : LipschitzWith K (fun x => ξ x i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply le_trans _ (hξ.dist_le_mul x y)
    rw [dist_eq_norm,dist_eq_norm]
    exact PiLp.norm_apply_le (ξ x - ξ y) i
  refine ⟨fun ha i => ha.classical_test h hb hf (hl i),fun ht => ?_⟩
  obtain ⟨b,hb',_⟩ := h.trace_exists_at hb hf
  apply hb'.congr_boundary
  have he (i : Fin N) : ∀ᵐ x ∂dlsBoundaryMeasure Ω, ξ (b x) i = ξ (a x) i := by
    obtain ⟨w,hw,ht'⟩ := ht i
    obtain ⟨v,hv,htv⟩ := hb'.classical_test h hb hf (hl i)
    exact ((dls_ballAverage_iff_trace_all h hb hv).mpr htv).unique
      ((dls_ballAverage_iff_trace_all h hb hw).mpr ht')
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact hi (PiLp.ext fun i => hx i)

end LeanGeometry.QValued
