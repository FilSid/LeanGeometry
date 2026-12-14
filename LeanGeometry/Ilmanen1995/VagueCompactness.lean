module

public import LeanGeometry.Ilmanen1995.WeakAreaBlowup
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp

/-! # Sequential vague compactness on countably many slices -/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology CompactlySupported BoundedContinuousFunction

namespace LeanGeometry.Ilmanen1995

private theorem exists_tendsto_subseq_finiteMeasure_of_mass_le
    {ι : Type*} [Countable ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MetrizableSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, Nonempty (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    (m : (n : ℕ) → (i : ι) → FiniteMeasure (Y i))
    (C : ι → ℝ≥0) (hm : ∀ n i, (m n i).mass ≤ C i) :
    ∃ (ν : (i : ι) → FiniteMeasure (Y i)) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, Tendsto (fun n ↦ m (φ n) i) atTop (𝓝 (ν i)) := by
  classical
  let A (i : ι) : Set (ℝ≥0 × ProbabilityMeasure (Y i)) := Icc 0 (C i) ×ˢ univ
  let p (n : ℕ) (i : ι) : ℝ≥0 × ProbabilityMeasure (Y i) :=
    ((m n i).mass, (m n i).normalize)
  have hA : IsCompact {q : (i : ι) → ℝ≥0 × ProbabilityMeasure (Y i) | ∀ i, q i ∈ A i} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc.prod isCompact_univ
  obtain ⟨q, -, φ, hφ, hq⟩ := hA.tendsto_subseq (x := p)
    (fun n i ↦ ⟨⟨by positivity, hm n i⟩, mem_univ _⟩)
  refine ⟨fun i ↦ (q i).1 • (q i).2.toFiniteMeasure, φ, hφ, fun i ↦ ?_⟩
  have hqi : Tendsto (fun n ↦ p (φ n) i) atTop (𝓝 (q i)) :=
    (tendsto_pi_nhds.mp hq) i
  have hmass := (continuous_fst.tendsto (q i)).comp hqi
  have hprob := (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto (q i).2).comp
    ((continuous_snd.tendsto (q i)).comp hqi)
  simpa only [Function.comp_def, p, ← FiniteMeasure.self_eq_mass_smul_normalize]
    using hmass.smul hprob

/-- Uniform compact-set mass bounds imply simultaneous vague convergence on any countable
collection of spatial slices along one increasing subsequence. The input measures need not have
finite total mass. The conclusion uses regular Borel measures and all real continuous,
compactly supported test functions. -/
theorem exists_vague_subseq_of_uniform_compact_mass_countable
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MetrizableSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [Countable ι] (μ : ℕ → ι → Measure X)
    (hμ : ∀ i (K : Set X), IsCompact K → ∃ C : ℝ≥0, ∀ n, μ n i K ≤ C) :
    ∃ (ν : ι → Measure X) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, (ν i).Regular) ∧
      ∀ i, VagueMeasureTendsto (fun n ↦ μ (φ n) i) atTop (ν i) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hX =>
    let : IsEmpty X := hX
    refine ⟨fun _ ↦ 0, id, strictMono_id, fun _ ↦ inferInstance, ?_⟩
    intro i f _ _
    simp only [integral_of_isEmpty, tendsto_const_nhds]
  | inr hX =>
    let : Nonempty X := hX
    let K := CompactExhaustion.choice X
    let x₀ : X := hX.some
    let L (j : ℕ) := K j ∪ {x₀}
    have hLc (j : ℕ) : IsCompact (L j) := (K.isCompact j).union isCompact_singleton
    have hLm (j : ℕ) : MeasurableSet (L j) := (hLc j).measurableSet
    let (i : ι × ℕ) : CompactSpace (L i.2) := isCompact_iff_compactSpace.mp (hLc i.2)
    let (i : ι × ℕ) : Nonempty (L i.2) := ⟨⟨x₀, Or.inr rfl⟩⟩
    choose C hC using fun i : ι × ℕ ↦ hμ i.1 (L i.2) (hLc i.2)
    let m (n : ℕ) (i : ι × ℕ) : FiniteMeasure (L i.2) :=
      ⟨(μ n i.1).comap Subtype.val, ⟨by
        rw [comap_subtype_coe_apply (hLm i.2) _ .univ, image_univ, Subtype.range_coe]
        exact (hC i n).trans_lt ENNReal.coe_lt_top⟩⟩
    have hm (n : ℕ) (i : ι × ℕ) : (m n i).mass ≤ C i := by
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      change (μ n i.1).comap Subtype.val univ ≤ C i
      rw [comap_subtype_coe_apply (hLm i.2) _ .univ, image_univ, Subtype.range_coe]
      exact hC i n
    obtain ⟨ω, φ, hφ, hω⟩ := exists_tendsto_subseq_finiteMeasure_of_mass_le m C hm
    have hexists (i : ι) (f : C_c(X, ℝ)) : ∃ v : ℝ,
        Tendsto (fun n ↦ ∫ x, f x ∂(μ (φ n) i)) atTop (𝓝 v) := by
      obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
      have hs : tsupport f ⊆ L j := hj.trans subset_union_left
      let : CompactSpace (L j) := isCompact_iff_compactSpace.mp (hLc j)
      let g : L j →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨fun (x : L j) ↦ f x, f.continuous.comp continuous_subtype_val⟩
      refine ⟨∫ x, g x ∂(ω (i,j) : Measure (L j)), ?_⟩
      have hlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hω (i,j)) g
      have he (n : ℕ) :
          (∫ x, g x ∂(m (φ n) (i,j) : Measure (L j))) = ∫ x, f x ∂(μ (φ n) i) := by
        change (∫ x : L j, f x ∂((μ (φ n) i).comap Subtype.val)) = ∫ x, f x ∂(μ (φ n) i)
        rw [integral_subtype_comap (hLm j)]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h)))
      simpa only [he] using hlim
    let v (i : ι) (f : C_c(X, ℝ)) : ℝ := (hexists i f).choose
    have hv (i : ι) (f : C_c(X, ℝ)) :
        Tendsto (fun n ↦ ∫ x, f x ∂(μ (φ n) i)) atTop (𝓝 (v i f)) :=
      (hexists i f).choose_spec
    let (n : ℕ) (i : ι) : IsFiniteMeasureOnCompacts (μ n i) :=
      ⟨fun K hK ↦ let ⟨C, hC⟩ := hμ i K hK; (hC n).trans_lt ENNReal.coe_lt_top⟩
    let Λ (i : ι) : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
      PositiveLinearMap.mk₀
        { toFun := v i
          map_add' f g := by
            apply tendsto_nhds_unique (hv i (f + g))
            have h (n : ℕ) :
                (∫ x, (f + g) x ∂(μ (φ n) i)) =
                  (∫ x, f x ∂(μ (φ n) i)) + ∫ x, g x ∂(μ (φ n) i) :=
              integral_add' f.integrable g.integrable
            simpa only [← h] using (hv i f).add (hv i g)
          map_smul' c f := by
            apply tendsto_nhds_unique (hv i (c • f))
            have h (n : ℕ) :
                (∫ x, (c • f) x ∂(μ (φ n) i)) = c • ∫ x, f x ∂(μ (φ n) i) :=
              integral_smul c f
            simpa only [← h, RingHom.id_apply] using (hv i f).const_smul c }
        (fun f hf ↦ le_of_tendsto_of_tendsto tendsto_const_nhds (hv i f)
          (Eventually.of_forall fun _ ↦ integral_nonneg hf))
    refine ⟨fun i ↦ RealRMK.rieszMeasure (Λ i), φ, hφ, fun _ ↦ inferInstance, ?_⟩
    intro i f hf hc
    let g : C_c(X, ℝ) := ⟨⟨f,hf⟩,hc⟩
    change Tendsto _ _ (𝓝 (∫ x, g x ∂(RealRMK.rieszMeasure (Λ i))))
    rw [RealRMK.integral_rieszMeasure]
    exact hv i g

/-- A sequence of locally uniformly bounded measures has a vaguely convergent subsequence. -/
theorem exists_vague_subseq_of_uniform_compact_mass
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MetrizableSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X)
    (hμ : ∀ (K : Set X), IsCompact K → ∃ C : ℝ≥0, ∀ n, μ n K ≤ C) :
    ∃ (ν : Measure X) (φ : ℕ → ℕ), StrictMono φ ∧ ν.Regular ∧
      VagueMeasureTendsto (μ ∘ φ) atTop ν := by
  obtain ⟨ν,φ,hφ,hν,h⟩ :=
    exists_vague_subseq_of_uniform_compact_mass_countable (ι := Unit) (fun n _ ↦ μ n)
      (fun _ ↦ hμ)
  exact ⟨ν (),φ,hφ,hν (),h ()⟩


/-- From area-ratio bounds during a preterminal window, any sequence of positive zooms
tending to zero has a weak area blowup on a prescribed countable set of negative times.
One subsequence serves all those times, and every limit slice has the original area-ratio
bound. The statement does not assert convergence at the other times. -/
theorem exists_weakAreaBlowupOn_countable_of_area_ratio
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {I J : Set ℝ} (hJ : J.Countable) (hJneg : J ⊆ Iio 0)
    (μ : ℝ → Measure E) (y : E) {s δ D : ℝ} (hδ : 0 < δ) (hwindow : Ioo (s - δ) s ⊆ I)
    (hμ : ∀ u ∈ I, ∀ x : E, ∀ r > 0,
      μ u (Metric.ball x r) ≤ ENNReal.ofReal (D * Real.pi * r ^ 2))
    (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j) (hzero : Tendsto scales atTop (𝓝 0)) :
    ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ IsWeakAreaBlowupOn I J μ y s ν ∧
      ∀ t ∈ J, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y s (scales (φ j)) μ t)
        atTop (ν t) ∧ ∀ (x : E) (r : ℝ), 0 < r →
          ν t (Metric.ball x r) ≤ ENNReal.ofReal (D * Real.pi * r ^ 2) := by
  classical
  let : Countable J := hJ
  let P (j : ℕ) (t : J) := parabolicAreaFlowRescale y s (scales j) μ t
  let Q (j : ℕ) (t : J) : Measure E :=
    if s + scales j ^ 2 * (t : ℝ) ∈ I then P j t else 0
  have hevent (t : J) : ∀ᶠ j in atTop, s + scales j ^ 2 * (t : ℝ) ∈ I :=
    (eventually_parabolicTime_mem_Ioo hpos hzero (hJneg t.property) hδ).mono
      (fun _ h ↦ hwindow h)
  have hlocal (t : J) (K : Set E) (hK : IsCompact K) :
      ∃ C : ℝ≥0, ∀ j, Q j t K ≤ C := by
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
    refine ⟨Real.toNNReal (D * Real.pi * R ^ 2), fun j ↦ ?_⟩
    change Q j t K ≤ ENNReal.ofReal (D * Real.pi * R ^ 2)
    by_cases hj : s + scales j ^ 2 * (t : ℝ) ∈ I
    · simp only [Q, ite_eq_left hj]
      apply (measure_mono hKR).trans
      simp only [P, parabolicAreaFlowRescale, parabolicAreaRescale_ball y 0 (hpos j)]
      calc
        _ ≤ ENNReal.ofReal ((scales j)⁻¹ ^ 2) *
            ENNReal.ofReal (D * Real.pi * (scales j * R) ^ 2) :=
          mul_le_mul_right (hμ _ hj _ _ (mul_pos (hpos j) hR)) _
        _ = _ := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          field_simp [(hpos j).ne']
    · simp [Q, hj]
  obtain ⟨N, φ, hφ, hN, hconv⟩ :=
    exists_vague_subseq_of_uniform_compact_mass_countable Q hlocal
  let ν (t : ℝ) : Measure E := if ht : t ∈ J then N ⟨t, ht⟩ else 0
  have hlimit (t : J) : VagueMeasureTendsto (fun j ↦ P (φ j) t) atTop (N t) := by
    intro f hf hc
    have hEq : (fun j ↦ ∫ x, f x ∂(Q (φ j) t)) =ᶠ[atTop]
        fun j ↦ ∫ x, f x ∂(P (φ j) t) := by
      filter_upwards [hφ.tendsto_atTop.eventually (hevent t)] with j hj
      simp only [Q, ite_eq_left hj]
    exact (hconv t f hf hc).congr' hEq
  have hb : IsWeakAreaBlowupOn I J μ y s ν := by
    refine ⟨scales ∘ φ, fun j ↦ hpos (φ j), hzero.comp hφ.tendsto_atTop, ?_⟩
    intro t ht
    let : (N ⟨t, ht⟩).Regular := hN ⟨t, ht⟩
    simpa only [ν, dite_eq_left ht, Function.comp_apply, P] using
      (show (N ⟨t, ht⟩).Regular ∧ IsFiniteMeasureOnCompacts (N ⟨t, ht⟩) ∧
          (∀ᶠ j in atTop, s + scales (φ j) ^ 2 * t ∈ I) ∧
          VagueMeasureTendsto (fun j ↦ P (φ j) ⟨t, ht⟩) atTop (N ⟨t, ht⟩)
        from ⟨hN ⟨t, ht⟩, inferInstance, hφ.tendsto_atTop.eventually (hevent ⟨t, ht⟩), hlimit ⟨t, ht⟩⟩)
  refine ⟨ν, φ, hφ, hb, fun t ht ↦ ⟨?_, fun x r hr ↦ hb.area_ratio_le hμ ht x hr⟩⟩
  simpa only [ν, dite_eq_left ht, Function.comp_apply, P] using hlimit ⟨t, ht⟩

end LeanGeometry.Ilmanen1995
