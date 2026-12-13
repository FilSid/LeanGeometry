module

public import LeanGeometry.Ilmanen1995.VagueCompactness
public import Mathlib.Data.Set.Card
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Positivity

/-! # Quantitative large atoms of local energy measures -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-- The points of a spatial set whose singleton mass reaches the given
threshold. The spatial set can be a compact region of a curvature measure. -/
@[expose] public def largeAtomSet {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Set X) (ε : ℝ≥0∞) : Set X :=
  {x ∈ K | ε ≤ μ {x}}

private theorem ncard_mul_le_measure_of_finite_subset_largeAtoms
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} {K S : Set X} {ε : ℝ≥0∞}
    (hS : S.Finite) (hsub : S ⊆ largeAtomSet μ K ε) :
    (S.ncard : ℝ≥0∞) * ε ≤ μ K := by
  classical
  rw [Set.ncard_eq_toFinset_card S hS]
  calc
    _ = ∑ x ∈ hS.toFinset, ε := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ hS.toFinset, μ {x} := by
      apply Finset.sum_le_sum
      intro x hx
      exact (hsub (hS.mem_toFinset.mp hx)).2
    _ = μ S := by rw [sum_measure_singleton, hS.coe_toFinset]
    _ ≤ μ K := measure_mono (fun _ hx ↦ (hsub hx).1)

/-- The total mass of a finite-mass region bounds the number of its
large atoms times their threshold. A threshold of infinity is allowed. -/
public theorem finite_largeAtomSet_ncard_mul_le
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) {K : Set X} (hK : μ K ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    (largeAtomSet μ K ε).Finite ∧ ((largeAtomSet μ K ε).ncard : ℝ≥0∞) * ε ≤ μ K := by
  let S := largeAtomSet μ K ε
  have hFin : S.Finite := by
    by_contra hInf
    obtain ⟨x,hx⟩ := (show S.Infinite from hInf).nonempty
    have hεtop : ε ≠ ⊤ :=
      ((hx.2.trans (measure_mono (singleton_subset_iff.mpr hx.1))).trans_lt
        (lt_top_iff_ne_top.mpr hK)).ne
    have hePos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    obtain ⟨n,hn⟩ := exists_nat_gt ((μ K).toReal / ε.toReal)
    obtain ⟨D,hDS,hD,hcard⟩ := (show S.Infinite from hInf).exists_subset_ncard_eq n
    have hBound := ENNReal.toReal_mono hK (ncard_mul_le_measure_of_finite_subset_largeAtoms hD hDS)
    rw [hcard, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hBound
    exact (not_lt_of_ge hBound) ((div_lt_iff₀ hePos).mp hn)
  exact ⟨hFin, ncard_mul_le_measure_of_finite_subset_largeAtoms hFin Subset.rfl⟩

/-- In a measure finite on compacts, the mass of the actual compact
set gives the quantitative large-atom bound. -/
public theorem IsCompact.finite_largeAtomSet_ncard_mul_le
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    (largeAtomSet μ K ε).Finite ∧ ((largeAtomSet μ K ε).ncard : ℝ≥0∞) * ε ≤ μ K :=
  LeanGeometry.Ilmanen1995.finite_largeAtomSet_ncard_mul_le μ hK.measure_lt_top.ne hε

section Vague

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {ι : Type*} {l : Filter ι}
  {μ : ι → Measure X} {ν : Measure X}

/-- A frequent lower mass bound on a compact set passes to a vague
limit. A compactly supported continuous test equal to one on the set
detects its mass in every open neighborhood. -/
public theorem measure_compact_ge_of_vague_tendsto_frequently
    [ν.OuterRegular] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (hconv : VagueMeasureTendsto μ l ν) {K : Set X} (hK : IsCompact K) {ε : ℝ≥0∞}
    (hbound : ∃ᶠ i in l, ε ≤ μ i K) :
    ε ≤ ν K := by
  rw [K.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U ↦ le_iInf fun hKU ↦ le_iInf fun hU ↦ ?_
  obtain ⟨f,hfK,hfzero,hfcompact,hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hKU)
  have hLim := (ENNReal.continuous_ofReal.tendsto _).comp (hconv f f.continuous hfcompact)
  have hLimBound : ε ≤ ENNReal.ofReal (∫ x, f x ∂ν) := by
    apply ge_of_tendsto_of_frequently hLim
    exact hbound.mono (fun i hi ↦ hi.trans
      ((f.continuous.integrable_of_hasCompactSupport hfcompact).measure_le_integral
        (Eventually.of_forall fun x ↦ (hf01 x).1) (fun x hx ↦ (hfK hx).ge)))
  exact hLimBound.trans (integral_le_measure (fun x _ ↦ (hf01 x).2) (fun x hx ↦ (hfzero hx).le))

/-- If every neighborhood of a point frequently carries at least the
threshold before taking a vague limit, the limit has a large atom there. -/
public theorem measure_singleton_ge_of_vague_tendsto_frequently_nhds
    [ν.OuterRegular] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (hconv : VagueMeasureTendsto μ l ν) (x : X) {ε : ℝ≥0∞}
    (hbound : ∀ (U : Set X), IsOpen U → x ∈ U → ∃ᶠ i in l, ε ≤ μ i U) :
    ε ≤ ν {x} := by
  rw [Set.measure_eq_iInf_isOpen ({x} : Set X) ν]
  refine le_iInf fun U ↦ le_iInf fun hxU ↦ le_iInf fun hU ↦ ?_
  have hx : x ∈ U := hxU (mem_singleton x)
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset hU hx
  have hfreq : ∃ᶠ i in l, ε ≤ μ i K :=
    (hbound (interior K) isOpen_interior hxK).mono
      (fun i hi ↦ hi.trans (measure_mono interior_subset))
  exact (measure_compact_ge_of_vague_tendsto_frequently hconv hK hfreq).trans (measure_mono hKU)

/-- Below the atom threshold there is an open neighborhood whose
prelimit mass is eventually below the same threshold. -/
public theorem exists_open_eventually_measure_lt_of_singleton_lt
    [ν.OuterRegular] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (hconv : VagueMeasureTendsto μ l ν) (x : X) {ε : ℝ≥0∞} (hx : ν {x} < ε) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ᶠ i in l, μ i U < ε := by
  by_contra h
  have hEvery (U : Set X) (hU : IsOpen U) (hxU : x ∈ U) : ∃ᶠ i in l, ε ≤ μ i U := by
    intro hLow
    exact h ⟨U,hU,hxU,hLow.mono fun _ hi ↦ lt_of_not_ge hi⟩
  exact hx.not_ge (measure_singleton_ge_of_vague_tendsto_frequently_nhds hconv x hEvery)

end Vague

/-- If masses above the threshold are repeatedly found in shrinking
closed balls whose centers converge, the limiting center is a genuine
atom of the vague limit. -/
public theorem measure_singleton_ge_of_vague_tendsto_shrinking_balls
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    [ν.OuterRegular] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (hconv : VagueMeasureTendsto μ l ν) {center : ι → X} {x : X}
    (hCenter : Tendsto center l (𝓝 x)) {radius : ι → ℝ} (hRadius : Tendsto radius l (𝓝 0))
    {ε : ℝ≥0∞} (hMass : ∃ᶠ i in l, ε ≤ μ i (Metric.closedBall (center i) (radius i))) :
    ε ≤ ν {x} := by
  apply measure_singleton_ge_of_vague_tendsto_frequently_nhds hconv x
  intro U hU hxU
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  have hC := hCenter.eventually (Metric.ball_mem_nhds x (half_pos hd))
  have hR := hRadius.eventually (Iio_mem_nhds (half_pos hd))
  have hSmall : ∀ᶠ i in l, Metric.closedBall (center i) (radius i) ⊆ U := by
    filter_upwards [hC,hR] with i hiC hiR
    intro y hy
    apply hBall
    apply Metric.mem_ball.mpr
    exact (dist_triangle y (center i) x).trans_lt
      (by linarith [Metric.mem_closedBall.mp hy, Metric.mem_ball.mp hiC, show radius i < d/2 from hiR])
  exact (hMass.and_eventually hSmall).mono (fun _ hi ↦ hi.1.trans (measure_mono hi.2))

/-- On a compact region containing no atom at the threshold, all
prelimit closed balls of one fixed small radius eventually have mass
strictly below it, uniformly in their centers in the region. -/
public theorem exists_eventually_uniform_small_ball_mass_of_no_large_atom
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    [ν.OuterRegular] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (hconv : VagueMeasureTendsto μ l ν) {K : Set X} (hK : IsCompact K) {ε : ℝ≥0∞}
    (hSmall : ∀ x ∈ K, ν {x} < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ∀ x ∈ K, μ i (Metric.closedBall x r) < ε := by
  choose U hU hIn hMass using fun x : K ↦
    exists_open_eventually_measure_lt_of_singleton_lt hconv x.val (hSmall x.val x.property)
  have hCover : K ⊆ ⋃ x : K, U x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hIn ⟨x,hx⟩⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U hU hCover
  let V (x : t) := U x.val
  have hV : K ⊆ ⋃ x : t, V x := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  obtain ⟨d,hd,hBall⟩ := lebesgue_number_lemma_of_metric hK (fun x : t ↦ hU x.val) hV
  have hEventually : ∀ᶠ i in l, ∀ y ∈ t, μ i (U y) < ε := by
    rw [eventually_all_finset]
    exact fun y _ ↦ hMass y
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hEventually] with i hi x hx
  obtain ⟨y,hy⟩ := hBall x hx
  exact (measure_mono ((Metric.closedBall_subset_ball (half_lt_self hd)).trans hy)).trans_lt
    (hi y.val y.property)

/-- A single subsequence of locally uniformly bounded energy measures
converges to a regular measure. Its large atoms obey the quantitative
bound on every compact region. A uniform prelimit bound on an open set
passes to the same limit along this subsequence. -/
public theorem exists_vague_subseq_with_largeAtom_bounds
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MetrizableSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X)
    (hμ : ∀ (K : Set X), IsCompact K → ∃ C : ℝ≥0, ∀ n, μ n K ≤ C) :
    ∃ (ν : Measure X) (φ : ℕ → ℕ), StrictMono φ ∧ ν.Regular ∧
      VagueMeasureTendsto (μ ∘ φ) atTop ν ∧
      (∀ (K : Set X), IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε →
        (largeAtomSet ν K ε).Finite ∧ ((largeAtomSet ν K ε).ncard : ℝ≥0∞) * ε ≤ ν K) ∧
      ∀ (U : Set X), IsOpen U → ∀ C : ℝ≥0∞, (∀ᶠ n in atTop, μ n U ≤ C) → ν U ≤ C := by
  obtain ⟨ν,φ,hφ,hReg,hConv⟩ := exists_vague_subseq_of_uniform_compact_mass μ hμ
  let : ν.Regular := hReg
  refine ⟨ν,φ,hφ,hReg,hConv,fun K hK ε hε ↦ IsCompact.finite_largeAtomSet_ncard_mul_le ν hK hε,?_⟩
  intro U hU C hC
  exact measure_open_le_of_vague_tendsto hConv hU (hφ.tendsto_atTop.eventually hC)

end LeanGeometry.Ilmanen1995
