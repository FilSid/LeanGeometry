module

public import LeanGeometry.Ilmanen1995.EmbeddedEndDecompositionClosure
public import LeanGeometry.Ilmanen1995.IntegralFlatTangent
public import LeanGeometry.Ilmanen1995.ParabolicAreaGrowth
public import LeanGeometry.Ilmanen1995.ProjectionDiskGraphs
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional End Annuli Infrastructure (Ilmanen 1995, Theorem 2)

Provides diagonal parabolic-zoom extraction and single-plane / flatness helpers
for closing `HasEmbeddedPuncturedDecomposition W Q` unconditionally at isolated
curvature concentration points `q ∈ Q`:

1. `injective_parabolicZoom_position`: `parabolicZoom` preserves injectivity of
   slice immersions.
2. `contDiffOn_parabolicZoom`: `parabolicZoom` preserves `C^3` chart regularity.
3. `surfaceVarifoldMass_parabolicZoom_ball_le`: scale-invariant quadratic mass
   bound on every ball `ball x ρ` for `S.parabolicZoom q hr`.
4. `exists_countable_dense_compactlySupported`: on any locally compact,
   second-countable, metrizable space `X` with a compact exhaustion `K`, there
   is a countable family of compactly supported continuous test functions
   `ψ : ℕ → ℕ → C_c(X, ℝ)` approximating every `f : C_c(X, ℝ)` with
   `tsupport f ⊆ K m` uniformly on `K (m + 1)`.
5. `exists_diagonal_parabolicZoom_sequence`: given `S j → W` vaguely,
   `Λ_j → Λ` vaguely (`[Λ.Regular]`), a center `q : E`, and `r n → 0⁺` with
   `parabolicSurfaceVarifoldRescale q (r n) W → C_W` vaguely, constructs a
   strictly monotone index sequence `j : ℕ → ℕ` such that the zoomed slices
   `T n := (S (j n)).parabolicZoom q (hr n)` converge vaguely to `C_W`, preserve
   injectivity / `C^3` regularity / uniform quadratic mass bounds, and have
   vanishing curvature energy on every compact set `K ⊆ E` with `0 ∉ K`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators CompactlySupported ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

section ParabolicZoomPreservation

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Spatial parabolic zooming preserves injectivity of the slice position map. -/
public theorem injective_parabolicZoom_position
    (S : ProperImmersedSurfaceSlice M E) (q : E) {r : ℝ} (hr : 0 < r)
    (hInj : Injective S.position) :
    Injective (S.parabolicZoom q hr).position := by
  intro x₁ x₂ h
  change r⁻¹ • (S.position x₁ - q) = r⁻¹ • (S.position x₂ - q) at h
  have hsub : S.position x₁ - q = S.position x₂ - q :=
    smul_right_injective E (inv_ne_zero hr.ne') h
  exact hInj (sub_left_injective hsub)

omit [FiniteDimensional ℝ E] in
/-- Spatial parabolic zooming preserves `C^3` chart regularity. -/
public theorem contDiffOn_parabolicZoom
    (S : ProperImmersedSurfaceSlice M E) (q : E) {r : ℝ} (hr : 0 < r)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target) :
    ∀ i, ContDiffOn ℝ 3
      ((S.parabolicZoom q hr).position ∘ (S.parabolicZoom q hr).inverse i)
      ((S.parabolicZoom q hr).charts i).target :=
  fun i ↦ ((h3 i).sub contDiffOn_const).const_smul r⁻¹

/-- Scale-invariant quadratic varifold mass bound under `parabolicZoom`. -/
public theorem surfaceVarifoldMass_parabolicZoom_ball_le
    [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    (S : ProperImmersedSurfaceSlice M E) (q : E) {r : ℝ} (hr : 0 < r)
    {C : ℝ}
    (hMass : ∀ x ρ, 0 < ρ →
      surfaceVarifoldMass S.varifold (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ 2)) :
    ∀ x ρ, 0 < ρ →
      surfaceVarifoldMass (S.parabolicZoom q hr).varifold (ball x ρ) ≤
        ENNReal.ofReal (C * ρ ^ 2) := by
  intro x ρ _
  refine surfaceVarifoldMass_parabolicZoom_ball_le_of_quadratic_bound S q hr ?_ x ρ
  intro z s hs
  rw [← S.surfaceVarifoldMass_eq]
  exact hMass z s hs

end ParabolicZoomPreservation

section DiagonalZoom

/-- Countable uniformly dense family of compactly supported continuous test
functions adapted to a compact exhaustion of a locally compact,
second-countable, metrizable space. -/
public theorem exists_countable_dense_compactlySupported
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace.MetrizableSpace X] [LocallyCompactSpace X] (K : CompactExhaustion X) :
    ∃ ψ : ℕ → ℕ → C_c(X, ℝ),
      (∀ m l, tsupport (ψ m l) ⊆ K (m + 1)) ∧
      ∀ (f : C_c(X, ℝ)) (m : ℕ), tsupport f ⊆ K m → ∀ ε > 0,
        ∃ l : ℕ, ∀ x : X, |f x - ψ m l x| ≤ ε := by
  classical
  have hstep : ∀ m : ℕ,
      ∃ ψm : ℕ → C_c(X, ℝ),
        (∀ l, tsupport (ψm l) ⊆ K (m + 1)) ∧
        ∀ (f : C_c(X, ℝ)), tsupport f ⊆ K m → ∀ ε > 0,
          ∃ l : ℕ, ∀ x : X, |f x - ψm l x| ≤ ε := by
    intro m
    let P := {f : C_c(X, ℝ) | tsupport f ⊆ K (m + 1)}
    let r (f : P) : C(K (m + 1), ℝ) := f.val.toContinuousMap.restrict (K (m + 1))
    let : CompactSpace (K (m + 1)) := isCompact_iff_compactSpace.mp (K.isCompact (m + 1))
    let S := range r
    have hZero : (0 : C_c(X, ℝ)) ∈ P := by simp [P]
    let : Nonempty S := ⟨⟨r ⟨0, hZero⟩, mem_range_self _⟩⟩
    obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq S
    choose b hb using fun l ↦ (a l).property
    refine ⟨fun l ↦ (b l).val, fun l ↦ (b l).property, ?_⟩
    intro f hf ε hε
    have hf_in : f ∈ P := hf.trans (K.subset (Nat.le_succ m))
    let fs : S := ⟨r ⟨f, hf_in⟩, mem_range_self _⟩
    obtain ⟨l, hl⟩ := Metric.denseRange_iff.mp ha fs ε hε
    have hdist : dist (r ⟨f, hf_in⟩) (r (b l)) < ε := by
      change dist (r ⟨f, hf_in⟩) (a l).val < ε at hl
      rwa [hb l]
    refine ⟨l, fun x ↦ ?_⟩
    by_cases hx : x ∈ K (m + 1)
    · have hdx : dist (f x) ((b l).val x) < ε :=
        (ContinuousMap.dist_apply_le_dist (f := r ⟨f, hf_in⟩) (g := r (b l)) ⟨x, hx⟩).trans_lt hdist
      rw [← Real.dist_eq]
      exact hdx.le
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hf_in h))
      have hblx : (b l).val x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx ((b l).property h))
      rw [hfx, hblx, sub_self, abs_zero]
      exact hε.le
  choose ψ hψ_supp hψ_approx using hstep
  exact ⟨ψ, hψ_supp, fun f m hf ε hε ↦ hψ_approx m f hf ε hε⟩

local notation "Plane" => ℝ × ℝ

/-- **Diagonal parabolic-zoom slice extraction**:
Given `S j → W` vaguely, `(S j).curvatureEnergyMeasure → Λ` vaguely (`[Λ.Regular]`),
a center `q : E`, and positive radii `r n → 0⁺` such that
`parabolicSurfaceVarifoldRescale q (r n) W → C_W` vaguely, there exists a
strictly monotone sequence `j : ℕ → ℕ` such that the zoomed slices
`T n := (S (j n)).parabolicZoom q (hr n)` satisfy:
1. `VagueMeasureTendsto (fun n ↦ (T n).varifold) atTop C_W`,
2. `∀ K : Set E, IsCompact K → 0 ∉ K → Tendsto (fun n ↦ (T n).curvatureEnergyMeasure K) atTop (𝓝 0)`,
3. `∀ n, Injective (T n).position` (when `∀ j, Injective (S j).position`),
4. `∀ n i, ContDiffOn ℝ 3 ((T n).position ∘ (T n).inverse i) ((T n).charts i).target`,
5. `∀ n x ρ, 0 < ρ → surfaceVarifoldMass (T n).varifold (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ 2)`. -/
public theorem exists_diagonal_parabolicZoom_sequence
    {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ j i, ContDiffOn ℝ 3 ((S j).position ∘ (S j).inverse i) ((S j).charts i).target)
    {C : ℝ} (hC : 0 ≤ C)
    (hMass : ∀ j x ρ, 0 < ρ →
      surfaceVarifoldMass (S j).varifold (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ 2))
    {W C_W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    [IsFiniteMeasureOnCompacts C_W]
    {Λ : Measure E} [Λ.Regular]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ)
    (q : E) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    (hC_W : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      let T : ℕ → ProperImmersedSurfaceSlice M E := fun n ↦ (S (j n)).parabolicZoom q (hr n)
      VagueMeasureTendsto (fun n ↦ (T n).varifold) atTop C_W ∧
      (∀ K : Set E, IsCompact K → 0 ∉ K →
        Tendsto (fun n ↦ (T n).curvatureEnergyMeasure K) atTop (𝓝 0)) ∧
      (∀ n i, ContDiffOn ℝ 3 ((T n).position ∘ (T n).inverse i) ((T n).charts i).target) ∧
      (∀ n x ρ, 0 < ρ →
        surfaceVarifoldMass (T n).varifold (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ 2)) := by
  let X := SurfaceVarifoldPoint E
  let K : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨ψ, hψ_supp, hψ_approx⟩ := exists_countable_dense_compactlySupported K
  -- Compact annuli covering every compact subset of `E \ {0}`.
  let Ann (m : ℕ) : Set E := closedBall (0 : E) (m + 1 : ℝ) \ ball (0 : E) (1 / ((m : ℝ) + 1))
  have hAnn_comp (m : ℕ) : IsCompact (Ann m) :=
    (isCompact_closedBall (0 : E) (m + 1 : ℝ)).diff isOpen_ball
  have hAnn_zero (m : ℕ) : (0 : E) ∉ Ann m := by
    intro h0
    have : 0 ∈ ball (0 : E) (1 / ((m : ℝ) + 1)) := mem_ball_self (by positivity)
    exact h0.2 this
  -- For each `n`, find `j_n > prev` where all tests `(m, l)` with `m, l ≤ n` are
  -- within `1 / (n + 1)` and the curvature energy on each `Ann m` (`m ≤ n`) is within
  -- `1 / (n + 1)` of `Λ (ball q ((m + 2) * r n) \ {q})`.
  have hex_j : ∀ (n prev : ℕ), ∃ j_n : ℕ, prev < j_n ∧
      (∀ m ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (n + 1),
        |(∫ u, ψ m l u ∂((S j_n).parabolicZoom q (hr n)).varifold) -
         (∫ u, ψ m l u ∂parabolicSurfaceVarifoldRescale q (r n) W)| ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ m ∈ Finset.range (n + 1),
        ((S j_n).parabolicZoom q (hr n)).curvatureEnergyMeasure (Ann m) ≤
          Λ (ball q (((m : ℝ) + 2) * r n) \ {q}) + ENNReal.ofReal (1 / ((n : ℝ) + 1))) := by
    intro n prev
    have hV_n : VagueMeasureTendsto
        (fun j ↦ ((S j).parabolicZoom q (hr n)).varifold) atTop
        (parabolicSurfaceVarifoldRescale q (r n) W) := by
      simpa only [ProperImmersedSurfaceSlice.varifold_parabolicZoom] using
        hV.parabolicSurfaceVarifoldRescale q (hr n)
    have htest_ev : ∀ᶠ j in atTop,
        ∀ m ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (n + 1),
          |(∫ u, ψ m l u ∂((S j).parabolicZoom q (hr n)).varifold) -
           (∫ u, ψ m l u ∂parabolicSurfaceVarifoldRescale q (r n) W)| ≤ 1 / ((n : ℝ) + 1) := by
      refine (Finset.range (n + 1)).eventually_all.mpr fun m _ ↦
        (Finset.range (n + 1)).eventually_all.mpr fun l _ ↦ ?_
      have ht := hV_n (ψ m l) (ψ m l).continuous (ψ m l).hasCompactSupport
      filter_upwards [ht.eventually (Metric.closedBall_mem_nhds _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))] with j hj
      simpa only [Real.dist_eq, Metric.mem_closedBall] using hj
    let e : E ≃ₜ E := (Homeomorph.subRight q).trans
      (Homeomorph.smulOfNeZero (r n)⁻¹ (inv_ne_zero (hr n).ne'))
    let : ∀ j, IsFiniteMeasureOnCompacts (S j).curvatureEnergyMeasure :=
      fun j ↦ (S j).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
    have hcurv_ev : ∀ᶠ j in atTop,
        ∀ m ∈ Finset.range (n + 1),
          ((S j).parabolicZoom q (hr n)).curvatureEnergyMeasure (Ann m) ≤
            Λ (ball q (((m : ℝ) + 2) * r n) \ {q}) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      refine (Finset.range (n + 1)).eventually_all.mpr fun m _ ↦ ?_
      let K_m : Set E := e ⁻¹' Ann m
      have hKm_comp : IsCompact K_m := e.isCompact_preimage.mpr (hAnn_comp m)
      have hKm_sub : K_m ⊆ ball q (((m : ℝ) + 2) * r n) \ {q} := by
        intro z hz
        have hmem : (r n)⁻¹ • (z - q) ∈ Ann m := hz
        refine ⟨?_, ?_⟩
        · have hle : ‖(r n)⁻¹ • (z - q)‖ ≤ (m : ℝ) + 1 := by
            simpa [mem_closedBall, dist_zero_right] using hmem.1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le),
            inv_mul_le_iff₀ (hr n)] at hle
          rw [mem_ball, dist_eq_norm]
          linarith [hr n]
        · intro hzq
          rw [Set.mem_singleton_iff] at hzq
          have h0 : (0 : E) ∈ Ann m := by simpa [e, K_m, hzq] using hz
          exact hAnn_zero m h0
      have hΛ_lt : Λ K_m < Λ (ball q (((m : ℝ) + 2) * r n) \ {q}) +
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        have hfin : Λ (ball q (((m : ℝ) + 2) * r n) \ {q}) ≠ ⊤ :=
          ne_top_of_le_ne_top (isCompact_closedBall q (((m : ℝ) + 2) * r n)).measure_lt_top.ne
            (measure_mono (sdiff_subset.trans ball_subset_closedBall))
        exact (measure_mono hKm_sub).trans_lt
          (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      filter_upwards [hΛ.eventually_measure_compact_lt hKm_comp hΛ_lt] with j hj
      rw [ProperImmersedSurfaceSlice.curvatureEnergyMeasure_parabolicZoom]
      change ((S j).curvatureEnergyMeasure.map e) (Ann m) ≤ _
      rw [Measure.map_apply e.measurable (hAnn_comp m).measurableSet]
      exact hj.le
    obtain ⟨j_n, hj_gt, hj_test, hj_curv⟩ :=
      ((eventually_gt_atTop prev).and (htest_ev.and hcurv_ev)).exists
    exact ⟨j_n, hj_gt, hj_test, hj_curv⟩
  -- Build strictly monotone `j : ℕ → ℕ` recursively.
  let step (n prev : ℕ) : ℕ := (hex_j n prev).choose
  let j : ℕ → ℕ := fun n ↦ Nat.rec (step 0 0) (fun k jk ↦ step (k + 1) jk) n
  have hj_spec : ∀ n,
      (∀ m ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (n + 1),
        |(∫ u, ψ m l u ∂((S (j n)).parabolicZoom q (hr n)).varifold) -
         (∫ u, ψ m l u ∂parabolicSurfaceVarifoldRescale q (r n) W)| ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ m ∈ Finset.range (n + 1),
        ((S (j n)).parabolicZoom q (hr n)).curvatureEnergyMeasure (Ann m) ≤
          Λ (ball q (((m : ℝ) + 2) * r n) \ {q}) + ENNReal.ofReal (1 / ((n : ℝ) + 1))) := by
    intro n
    cases n with
    | zero => exact (hex_j 0 0).choose_spec.2
    | succ k => exact (hex_j (k + 1) (j k)).choose_spec.2
  have hj_mono : StrictMono j := strictMono_nat_of_lt_succ fun k ↦
    (hex_j (k + 1) (j k)).choose_spec.1
  let T : ℕ → ProperImmersedSurfaceSlice M E := fun n ↦ (S (j n)).parabolicZoom q (hr n)
  have hT_mass : ∀ n x ρ, 0 < ρ →
      surfaceVarifoldMass (T n).varifold (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ 2) :=
    fun n ↦ surfaceVarifoldMass_parabolicZoom_ball_le (S (j n)) q (hr n) (hMass (j n))
  refine ⟨j, hj_mono, ?_, ?_,
    fun n ↦ contDiffOn_parabolicZoom (S (j n)) q (hr n) (h3 (j n)), hT_mass⟩
  · -- Vague convergence `(T n).varifold → C_W`.
    intro f hf hc
    let f_cc : C_c(X, ℝ) := ⟨⟨f, hf⟩, hc⟩
    obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact hc
    obtain ⟨R₀, hR₀⟩ := (K.isCompact (m + 1)).image continuous_fst |>.isBounded.subset_ball (0 : E)
    let R : ℝ := max R₀ 1
    have hR : Prod.fst '' K (m + 1) ⊆ ball (0 : E) R :=
      hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
    have hK_sub_ball : K (m + 1) ⊆ Prod.fst ⁻¹' ball (0 : E) R := by
      intro u hu
      exact hR ⟨u, hu, rfl⟩
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hT_K_le : ∀ n, (T n).varifold.real (K (m + 1)) ≤ C * R ^ 2 := by
      intro n
      have hsub : (T n).varifold (K (m + 1)) ≤
          surfaceVarifoldMass (T n).varifold (ball (0 : E) R) := by
        rw [surfaceVarifoldMass, Measure.map_apply measurable_fst isOpen_ball.measurableSet]
        exact measure_mono hK_sub_ball
      have hle := hsub.trans (hT_mass n 0 R hR_pos)
      have hC_nn : 0 ≤ C * R ^ 2 := mul_nonneg hC (sq_nonneg R)
      simpa only [Measure.real, ENNReal.toReal_ofReal hC_nn] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    have hW_K_le : ∀ᶠ n in atTop,
        (parabolicSurfaceVarifoldRescale q (r n) W).real (K (m + 1)) ≤
          (surfaceVarifoldMass C_W).real (ball (0 : E) (R + 1)) + 1 := by
      -- Use a compactly supported test function ≥ 1 on K (m + 1) supported in ball (0, R + 1) × univ.
      let U_R : Set X := Prod.fst ⁻¹' ball (0 : E) (R + 1)
      have hdisj : Disjoint U_Rᶜ (K (m + 1)) := by
        refine (disjoint_compl_right_iff_subset.mpr ?_).symm
        exact hK_sub_ball.trans (preimage_mono (ball_subset_ball (by linarith)))
      obtain ⟨χ, hχ0, hχ1, hχ_range⟩ := exists_continuous_zero_one_of_isClosed
        (isOpen_ball.preimage continuous_fst).isClosed_compl
        (K.isCompact (m + 1)).isClosed hdisj
      have hχ_comp : HasCompactSupport χ := by
        refine (isCompact_closedBall (0 : E) (R + 1) |>.prod isCompact_univ).of_isClosed_subset
          isClosed_closure ?_
        refine closure_minimal ?_ ((isCompact_closedBall (0 : E) (R + 1)).isClosed.prod isClosed_univ)
        intro u hu
        by_contra hnot
        have : u ∈ U_Rᶜ := fun h ↦ hnot ⟨ball_subset_closedBall h, trivial⟩
        exact hu (hχ0 this)
      have hlim := hC_W χ χ.continuous hχ_comp
      have hχ_le_ind : ∫ u, χ u ∂C_W ≤ C_W.real (ball (0 : E) (R + 1) ×ˢ univ) := by
        have h1 : ∀ u, χ u ≤ (ball (0 : E) (R + 1) ×ˢ (univ : Set (SurfacePlane E))).indicator 1 u := by
          intro u
          by_cases hu : u ∈ U_R
          · have : u ∈ ball (0 : E) (R + 1) ×ˢ (univ : Set (SurfacePlane E)) := ⟨hu, trivial⟩
            rw [indicator_of_mem this]; exact (hχ_range u).2
          · rw [hχ0 hu]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) u
        have hfin : C_W (ball (0 : E) (R + 1) ×ˢ (univ : Set (SurfacePlane E))) < ⊤ :=
          (isCompact_closedBall (0 : E) (R + 1) |>.prod isCompact_univ).measure_lt_top.trans_le'
            (measure_mono (prod_mono ball_subset_closedBall Subset.rfl))
        have hmono := integral_mono (χ.continuous.integrable_of_hasCompactSupport hχ_comp)
          ((integrable_indicator_iff (isOpen_ball.measurableSet.prod MeasurableSet.univ)).mpr
            (integrableOn_const hfin.ne)) h1
        have hind : ∫ u : X, (ball (0 : E) (R + 1) ×ˢ (univ : Set (SurfacePlane E))).indicator (fun _ ↦ (1 : ℝ)) u ∂C_W =
            C_W.real (ball (0 : E) (R + 1) ×ˢ univ) :=
          integral_indicator_one (isOpen_ball.measurableSet.prod MeasurableSet.univ)
        exact hmono.trans_eq hind
      filter_upwards [hlim.eventually (Iio_mem_nhds (lt_add_one _))] with n hn
      have hmeas_le : (parabolicSurfaceVarifoldRescale q (r n) W).real (K (m + 1)) ≤
          ∫ u, χ u ∂parabolicSurfaceVarifoldRescale q (r n) W := by
        let : IsFiniteMeasureOnCompacts (parabolicSurfaceVarifoldRescale q (r n) W) :=
          isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) W
        have h1 : ∀ u, (K (m + 1)).indicator (1 : X → ℝ) u ≤ χ u := by
          intro u
          by_cases hu : u ∈ K (m + 1)
          · rw [indicator_of_mem hu, Pi.one_apply, hχ1 hu]; exact le_rfl
          · rw [indicator_of_notMem hu]; exact (hχ_range u).1
        have hfin := (K.isCompact (m + 1)).measure_lt_top (μ := parabolicSurfaceVarifoldRescale q (r n) W)
        have h2 := integral_mono
          ((integrable_indicator_iff (K.isCompact (m + 1)).measurableSet).mpr
            (integrableOn_const hfin.ne))
          (χ.continuous.integrable_of_hasCompactSupport hχ_comp) h1
        have hind : ∫ u : X, (K (m + 1)).indicator (fun _ ↦ (1 : ℝ)) u ∂parabolicSurfaceVarifoldRescale q (r n) W =
            (parabolicSurfaceVarifoldRescale q (r n) W).real (K (m + 1)) :=
          integral_indicator_one (K.isCompact (m + 1)).measurableSet
        exact hind.symm.trans_le h2
      have hCW_eq : C_W.real (ball (0 : E) (R + 1) ×ˢ univ) =
          (surfaceVarifoldMass C_W).real (ball (0 : E) (R + 1)) := by
        unfold surfaceVarifoldMass
        rw [Measure.real, Measure.real, Measure.map_apply measurable_fst isOpen_ball.measurableSet,
          Set.prod_univ]
      linarith
    -- Epsilon-delta proof of convergence of `∫ f d(T n).varifold → ∫ f dC_W`.
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M_bd : ℝ := max (C * R ^ 2) ((surfaceVarifoldMass C_W).real (ball (0 : E) (R + 1)) + 1) + 1
    have hM_pos : 0 < M_bd := by dsimp [M_bd]; positivity
    obtain ⟨l, hl⟩ := hψ_approx f_cc m hm (ε / (4 * M_bd)) (by positivity)
    have ht_ψ := hC_W (ψ m l) (ψ m l).continuous (ψ m l).hasCompactSupport
    have hdiff_ev : ∀ᶠ n in atTop,
        |(∫ u, ψ m l u ∂(T n).varifold) -
         (∫ u, ψ m l u ∂parabolicSurfaceVarifoldRescale q (r n) W)| ≤ ε / 4 := by
      filter_upwards [eventually_ge_atTop (max m l),
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with n hn h1n
      have hm_in : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hl_in : l ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      exact ((hj_spec n).1 m hm_in l hl_in).trans h1n
    have hψ_CW_ev : ∀ᶠ n in atTop,
        |(∫ u, ψ m l u ∂parabolicSurfaceVarifoldRescale q (r n) W) -
         (∫ u, ψ m l u ∂C_W)| < ε / 4 := by
      filter_upwards [ht_ψ.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 4))] with n hn
      simpa only [Real.dist_eq, Metric.mem_ball] using hn
    have happrox_int : ∀ (μ : Measure X) [IsFiniteMeasureOnCompacts μ],
        μ.real (K (m + 1)) ≤ M_bd →
        |(∫ u, f u ∂μ) - (∫ u, ψ m l u ∂μ)| ≤ ε / 4 := by
      intro μ _ hμ_le
      have hf_int : Integrable f μ := hf.integrable_of_hasCompactSupport hc
      have hψ_int : Integrable (fun u ↦ ψ m l u) μ :=
        (ψ m l).continuous.integrable_of_hasCompactSupport (ψ m l).hasCompactSupport
      rw [← integral_sub hf_int hψ_int, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm (fun u ↦ f u - ψ m l u)).trans ?_
      have hpw : ∀ u, ‖f u - ψ m l u‖ ≤
          (K (m + 1)).indicator (fun _ ↦ ε / (4 * M_bd)) u := by
        intro u
        by_cases hu : u ∈ K (m + 1)
        · rw [indicator_of_mem hu, Real.norm_eq_abs]; exact hl u
        · rw [indicator_of_notMem hu,
            image_eq_zero_of_notMem_tsupport (fun h ↦ hu (K.subset (Nat.le_succ m) (hm h))),
            image_eq_zero_of_notMem_tsupport (fun h ↦ hu (hψ_supp m l h)),
            sub_self, norm_zero]
      have hfin := (K.isCompact (m + 1)).measure_lt_top (μ := μ)
      have h2 := integral_mono (hf_int.sub hψ_int).norm
        ((integrable_indicator_iff (K.isCompact (m + 1)).measurableSet).mpr
          (integrableOn_const hfin.ne)) hpw
      rw [integral_indicator_const _ (K.isCompact (m + 1)).measurableSet, smul_eq_mul] at h2
      calc ∫ u, ‖f u - ψ m l u‖ ∂μ
          ≤ μ.real (K (m + 1)) * (ε / (4 * M_bd)) := h2
        _ ≤ M_bd * (ε / (4 * M_bd)) := mul_le_mul_of_nonneg_right hμ_le (by positivity)
        _ = ε / 4 := by field_simp [hM_pos.ne']
    have hCW_bd : C_W.real (K (m + 1)) ≤ M_bd := by
      have h1 : C_W.real (K (m + 1)) ≤ C_W.real (ball (0 : E) (R + 1) ×ˢ univ) := by
        refine measureReal_mono ?_ ?_
        · exact hK_sub_ball.trans (fun u hu ↦ ⟨ball_subset_ball (by linarith) hu, trivial⟩)
        · exact ne_top_of_le_ne_top
            (isCompact_closedBall (0 : E) (R + 1) |>.prod isCompact_univ).measure_lt_top.ne
            (measure_mono (prod_mono ball_subset_closedBall Subset.rfl))
      have h2 : C_W.real (ball (0 : E) (R + 1) ×ˢ univ) ≤ M_bd := by
        have : C_W.real (ball (0 : E) (R + 1) ×ˢ univ) =
            (surfaceVarifoldMass C_W).real (ball (0 : E) (R + 1)) := by
          unfold surfaceVarifoldMass
          rw [Measure.real, Measure.real, Measure.map_apply measurable_fst isOpen_ball.measurableSet,
            Set.prod_univ]
        linarith [le_max_right (C * R ^ 2) ((surfaceVarifoldMass C_W).real (ball (0 : E) (R + 1)) + 1)]
      exact h1.trans h2
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hW_K_le.and (hdiff_ev.and hψ_CW_ev))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hWn, hd1, hd2⟩ := hN n hn
    have hTn_bd : (T n).varifold.real (K (m + 1)) ≤ M_bd :=
      (hT_K_le n).trans ((le_max_left _ _).trans (by linarith))
    have hWn_bd : (parabolicSurfaceVarifoldRescale q (r n) W).real (K (m + 1)) ≤ M_bd :=
      hWn.trans ((le_max_right _ _).trans (by linarith))
    let : IsFiniteMeasureOnCompacts (T n).varifold := (T n).isFiniteMeasureOnCompacts_varifold
    let : IsFiniteMeasureOnCompacts (parabolicSurfaceVarifoldRescale q (r n) W) :=
      isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) W
    have ha1 := happrox_int (T n).varifold hTn_bd
    have ha2 := happrox_int (parabolicSurfaceVarifoldRescale q (r n) W) hWn_bd
    have ha3 := happrox_int C_W hCW_bd
    rw [Real.dist_eq]
    calc |(∫ u, f u ∂(T n).varifold) - (∫ u, f u ∂C_W)|
        ≤ |(∫ u, f u ∂(T n).varifold) - (∫ u, ψ m l u ∂(T n).varifold)| +
          |(∫ u, ψ m l u ∂(T n).varifold) - (∫ u, ψ m l u ∂parabolicSurfaceVarifoldRescale q (r n) W)| +
          |(∫ u, ψ m l u ∂parabolicSurfaceVarifoldRescale q (r n) W) - (∫ u, ψ m l u ∂C_W)| +
          |(∫ u, ψ m l u ∂C_W) - (∫ u, f u ∂C_W)| := by
            linarith [abs_sub_le (∫ u, f u ∂(T n).varifold) (∫ u, ψ m l u ∂(T n).varifold) (∫ u, f u ∂C_W),
              abs_sub_le (∫ u, ψ m l u ∂(T n).varifold) (∫ u, ψ m l u ∂parabolicSurfaceVarifoldRescale q (r n) W) (∫ u, f u ∂C_W),
              abs_sub_le (∫ u, ψ m l u ∂parabolicSurfaceVarifoldRescale q (r n) W) (∫ u, ψ m l u ∂C_W) (∫ u, f u ∂C_W)]
      _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by
            rw [abs_sub_comm (∫ u, ψ m l u ∂C_W) (∫ u, f u ∂C_W)]
            linarith
      _ = ε := by ring
  · -- Vanishing curvature energy on every compact set `K_sub ⊆ E` with `0 ∉ K_sub`.
    intro K_sub hK_comp h0_not
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_ball (0 : E)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl 0 h0_not
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt R
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt δ⁻¹
    let m : ℕ := max N₁ N₂
    have hK_ann : K_sub ⊆ Ann m := by
      intro z hz
      constructor
      · rw [mem_closedBall, dist_zero_right]
        have h1 : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hR hz
        have h2 : (N₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left N₁ N₂
        linarith
      · intro hzb
        have h1 : ‖z‖ < 1 / ((m : ℝ) + 1) := by simpa [mem_ball, dist_zero_right] using hzb
        have h2 : (N₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N₁ N₂
        have h3 : δ⁻¹ < (m : ℝ) + 1 := by linarith
        have h4 : 1 / ((m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (inv_lt_iff_one_lt_mul₀ hδ_pos).mp h3
          linarith
        exact hδ_sub (by simpa [mem_ball, dist_zero_right] using h1.trans h4) hz
    have hΛ_zero : Tendsto (fun n ↦ Λ (ball q (((m : ℝ) + 2) * r n) \ {q})) atTop (𝓝 0) := by
      have ht_rad : Tendsto (fun n ↦ ((m : ℝ) + 2) * r n) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using hzero.const_mul ((m : ℝ) + 2))
          (Eventually.of_forall fun n ↦ mul_pos (by positivity) (hr n))
      exact (tendsto_measure_puncturedBall_zero Λ q).comp ht_rad
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hΛ_zero.add (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat))
      (Eventually.of_forall fun _ ↦ bot_le) (by
        filter_upwards [eventually_ge_atTop m] with n hn
        have hm_in : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        simpa only [one_div] using (measure_mono hK_ann).trans ((hj_spec n).2 m hm_in))

end DiagonalZoom

section DiagonalTangentSlices

local notation "Plane" => ℝ × ℝ

/-- Combine `exists_integral_spatial_tangent_of_blowup` and
`exists_diagonal_parabolicZoom_sequence` at any `q ∈ spt ‖W‖` to obtain a single
sequential family `T : ℕ → ProperImmersedSurfaceSlice M E` of zoomed embedded
`C^3` slices converging vaguely to a nonzero integral plane sum `C_W` of total
multiplicity `θ q`, with vanishing curvature energy on every compact set avoiding
the origin and uniform quadratic area growth. -/
public theorem exists_diagonal_tangent_slices_at_point
    {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ j i, ContDiffOn ℝ 3 ((S j).position ∘ (S j).inverse i) ((S j).charts i).target)
    (hInj : ∀ j, Injective (S j).position)
    {C : ℝ} (hC : 0 ≤ C)
    (hMass : ∀ j x ρ, 0 < ρ →
      surfaceVarifoldMass (S j).varifold (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ 2))
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {Λ : Measure E} [Λ.Regular] {θ : E → ℝ}
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ)
    (hW : IsWeakStaticSurfaceShrinker W)
    (hInt : HasIntegralPlaneTangents W θ)
    {q : E} (hq_supp : q ∈ (surfaceVarifoldMass W).support)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0)) :
    ∃ (φ j : ℕ → ℕ) (C_W : Measure (SurfaceVarifoldPoint E)),
      StrictMono φ ∧ StrictMono j ∧ C_W.Regular ∧ C_W ≠ 0 ∧
      IsIntegralPlaneSum C_W (θ q) ∧
      VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r (φ n)) W) atTop C_W ∧
      let T : ℕ → ProperImmersedSurfaceSlice M E :=
        fun n ↦ (S (j n)).parabolicZoom q (hr (φ n))
      VagueMeasureTendsto (fun n ↦ (T n).varifold) atTop C_W ∧
      (∀ K : Set E, IsCompact K → 0 ∉ K →
        Tendsto (fun n ↦ (T n).curvatureEnergyMeasure K) atTop (𝓝 0)) ∧
      (∀ n, Injective (T n).position) ∧
      (∀ n i, ContDiffOn ℝ 3 ((T n).position ∘ (T n).inverse i) ((T n).charts i).target) ∧
      (∀ n x ρ, 0 < ρ →
        surfaceVarifoldMass (T n).varifold (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ 2)) := by
  obtain ⟨φ, C_W, hφ, hreg, hne, ht, hsum⟩ :=
    exists_integral_spatial_tangent_of_blowup S h3 hV hΛ hW hInt hq_supp r hr hzero
  let : C_W.Regular := hreg
  obtain ⟨j, hj, hTV, hTΛ, hT3, hTMass⟩ :=
    exists_diagonal_parabolicZoom_sequence S h3 hC hMass hV hΛ q
      (fun n ↦ hr (φ n)) (hzero.comp hφ.tendsto_atTop) ht
  refine ⟨φ, j, C_W, hφ, hj, hreg, hne, hsum, ht, hTV, hTΛ, ?_, hT3, hTMass⟩
  intro n
  exact injective_parabolicZoom_position (S (j n)) q (hr (φ n)) (hInj (j n))

end DiagonalTangentSlices

end LeanGeometry.Ilmanen1995
