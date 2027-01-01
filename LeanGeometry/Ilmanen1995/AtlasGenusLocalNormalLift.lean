module

public import LeanGeometry.Ilmanen1995.AtlasGenusBoundaryPush
public import LeanGeometry.Ilmanen1995.ProjectionDiskGraphs
public import LeanGeometry.Ilmanen1995.SmallCurvatureMaterialNeighborhood
public import LeanGeometry.Ilmanen1995.SequentialClippedGaussCuts
public import LeanGeometry.Ilmanen1995.SelectedGaussProjectionCovers
import all LeanGeometry.Ilmanen1995.AtlasGenusBoundaryPush
import all LeanGeometry.Ilmanen1995.AtlasGenusSingleIndexTransfer
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionInverse
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionChart
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
import all LeanGeometry.Ilmanen1995.AtlasGenusPatchOverlap
import all LeanGeometry.Ilmanen1995.SequentialClippedGaussCuts
import all LeanGeometry.Ilmanen1995.SelectedGaussProjectionCovers
import all LeanGeometry.Ilmanen1995.ProjectionDiskGraphs
import all LeanGeometry.Ilmanen1995.SmallCurvatureMaterialNeighborhood
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 1 Step 4: Local Normal-Lift, Bounded-Radius Projection Disks, Single-Sheet & Global Injectivity

This module builds the local normal-lift half of `AtlasGenusUnconditionalBound`:
1. **Bounded-radius (`r ∈ Ioc 0 r_max`) Gauss projection disk graphs & global `δ_atom > 0`**:
   fixes a canonical finite Gauss-tilt cover `(N, e)` for `δ_tilt = 1/256, a_tilt = 1/128, b_tilt = 1/64`,
   defines `gaussTiltAtomThreshold E C > 0`, and proves a bounded-radius version of
   `HasSelectedGaussProjectionDiskGraphs` whose seam closed-ball radius sum satisfies
   `∑ v ∈ t, d v ≤ r / 10 ^ 10`.
2. **Local normal-retraction uniqueness (`normalRetraction_eventually_eq`)**:
   uses `TauCeti.exists_injOn_isOpen_image_normalTube` at any `y ∈ U₁ ∩ U₂` to prove
   `r₁ z = r₂ z` for all `z ∈ E` sufficiently close to `A.immersion y`, without assuming
   global injectivity of `A.immersion`.
3. **Compact neighborhood, punctured-disk connectedness, single-sheet `m' = 1`, overlap gluing,
   global `InjOn Φ V_open`, and local-window seam budget** on a seam-free open subset `V_open ⊆ K_cl`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

/-! ## Section 1: Bounded-Radius Projection Disk Graphs & Global `δ_atom` -/

section BoundedRadiusProjectionDisks

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical finite Gauss-tilt cover cardinality for `(δ = 1/256, a = 1/128)` in `E`,
independent of center `x`, radius `r`, and slice sequence `S`. -/
public noncomputable def gaussTiltCoverCard (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : ℕ :=
  Classical.choose (exists_finite_gaussTiltScore_cover (E := E)
    (by norm_num : (0 : ℝ) < 1 / 256) (by norm_num : (0 : ℝ) < 1 / 128))

/-- Global curvature-atom threshold `δ_atom > 0` depending only on `E` and the quadratic
area growth constant `C`, chosen so that `δ_atom ≤ 1 / 16` and every small-curvature
projection disk cover at `(1/256, 1/128, 1/64)` has seam radius sum `≤ r / 10 ^ 10`. -/
public noncomputable def gaussTiltAtomThreshold (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (C : ℝ) : ℝ :=
  min (1 / 16 : ℝ) (1 / (10 ^ 28 * ((gaussTiltCoverCard E : ℝ) + 1) ^ 2 * max C 1))

public theorem gaussTiltAtomThreshold_pos (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ℝ) :
    0 < gaussTiltAtomThreshold E C := by
  unfold gaussTiltAtomThreshold
  have h1 : (0 : ℝ) < 1 / 16 := by norm_num
  have h2 : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h3 : (0 : ℝ) < 1 / (10 ^ 28 * ((gaussTiltCoverCard E : ℝ) + 1) ^ 2 * max C 1) := by
    positivity
  exact lt_min h1 h3

public theorem gaussTiltAtomThreshold_le_sixteenth (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ℝ) :
    gaussTiltAtomThreshold E C ≤ 1 / 16 :=
  min_le_left _ _

omit [T2Space M] [SecondCountableTopology M] [Nonempty M] in
/-- For any sheet `i` of `UnconditionalShrinkerAtlasData` and any point `x ∈ D.atlas.D i`,
eventually in `k` there is a material point `m ∈ D.compSet i k` with
`(S (D.diag k)).position m ∈ Metric.ball x ρ`. -/
public theorem eventually_compSet_meets_ball
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (i : D.atlas.ι) [IsFiniteMeasureOnCompacts (D.sheetVarifold i)]
    {x : E} (hx : x ∈ D.atlas.D i) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, ∃ m ∈ D.compSet i k, (S (D.diag k)).position m ∈ Metric.ball x ρ := by
  let _ : ∀ k, IsFiniteMeasureOnCompacts
      ((S (D.diag (D.tailIdx i + k))).partVarifold (D.compSet i (D.tailIdx i + k))) :=
    fun k ↦ ProperImmersedSurfaceSlice.part_finite
  let _ : ∀ k, IsFiniteMeasureOnCompacts
      (surfaceVarifoldMass
        ((S (D.diag (D.tailIdx i + k))).partVarifold (D.compSet i (D.tailIdx i + k)))) :=
    fun k ↦ isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D.sheetVarifold i)) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hx' : x ∈ (surfaceVarifoldMass (D.sheetVarifold i)).support := D.D_eq_support i ▸ hx
  have hshift := (D.tendsto_compSet i).surfaceVarifoldMass.eventually_support_meets_ball hx' hρ
  rw [Filter.eventually_atTop] at hshift ⊢
  obtain ⟨K₀, hK₀⟩ := hshift
  refine ⟨D.tailIdx i + K₀, fun k hk ↦ ?_⟩
  have hsub : k = D.tailIdx i + (k - D.tailIdx i) := by omega
  obtain ⟨y, hy, hsupp⟩ := hK₀ (k - D.tailIdx i) (by omega)
  rw [← hsub] at hsupp
  have hpos : 0 < surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k))
      (Metric.ball x ρ) :=
    (Measure.mem_support_iff_forall y).mp hsupp (Metric.ball x ρ)
      (Metric.isOpen_ball.mem_nhds hy)
  rw [ProperImmersedSurfaceSlice.mass_part (S (D.diag k)) (D.compSet i k)
    Metric.isOpen_ball.measurableSet] at hpos
  by_contra hnot
  push Not at hnot
  have hempty : D.compSet i k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x ρ = ∅ := by
    ext m
    simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    exact hnot m
  rw [hempty, measure_empty] at hpos
  exact lt_irrefl 0 hpos

omit [T2Space M] [SecondCountableTopology M] [Nonempty M] in
/-- Bounded-radius (`r ∈ Ioc 0 r_max`) small-curvature material neighborhood with
quadratic area and `L¹` curvature bounds, requiring only that slices eventually meet
every ball around `x`. -/
public theorem exists_bounded_radius_smallCurvature_material_neighborhood
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (Λ : Measure E) [Λ.OuterRegular]
    (hA : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ)
    {Ω : ℝ} (hΩ₀ : 0 ≤ Ω) (hΩ : ∀ j y r, 0 < r →
      surfaceVarifoldMass (S j).varifold (Metric.ball y r) ≤ ENNReal.ofReal (Ω * r ^ 2))
    {x : E} (hMeet : ∀ ρ > 0, ∀ᶠ j in atTop, ∃ m : M, (S j).position m ∈ Metric.ball x ρ)
    {ε : ℝ≥0∞} (hSmall : Λ {x} < ε)
    {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ r : ℝ, r ∈ Ioc 0 r_max ∧ ∃ b : ℝ≥0∞, b < ε ∧ Λ (Metric.closedBall x (3 * r)) < b ∧
      ∀ᶠ j in atTop, (S j).curvatureEnergyMeasure (Metric.closedBall x (3 * r)) < b ∧
        ∃ m : M, (S j).position m ∈ Metric.ball x (r / 4) ∧
          (let B := Metric.ball ((S j).position m) (2 * r)
           B ⊆ Metric.closedBall x (3 * r) ∧ (S j).curvatureEnergyMeasure B < b ∧
            (S j).area.real ((S j).position ⁻¹' B) ≤ Ω * (2 * r) ^ 2 ∧
            (∫ q in (S j).position ⁻¹' B, Real.sqrt ((S j).secondFundamentalSq q) ∂(S j).area) ≤
              Real.sqrt (Ω * (2 * r) ^ 2 * b.toReal)) := by
  let _ : ∀ j, IsFiniteMeasureOnCompacts (S j).curvatureEnergyMeasure :=
    fun j ↦ (S j).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  obtain ⟨d, hd, b, hb, hΛ, hSmall'⟩ := exists_closedBall_joint_slack_of_singleton_lt hA x hSmall
  have hbFinite : b ≠ ⊤ := ne_of_lt (hb.trans_le le_top)
  let r : ℝ := min (d / 3) r_max
  have hr : 0 < r := lt_min (by positivity) hr_max
  have hr_le : r ≤ r_max := min_le_right _ _
  have h3r_le : 3 * r ≤ d := by
    have : r ≤ d / 3 := min_le_left _ _
    linarith
  have hSub_d : Metric.closedBall x (3 * r) ⊆ Metric.closedBall x d :=
    Metric.closedBall_subset_closedBall h3r_le
  have hΛr : Λ (Metric.closedBall x (3 * r)) < b := (measure_mono hSub_d).trans_lt hΛ
  refine ⟨r, ⟨hr, hr_le⟩, b, hb, hΛr, ?_⟩
  filter_upwards [hSmall', hMeet (r / 4) (by positivity)] with j hj hM
  obtain ⟨m, hm⟩ := hM
  have hFixed : (S j).curvatureEnergyMeasure (Metric.closedBall x (3 * r)) < b :=
    (measure_mono hSub_d).trans_lt hj
  let y := (S j).position m
  let B := Metric.ball y (2 * r)
  have hSub : B ⊆ Metric.closedBall x (3 * r) := by
    intro z hz
    have hz' := Metric.mem_ball.mp hz
    have hm' := Metric.mem_ball.mp hm
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle z y x])
  have hCurv : (S j).curvatureEnergyMeasure B < b := (measure_mono hSub).trans_lt hFixed
  have hArea := hΩ j y (2 * r) (by positivity)
  rw [(S j).surfaceVarifoldMass_eq,
    Measure.map_apply (S j).proper.continuous.measurable measurableSet_ball] at hArea
  have hAreaReal : (S j).area.real ((S j).position ⁻¹' B) ≤ Ω * (2 * r) ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
    rwa [ENNReal.toReal_ofReal (mul_nonneg hΩ₀ (sq_nonneg _))] at h
  have hCurvReal : (S j).curvatureEnergyMeasure.real B ≤ b.toReal :=
    ENNReal.toReal_mono hbFinite hCurv.le
  refine ⟨hFixed, m, hm, hSub, hCurv, hAreaReal, ?_⟩
  exact ((S j).integral_sqrt_secondFundamentalSq_le_sqrt_area_mul_energy y (2 * r)).trans
    (Real.sqrt_le_sqrt (mul_le_mul hAreaReal hCurvReal measureReal_nonneg
      (mul_nonneg hΩ₀ (sq_nonneg _))))

/-- **Bounded-radius (`r ∈ Ioc 0 r_max`) Gauss projection disk graphs with seam-radius bound `≤ r / 10 ^ 10`**:
for any `x : E` with `Λ {x} < ENNReal.ofReal (gaussTiltAtomThreshold E Ω)` and any `r_max > 0`,
produces `r ∈ Ioc 0 r_max` and `c < ENNReal.ofReal (gaussTiltAtomThreshold E Ω)` such that
eventually in `j`, all clipped Gauss seam components `(n, K)` have ambient diameter sum
`≤ ENNReal.ofReal (r / 10 ^ 10)` and every projected seam cover `(t, p, d)` satisfies
`∑ v ∈ t, d v ≤ r / 10 ^ 10`. -/
public theorem exists_bounded_radius_gauss_projection_disk_graphs
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ j i, ContDiffOn ℝ 3 ((S j).position ∘ (S j).inverse i) ((S j).charts i).target)
    (Λ : Measure E) [Λ.OuterRegular]
    (hA : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ)
    {Ω : ℝ} (hΩ₀ : 0 ≤ Ω) (hΩ : ∀ j y r, 0 < r →
      surfaceVarifoldMass (S j).varifold (Metric.ball y r) ≤ ENNReal.ofReal (Ω * r ^ 2))
    {x : E} (hMeet : ∀ ρ > 0, ∀ᶠ j in atTop, ∃ m : M, (S j).position m ∈ Metric.ball x ρ)
    (hSmall : Λ {x} < ENNReal.ofReal (gaussTiltAtomThreshold E Ω))
    {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ (e : Fin (gaussTiltCoverCard E) → Fin 2 → E),
      (∀ i, Orthonormal ℝ (e i)) ∧
      (∀ P : SurfacePlane E, ∃ i, gaussTiltScore (e i) (1 / 256) P.val < 1 / 128) ∧
      ∃ r : ℝ, r ∈ Ioc 0 r_max ∧
        ∃ c : ℝ≥0∞, c < ENNReal.ofReal (gaussTiltAtomThreshold E Ω) ∧
          Λ (Metric.closedBall x (3 * r)) < c ∧
          ∀ᶠ j in atTop, (S j).curvatureEnergyMeasure (Metric.closedBall x (3 * r)) < c ∧
            ∃ (m : M) (u : ℝ), (S j).position m ∈ Metric.ball x (r / 4) ∧ u ∈ Ioo 1 2 ∧
              let y := (S j).position m
              Metric.ball y (2 * r) ⊆ Metric.closedBall x (3 * r) ∧
              (S j).curvatureEnergyMeasure (Metric.ball y (2 * r)) < c ∧
              ∃ (L : ∀ i, RegularMaterialScalarLevel (S j) ((S j).gaussTilt (e i) (1 / 256)))
                (n : Fin (gaussTiltCoverCard E) → ℕ) (K : ∀ i, Fin (n i) → Set M)
                (q : ℕ) (U : Fin q → Set M) (l : Fin q → Fin (gaussTiltCoverCard E)),
                (∀ i, (L i).value ∈ Ioo (1 / 128 : ℝ) (1 / 64)) ∧
                (∀ i k, IsCompact (K i k) ∧ IsConnected (K i k)) ∧
                (∀ i, (⋃ k, K i k) = (S j).position ⁻¹' Metric.closedBall y (r * u) ∩
                  (S j).gaussTilt (e i) (1 / 256) ⁻¹' {(L i).value}) ∧
                (∑ i, ∑ k, ENNReal.ofReal (Metric.diam ((S j).position '' K i k))) ≤
                  ENNReal.ofReal (r / 10 ^ 10) ∧
                (∀ k, IsOpen (U k) ∧ IsConnected (U k) ∧
                  frontier (U k) ⊆ ((S j).position ⁻¹' Metric.sphere y (r * u)) ∪
                    ⋃ i, (S j).gaussTilt (e i) (1 / 256) ⁻¹' {(L i).value}) ∧
                Pairwise (fun k k' ↦ Disjoint (U k) (U k')) ∧
                (⋃ k, U k) = (S j).position ⁻¹' Metric.ball y (r * u) ∩
                  {z | ∀ i, (S j).gaussTilt (e i) (1 / 256) z ≠ (L i).value} ∧
                ∀ k,
                  let P := Submodule.span ℝ (range (e (l k)))
                  let π := P.orthogonalProjectionOnto
                  let g := π ∘ (S j).position
                  (∀ z ∈ U k, (S j).gaussTilt (e (l k)) (1 / 256) z < (L (l k)).value) ∧
                  ∃ (t : Finset (Σ i, Fin (n i))) (p : (Σ i, Fin (n i)) → P)
                    (d : (Σ i, Fin (n i)) → ℝ),
                    (∀ v ∈ t, 0 ≤ d v) ∧
                    (∀ v ∈ t, ∀ w ∈ t, v ≠ w →
                      Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w))) ∧
                    (⋃ i, ⋃ v, g '' K i v) ⊆ ⋃ v ∈ t, Metric.closedBall (p v) (d v) ∧
                    (∑ v ∈ t, d v) ≤ r / 10 ^ 10 ∧
                    let B := (S j).projectionBaseOffSeamsAndSphere π y (r * u) t p d
                    IsOpen B ∧
                    ∀ w ∈ B, let D_c := connectedComponentIn B w
                      ∃ m' : ℕ,
                        (∀ v ∈ D_c, (U k ∩ g ⁻¹' {v}).Finite ∧ Nat.card ↥(U k ∩ g ⁻¹' {v}) = m') ∧
                        (0 < m' ↔ ∃ z ∈ U k, g z ∈ D_c) ∧
                        (0 < m' → D_c ⊆ g '' U k) ∧
                        (∃ s : ℝ, 0 < s ∧ Metric.ball w s ⊆ B) ∧
                        ∀ s : ℝ, 0 < s → Metric.ball w s ⊆ B →
                          (S j).HasProjectionGraphs P (U k) (Metric.ball w s) m' ∧
                          ∀ b_iso : P ≃ₗᵢ[ℝ] ℂ, (m' : ℝ≥0∞) * volume (b_iso '' Metric.ball w s) ≤
                            (S j).area (U k ∩ g ⁻¹' Metric.ball w s) := by
  let δ : ℝ := 1 / 256
  let a : ℝ := 1 / 128
  let b : ℝ := 1 / 64
  let N := gaussTiltCoverCard E
  have hδ : (0 : ℝ) < δ := by dsimp [δ]; norm_num
  have ha : (0 : ℝ) < a := by dsimp [a]; norm_num
  have hab : a < b := by dsimp [a, b]; norm_num
  have hTilt : 2 * Real.sqrt (b ^ 2 + 2 * δ * b) < 1 := by
    have h1 : b ^ 2 + 2 * δ * b < (1 / 2 : ℝ) ^ 2 := by dsimp [δ, b]; norm_num
    have h2 : Real.sqrt (b ^ 2 + 2 * δ * b) < 1 / 2 := by
      calc Real.sqrt (b ^ 2 + 2 * δ * b) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by dsimp [δ, b]; norm_num) h1
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    calc 2 * Real.sqrt (b ^ 2 + 2 * δ * b) < 2 * (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left h2 two_pos
      _ = 1 := by norm_num
  obtain ⟨e, he, hCover⟩ := Classical.choose_spec
    (exists_finite_gaussTiltScore_cover (E := E) hδ ha)
  obtain ⟨r, hr_mem, c, hc, hΛ, hLate⟩ :=
    exists_bounded_radius_smallCurvature_material_neighborhood S Λ hA hΩ₀ hΩ hMeet hSmall hr_max
  have hr : 0 < r := hr_mem.1
  have hQ_le : (N : ℝ) * (32 * Real.sqrt (Ω * (2 * r) ^ 2 * c.toReal) / (b - a)) ≤ r / 10 ^ 10 := by
    have hδ_pos : 0 < gaussTiltAtomThreshold E Ω := gaussTiltAtomThreshold_pos E Ω
    have hc_le : c.toReal ≤ gaussTiltAtomThreshold E Ω := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc.le
      rwa [ENNReal.toReal_ofReal hδ_pos.le] at this
    have hthr_le : gaussTiltAtomThreshold E Ω ≤
        1 / (10 ^ 28 * ((N : ℝ) + 1) ^ 2 * max Ω 1) := by
      unfold gaussTiltAtomThreshold
      exact min_le_right _ _
    have hΩ_le : Ω ≤ max Ω 1 := le_max_left Ω 1
    have hmax_pos : (0 : ℝ) < max Ω 1 := lt_of_lt_of_le zero_lt_one (le_max_right Ω 1)
    have hprod_le : Ω * c.toReal ≤ 1 / (10 ^ 28 * ((N : ℝ) + 1) ^ 2) := by
      calc Ω * c.toReal
          ≤ max Ω 1 * (1 / (10 ^ 28 * ((N : ℝ) + 1) ^ 2 * max Ω 1)) :=
            mul_le_mul hΩ_le (hc_le.trans hthr_le) ENNReal.toReal_nonneg hmax_pos.le
        _ = 1 / (10 ^ 28 * ((N : ℝ) + 1) ^ 2) := by field_simp [hmax_pos.ne']
    have hsq_le : Real.sqrt (Ω * (2 * r) ^ 2 * c.toReal) ≤
        2 * r / (10 ^ 14 * ((N : ℝ) + 1)) := by
      have hrew : Ω * (2 * r) ^ 2 * c.toReal = (2 * r) ^ 2 * (Ω * c.toReal) := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hsq2 : Real.sqrt (Ω * c.toReal) ≤ 1 / (10 ^ 14 * ((N : ℝ) + 1)) := by
        calc Real.sqrt (Ω * c.toReal)
            ≤ Real.sqrt (1 / (10 ^ 28 * ((N : ℝ) + 1) ^ 2)) := Real.sqrt_le_sqrt hprod_le
          _ = Real.sqrt ((1 / (10 ^ 14 * ((N : ℝ) + 1))) ^ 2) := by
              congr 1; field_simp
          _ = 1 / (10 ^ 14 * ((N : ℝ) + 1)) := Real.sqrt_sq (by positivity)
      calc 2 * r * Real.sqrt (Ω * c.toReal)
          ≤ 2 * r * (1 / (10 ^ 14 * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hsq2 (by linarith)
        _ = 2 * r / (10 ^ 14 * ((N : ℝ) + 1)) := by ring
    have hba : b - a = 1 / 128 := by dsimp [a, b]; norm_num
    rw [hba]
    have hN_ratio : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (N : ℝ) * (32 * Real.sqrt (Ω * (2 * r) ^ 2 * c.toReal) / (1 / 128))
        ≤ (N : ℝ) * (32 * (2 * r / (10 ^ 14 * ((N : ℝ) + 1))) / (1 / 128)) := by
          gcongr
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * (8192 / 10 ^ 14 * r) := by field_simp; ring
      _ ≤ 1 * (8192 / 10 ^ 14 * r) := by gcongr
      _ ≤ r / 10 ^ 10 := by linarith
  refine ⟨e, he, hCover, r, hr_mem, c, hc, hΛ, ?_⟩
  filter_upwards [hLate] with j hj
  obtain ⟨hFixed, m, hm, hSub, hCurv, hArea, _⟩ := hj
  let y := (S j).position m
  let B := Metric.ball y (2 * r)
  obtain ⟨L, hLevels, hCutReg, hPair, hTriple, hLength'⟩ :=
    (S j).exists_sequential_gaussTilt_levels_with_arclength_budget (hC3 j) e he hδ hab y (2 * r)
  have hLength : (∑ i, (L i).arclength ((S j).position ⁻¹' B)) ≤
      ENNReal.ofReal ((N : ℝ) * (32 * Real.sqrt (Ω * (2 * r) ^ 2 * c.toReal) / (b - a))) := by
    have hCurvReal : (S j).curvatureEnergyMeasure.real B ≤ c.toReal :=
      ENNReal.toReal_mono (ne_of_lt (hc.trans_le le_top)) hCurv.le
    have hSq := Real.sqrt_le_sqrt (mul_le_mul hArea hCurvReal measureReal_nonneg (by positivity))
    exact hLength'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num))
        (sub_nonneg.mpr hab.le)) (Nat.cast_nonneg N)))
  have hf (i : Fin N) : Continuous ((S j).gaussTilt (e i) δ) :=
    (contDiff_gaussTiltScore (e i) hδ).continuous.comp
      (continuous_subtype_val.comp (S j).continuous_tangentPlane)
  have hC₁ (i : Fin N) (k : ℕ) :
      ContDiffOn ℝ 1 ((S j).gaussTilt (e i) δ ∘ (S j).inverse k) ((S j).charts k).target :=
    ((S j).contDiffOn_gaussTilt_comp_inverse (e i) hδ k (hC3 j k)).of_le (by norm_num)
  have hAnn : (S j).curvatureEnergyMeasure (Metric.ball y (2 * r) \ Metric.closedBall y r) < c :=
    (measure_mono sdiff_subset).trans_lt hCurv
  have hAvoidAE := ae_restrict_of_ae (s := Ioo (1 : ℝ) 2)
    (ae_normalized_radius_avoids_level_pair_intersections L hC₁ hPair y hr)
  obtain ⟨u, hu, ⟨hTrans, hAway, hRadSq⟩, _, _, _, _, _, _, _, _, _, _⟩ :=
    (S j).exists_regular_radial_boundary_curvature_lt_of_ae y hr
      ((ae_transverseToSphere_normalized L y hr).and
        (hAvoidAE.and ((S j).ae_sqRadius_regular_in_original_charts y hr))) hAnn
  have hrPos : 0 < r * u := mul_pos hr (lt_trans zero_lt_one hu.1)
  have hSubBall : Metric.closedBall y (r * u) ⊆ Metric.ball y (2 * r) :=
    Metric.closedBall_subset_ball (by nlinarith [mul_lt_mul_of_pos_left hu.2 hr])
  choose n K hK _ hSeamUnion _ hDiam using fun i ↦
    (L i).exists_clipped_components_with_diameter_budget (hf i) y (r * u) (hTrans i)
  have hDiamBudget : (∑ i, ∑ k, ENNReal.ofReal (Metric.diam ((S j).position '' K i k))) ≤
      ENNReal.ofReal (r / 10 ^ 10) := by
    refine ((Finset.sum_le_sum fun i _ ↦ (hDiam i).trans (measure_mono ?_)).trans hLength).trans
      (ENNReal.ofReal_le_ofReal hQ_le)
    exact inter_subset_left.trans (preimage_mono hSubBall)
  obtain ⟨hFinOpen, _⟩ := finite_complements_of_normal_crossing_levels (S j) L hC₁
    hCutReg hPair hTriple y hrPos.le hAway hTrans hRadSq
  let A_set := (S j).position ⁻¹' Metric.ball y (r * u) ∩
    {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value}
  have hOpenAvoid : IsOpen {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value} := by
    rw [show {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value} =
      (⋂ i, {z | (S j).gaussTilt (e i) δ z ≠ (L i).value}) by ext z; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun (hf i) continuous_const
  have hOpenA : IsOpen A_set :=
    (Metric.isOpen_ball.preimage (S j).proper.continuous).inter hOpenAvoid
  have hBorder : frontier A_set ⊆ ((S j).position ⁻¹' Metric.sphere y (r * u)) ∪
      ⋃ i, (S j).gaussTilt (e i) δ ⁻¹' {(L i).value} := by
    intro z hz
    have hCl : closure A_set ⊆ (S j).position ⁻¹' Metric.closedBall y (r * u) :=
      closure_minimal (inter_subset_left.trans (preimage_mono Metric.ball_subset_closedBall))
        (Metric.isClosed_closedBall.preimage (S j).proper.continuous)
    by_cases hSphere : z ∈ (S j).position ⁻¹' Metric.sphere y (r * u)
    · exact Or.inl hSphere
    by_cases hLevel : z ∈ ⋃ i, (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}
    · exact Or.inr hLevel
    have hInside : (S j).position z ∈ Metric.ball y (r * u) :=
      Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp (hCl hz.1))
        (fun h ↦ hSphere (Metric.mem_sphere.mpr h)))
    have hOff : ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value :=
      fun i hi ↦ hLevel (mem_iUnion.mpr ⟨i, hi⟩)
    exact False.elim (hz.2 (hOpenA.interior_eq.symm ▸ (show z ∈ A_set from ⟨hInside, hOff⟩)))
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  obtain ⟨q, U, hRegions, hRegionsDisj, hRegionsCover⟩ :=
    exists_fin_connectedComponents_of_isOpen hOpenA hFinOpen
  have hU_sub (k : Fin q) : U k ⊆ A_set := hRegionsCover ▸ subset_iUnion U k
  have hLabel : ∀ C : Set M, IsPreconnected C → C.Nonempty →
      (∀ z ∈ C, ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value) →
      ∃ i, ∀ z ∈ C, (S j).gaussTilt (e i) δ z < (L i).value ∧
        ∀ idx, z ∈ ((S j).charts idx).source →
          Injective (fderiv ℝ
            ((Submodule.span ℝ (range (e i))).orthogonalProjectionOnto ∘
              ((S j).position ∘ (S j).inverse idx)) ((S j).charts idx z)) := by
    intro C hC hCne hOff
    obtain ⟨i, hi⟩ := (S j).exists_gaussTilt_label_of_preconnected_off_levels e hδ hCover
      (fun i ↦ (L i).value) (fun i ↦ (hLevels i).1.le) C hC hCne hOff
    exact ⟨i, fun z hz ↦ ⟨hi z hz, fun idx hidx ↦
      (S j).injective_fderiv_projection_of_gaussTilt_le (he i) hδ hTilt hidx
        ((hi z hz).le.trans (hLevels i).2.le)⟩⟩
  choose l hl using fun k : Fin q ↦
    hLabel (U k) (hRegions k).2.1.2 (hRegions k).2.1.1 (fun z hz ↦ (hU_sub k hz).2)
  refine ⟨hFixed, m, u, hm, hu, hSub, hCurv, L, n, K, q, U, l, hLevels, hK, hSeamUnion,
    hDiamBudget, fun k ↦ ⟨(hRegions k).1, (hRegions k).2.1, (hRegions k).2.2.trans hBorder⟩,
    hRegionsDisj, hRegionsCover, ?_⟩
  intro k P π g
  have hDim : Module.finrank ℝ P = 2 := by
    simp only [P, finrank_span_eq_card (he (l k)).linearIndependent, Fintype.card_fin]
  obtain ⟨t, p, d, hd, hD, hCoverD, hSum⟩ :=
    exists_disjoint_projected_disks (S j) K (fun i v ↦ (hK i v).1) hDiamBudget P
  have hSum_real : (∑ v ∈ t, d v) ≤ r / 10 ^ 10 := by
    have hnn : 0 ≤ ∑ v ∈ t, d v := Finset.sum_nonneg hd
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSum
    rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal (by positivity)] at hle
  have hForbid : g '' (((S j).position ⁻¹' Metric.closedBall y (r * u)) ∩
      ⋃ i, (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}) ⊆
      ⋃ v ∈ t, Metric.closedBall (p v) (d v) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz.2
    have hki : z ∈ ⋃ v, K i v := hSeamUnion i |>.symm ▸ ⟨hz.1, hi⟩
    obtain ⟨v, hv⟩ := mem_iUnion.mp hki
    exact hCoverD (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨v, mem_image_of_mem _ hv⟩⟩)
  obtain ⟨hB, _, _, hCov, hCharts, hBranch⟩ :=
    (S j).proper_finite_projection_cover_of_clipped_patch π hDim (hRegions k).1 y (r * u)
      ((hU_sub k).trans inter_subset_left) ((hRegions k).2.2.trans hBorder) t p d hForbid
      (fun idx z hz hidx ↦ (hl k z hz).2 idx hidx)
  refine ⟨fun z hz ↦ (hl k z hz).1, t, p, d, hd, hD, hCoverD, hSum_real, hB, ?_⟩
  intro w hw D_c
  obtain ⟨_, _, _, m', hCount, hPos, hSurj⟩ := hBranch w hw
  refine ⟨m', hCount, hPos, hSurj, Metric.isOpen_iff.mp hB w hw, ?_⟩
  intro s hs hDisk
  obtain ⟨hFin, hn⟩ := hCount w (mem_connectedComponentIn hw)
  refine ⟨(S j).projectionDiskGraphs_of_cover P hCov hCharts hs hDisk hFin hn, ?_⟩
  intro b_iso
  have hCovD : IsCoveringMapOn ((U k).domRestrict g) (Metric.ball w s) :=
    fun v hv ↦ hCov v (hDisk hv)
  have hBudget := (S j).native_cover_fiber_card_mul_area_le_area P b_iso
    (hRegions k).1.measurableSet Metric.isOpen_ball (convex_ball w s).isPreconnected
    (Metric.mem_ball_self hs) hCovD hFin
  change (Nat.card ↥(U k ∩ g ⁻¹' {w}) : ℝ≥0∞) * volume (b_iso '' Metric.ball w s) ≤
    (S j).area (U k ∩ g ⁻¹' Metric.ball w s) at hBudget
  rwa [hn] at hBudget

end BoundedRadiusProjectionDisks

/-! ## Section 2: Local Normal-Retraction Uniqueness (`normalRetraction_eventually_eq`) -/

section NormalRetractionUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local normal-retraction uniqueness**:
if `(U₁, t₁, r₁)` and `(U₂, t₂, r₂)` are any two local moving-normal retractions of
`A.immersion : A.manifold → E` and `y ∈ U₁ ∩ U₂`, then `r₁ z = r₂ z` for all `z ∈ E`
sufficiently close to `A.immersion y`. This never assumes global injectivity of `A.immersion`. -/
public theorem normalRetraction_eventually_eq
    (A : EmbeddedShrinkerChartAtlas E)
    {U₁ U₂ : Set A.manifold} {t₁ t₂ : Set E}
    (ht₁ : IsOpen t₁) (ht₂ : IsOpen t₂)
    {r₁ r₂ : E → A.manifold}
    (hr₁ : ContMDiffOn 𝓘(ℝ, E) IP ∞ r₁ t₁)
    (hr₂ : ContMDiffOn 𝓘(ℝ, E) IP ∞ r₂ t₂)
    (hleft₁ : ∀ w ∈ U₁, r₁ (A.immersion w) = w)
    (hleft₂ : ∀ w ∈ U₂, r₂ (A.immersion w) = w)
    (hnorm₁ : ∀ z ∈ t₁, r₁ z ∈ U₁ ∧ z - A.immersion (r₁ z) ∈
      TauCeti.normalSubspace IP A.immersion (r₁ z))
    (hnorm₂ : ∀ z ∈ t₂, r₂ z ∈ U₂ ∧ z - A.immersion (r₂ z) ∈
      TauCeti.normalSubspace IP A.immersion (r₂ z))
    (himg₁ : A.immersion '' U₁ ⊆ t₁) (himg₂ : A.immersion '' U₂ ⊆ t₂)
    {y : A.manifold} (hy₁ : y ∈ U₁) (hy₂ : y ∈ U₂) :
    ∀ᶠ z in 𝓝 (A.immersion y), r₁ z = r₂ z := by
  have hf2 : ContMDiff IP 𝓘(ℝ, E) 2 A.immersion :=
    A.contMDiff_immersion.of_le (by simp)
  have _ : IsManifold IP 2 A.manifold := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨W, hWo, hyW, δ, hδ, hinj, _⟩ :=
    TauCeti.exists_injOn_isOpen_image_normalTube hf2 A.injective_mfderiv_immersion y
  have hx₁ : A.immersion y ∈ t₁ := himg₁ ⟨y, hy₁, rfl⟩
  have hx₂ : A.immersion y ∈ t₂ := himg₂ ⟨y, hy₂, rfl⟩
  have hc₁ : ContinuousAt r₁ (A.immersion y) :=
    (hr₁.continuousOn).continuousAt (ht₁.mem_nhds hx₁)
  have hc₂ : ContinuousAt r₂ (A.immersion y) :=
    (hr₂.continuousOn).continuousAt (ht₂.mem_nhds hx₂)
  have hW₁ : ∀ᶠ z in 𝓝 (A.immersion y), r₁ z ∈ W :=
    hc₁.preimage_mem_nhds (by rw [hleft₁ y hy₁]; exact hWo.mem_nhds hyW)
  have hW₂ : ∀ᶠ z in 𝓝 (A.immersion y), r₂ z ∈ W :=
    hc₂.preimage_mem_nhds (by rw [hleft₂ y hy₂]; exact hWo.mem_nhds hyW)
  have hdiff₁ : ContinuousAt (fun z ↦ ‖z - A.immersion (r₁ z)‖) (A.immersion y) :=
    (continuousAt_id.sub ((A.continuous_immersion.continuousAt).comp hc₁)).norm
  have hdiff₂ : ContinuousAt (fun z ↦ ‖z - A.immersion (r₂ z)‖) (A.immersion y) :=
    (continuousAt_id.sub ((A.continuous_immersion.continuousAt).comp hc₂)).norm
  have hnorm_lt₁ : ∀ᶠ z in 𝓝 (A.immersion y), ‖z - A.immersion (r₁ z)‖ < δ := by
    refine hdiff₁.eventually (Iio_mem_nhds ?_)
    simp [hleft₁ y hy₁, hδ]
  have hnorm_lt₂ : ∀ᶠ z in 𝓝 (A.immersion y), ‖z - A.immersion (r₂ z)‖ < δ := by
    refine hdiff₂.eventually (Iio_mem_nhds ?_)
    simp [hleft₂ y hy₂, hδ]
  filter_upwards [ht₁.mem_nhds hx₁, ht₂.mem_nhds hx₂, hW₁, hW₂, hnorm_lt₁, hnorm_lt₂] with
    z hz₁ hz₂ hzW₁ hzW₂ hlt₁ hlt₂
  have hp₁ : (r₁ z, z - A.immersion (r₁ z)) ∈
      {p : A.manifold × E | p.1 ∈ W ∧ p ∈ TauCeti.normalTube IP A.immersion δ} :=
    ⟨hzW₁, TauCeti.mem_normalTube.mpr ⟨(hnorm₁ z hz₁).2, hlt₁⟩⟩
  have hp₂ : (r₂ z, z - A.immersion (r₂ z)) ∈
      {p : A.manifold × E | p.1 ∈ W ∧ p ∈ TauCeti.normalTube IP A.immersion δ} :=
    ⟨hzW₂, TauCeti.mem_normalTube.mpr ⟨(hnorm₂ z hz₂).2, hlt₂⟩⟩
  have hsum : A.immersion (r₁ z) + (z - A.immersion (r₁ z)) =
      A.immersion (r₂ z) + (z - A.immersion (r₂ z)) := by
    rw [add_sub_cancel, add_sub_cancel]
  exact congrArg Prod.fst (hinj hp₁ hp₂ hsum)

/-- Metric-ball corollary of `normalRetraction_eventually_eq`. -/
public theorem exists_ball_normalRetraction_eq
    (A : EmbeddedShrinkerChartAtlas E)
    {U₁ U₂ : Set A.manifold} {t₁ t₂ : Set E}
    (ht₁ : IsOpen t₁) (ht₂ : IsOpen t₂)
    {r₁ r₂ : E → A.manifold}
    (hr₁ : ContMDiffOn 𝓘(ℝ, E) IP ∞ r₁ t₁)
    (hr₂ : ContMDiffOn 𝓘(ℝ, E) IP ∞ r₂ t₂)
    (hleft₁ : ∀ w ∈ U₁, r₁ (A.immersion w) = w)
    (hleft₂ : ∀ w ∈ U₂, r₂ (A.immersion w) = w)
    (hnorm₁ : ∀ z ∈ t₁, r₁ z ∈ U₁ ∧ z - A.immersion (r₁ z) ∈
      TauCeti.normalSubspace IP A.immersion (r₁ z))
    (hnorm₂ : ∀ z ∈ t₂, r₂ z ∈ U₂ ∧ z - A.immersion (r₂ z) ∈
      TauCeti.normalSubspace IP A.immersion (r₂ z))
    (himg₁ : A.immersion '' U₁ ⊆ t₁) (himg₂ : A.immersion '' U₂ ⊆ t₂)
    {y : A.manifold} (hy₁ : y ∈ U₁) (hy₂ : y ∈ U₂) :
    ∃ ρ > 0, ∀ z ∈ Metric.ball (A.immersion y) ρ, r₁ z = r₂ z := by
  have hev := normalRetraction_eventually_eq A ht₁ ht₂ hr₁ hr₂ hleft₁ hleft₂ hnorm₁ hnorm₂
    himg₁ himg₂ hy₁ hy₂
  exact Metric.eventually_nhds_iff_ball.mp hev

end NormalRetractionUniqueness

/-! ## Section 3: Compact Neighborhood, Punctured-Disk Connectedness, Single-Sheet `m' = 1`,
Overlap Gluing, and Global `InjOn Φ V_open` -/

section GluingAndGlobalInjectivity

variable {M : Type} {E : Type*}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- **Compact neighborhood `K_cl = closure W_pre` of `S_good.carrier`** inside
`U_atom ∩ ⋃ i ∈ F, range (D.atlas.ιMap i)`. -/
public theorem exists_compact_nhd_in_atom_and_atlas
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (Λ : Measure E) [Λ.OuterRegular] [IsFiniteMeasureOnCompacts Λ]
    (hΛ : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    {F : Finset D.atlas.ι}
    (S_good : CompactSmoothSubsurface D.atlas.manifold ∞)
    (hF : S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i))
    {δ : ℝ} (hsmall : ∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) :
    ∃ W_pre : Set D.atlas.manifold,
      IsOpen W_pre ∧
      S_good.carrier ⊆ W_pre ∧
      IsCompact (closure W_pre) ∧
      closure W_pre ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) ∧
      ∀ y ∈ closure W_pre, Λ {D.atlas.immersion y} < ENNReal.ofReal δ := by
  let _ : LocallyCompactSpace D.atlas.manifold :=
    ChartedSpace.locallyCompactSpace Plane D.atlas.manifold
  obtain ⟨U_atom, hU_atom_open, hS_atom, hU_atom_small⟩ :=
    exists_open_nhd_with_small_atom_mass D Λ hΛ S_good.isCompact_carrier hsmall
  let U_F : Set D.atlas.manifold := ⋃ i ∈ F, range (D.atlas.ιMap i)
  have hU_F_open : IsOpen U_F :=
    isOpen_biUnion fun i _ ↦ (D.atlas.ιMap_isOpenEmbedding i).isOpen_range
  have hU_open : IsOpen (U_atom ∩ U_F) := hU_atom_open.inter hU_F_open
  have hS_sub : S_good.carrier ⊆ U_atom ∩ U_F := subset_inter hS_atom hF
  obtain ⟨W_pre, hW_open, hS_W, hW_cl_sub, hW_cl_comp⟩ :=
    exists_open_between_and_isCompact_closure S_good.isCompact_carrier hU_open hS_sub
  exact ⟨W_pre, hW_open, hS_W, hW_cl_comp, hW_cl_sub.trans inter_subset_right,
    fun y hy ↦ hU_atom_small y (hW_cl_sub hy).1⟩

/-- In a normed space `P`, a finite family of closed balls with total radius `≤ R / 1000`
misses at least one sphere `Metric.sphere c₀ R'` with `R' ∈ Ioo (R / 3) (R / 2)`. -/
public theorem exists_radius_avoiding_closedBalls
    {P ι : Type*} [PseudoMetricSpace P] (c₀ : P) {R : ℝ} (hR : 0 < R)
    (t : Finset ι) (p : ι → P) (d : ι → ℝ)
    (hd : ∀ v ∈ t, 0 ≤ d v) (hsum : (∑ v ∈ t, d v) ≤ R / 1000) :
    ∃ R' ∈ Ioo (R / 3) (R / 2),
      ∀ v ∈ t, Disjoint (Metric.sphere c₀ R') (Metric.closedBall (p v) (d v)) := by
  let bad : Set ℝ := ⋃ v ∈ t, Icc (dist (p v) c₀ - d v) (dist (p v) c₀ + d v)
  have hvol_bad : volume bad ≤ ENNReal.ofReal (R / 500) := by
    calc volume bad
        ≤ ∑ v ∈ t, volume (Icc (dist (p v) c₀ - d v) (dist (p v) c₀ + d v)) :=
          measure_biUnion_finset_le t _
      _ = ∑ v ∈ t, ENNReal.ofReal (2 * d v) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Real.volume_Icc]
          congr 1; ring
      _ = ENNReal.ofReal (∑ v ∈ t, 2 * d v) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun v hv ↦ by linarith [hd v hv]]
      _ = ENNReal.ofReal (2 * ∑ v ∈ t, d v) := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (R / 500) := ENNReal.ofReal_le_ofReal (by linarith)
  have hvol_Ioo : volume (Ioo (R / 3) (R / 2)) = ENNReal.ofReal (R / 6) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hnot_sub : ¬ Ioo (R / 3) (R / 2) ⊆ bad := by
    intro hsub
    have hle := (measure_mono hsub).trans hvol_bad
    rw [hvol_Ioo] at hle
    have hlt : ENNReal.ofReal (R / 500) < ENNReal.ofReal (R / 6) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact hlt.not_ge hle
  obtain ⟨R', hR'_mem, hR'_not⟩ := not_subset.mp hnot_sub
  refine ⟨R', hR'_mem, fun v hv ↦ Set.disjoint_left.mpr fun z hzS hzB ↦ hR'_not ?_⟩
  refine mem_biUnion hv ⟨?_, ?_⟩
  · have h1 := Metric.mem_sphere.mp hzS
    have h2 := Metric.mem_closedBall.mp hzB
    have htri := dist_triangle (p v) z c₀
    rw [dist_comm (p v) z] at htri
    linarith
  · have h1 := Metric.mem_sphere.mp hzS
    have h2 := Metric.mem_closedBall.mp hzB
    have htri := dist_triangle z (p v) c₀
    linarith

/-- **Connectedness of a 2D open ball minus finitely many pairwise-disjoint interior closed balls**:
proved by filling each hole into whichever open side contains its connected collar annulus. -/
public theorem isPreconnected_ball_sdiff_disjoint_closedBalls
    {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hdim : 2 ≤ Module.finrank ℝ P)
    (c₀ : P) {R : ℝ} (_hR : 0 < R)
    (t : Finset ι) (p : ι → P) (d : ι → ℝ)
    (hd : ∀ v ∈ t, 0 ≤ d v)
    (hpw : ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
      Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w)))
    (hsub : ∀ v ∈ t, Metric.closedBall (p v) (d v) ⊆ Metric.ball c₀ R) :
    IsPreconnected (Metric.ball c₀ R \ ⋃ v ∈ t, Metric.closedBall (p v) (d v)) := by
  classical
  let H : Set P := ⋃ v ∈ t, Metric.closedBall (p v) (d v)
  let B' : Set P := Metric.ball c₀ R \ H
  -- For each `v ∈ t`, choose `ε v > 0` so that the collar `ball (p v) (d v + ε v) \ closedBall (p v) (d v)`
  -- stays inside `B'` and the enlarged balls `ball (p v) (d v + ε v)` are pairwise disjoint.
  have hε_ex : ∀ v ∈ t, ∃ ε > 0,
      Metric.ball (p v) (d v + ε) ⊆ Metric.ball c₀ R ∧
      ∀ w ∈ t, w ≠ v → Disjoint (Metric.ball (p v) (d v + ε)) (Metric.closedBall (p w) (d w)) := by
    intro v hv
    have hcomp : IsCompact (Metric.closedBall (p v) (d v)) :=
      ProperSpace.isCompact_closedBall (p v) (d v)
    let O_out : Set P := Metric.ball c₀ R ∩
      ⋂ w ∈ t.erase v, (Metric.closedBall (p w) (d w))ᶜ
    have hO_open : IsOpen O_out :=
      Metric.isOpen_ball.inter (isOpen_biInter_finset fun w _ ↦ Metric.isClosed_closedBall.isOpen_compl)
    have hsub_O : Metric.closedBall (p v) (d v) ⊆ O_out := by
      refine subset_inter (hsub v hv) (subset_iInter₂ fun w hw ↦ ?_)
      have ⟨hne, hwt⟩ := Finset.mem_erase.mp hw
      exact Set.disjoint_left.mp (hpw v hv w hwt hne.symm)
    have hdist_pos : ∃ ε > 0, Metric.ball (p v) (d v + ε) ⊆ O_out := by
      obtain ⟨r, hr, hrsub⟩ := hcomp.exists_thickening_subset_open hO_open hsub_O
      refine ⟨r, hr, fun x hx ↦ hrsub ?_⟩
      rw [Metric.mem_thickening_iff]
      by_cases hxB : x ∈ Metric.closedBall (p v) (d v)
      · exact ⟨x, hxB, by simpa using hr⟩
      · have hgt : d v < dist x (p v) := by simpa [Metric.mem_closedBall, not_le] using hxB
        have hpos : 0 < dist x (p v) := lt_of_le_of_lt (hd v hv) hgt
        let q : P := p v + (d v / dist x (p v)) • (x - p v)
        have hqB : q ∈ Metric.closedBall (p v) (d v) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (hd v hv) hpos.le), ← dist_eq_norm]
          rw [div_mul_cancel₀ _ hpos.ne']
        have hxq : dist x q < r := by
          rw [dist_eq_norm]
          have heq : x - q = (1 - d v / dist x (p v)) • (x - p v) := by
            dsimp [q]; rw [sub_smul, one_smul]; abel
          rw [heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
          have h1nonneg : 0 ≤ 1 - d v / dist x (p v) := by
            rw [sub_nonneg, div_le_one hpos]; exact hgt.le
          rw [abs_of_nonneg h1nonneg, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
          have hxlt := Metric.mem_ball.mp hx
          linarith
        exact ⟨q, hqB, hxq⟩
    obtain ⟨ε, hε, hε_sub⟩ := hdist_pos
    refine ⟨ε, hε, hε_sub.trans inter_subset_left, fun w hw hne ↦ ?_⟩
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    have hmem := (hε_sub hx1).2
    exact (mem_iInter₂.mp hmem w (Finset.mem_erase.mpr ⟨hne, hw⟩)) hx2
  -- Shrink `ε` by `1/2` so that even the enlarged open balls are pairwise disjoint.
  choose ε₀ hε₀_pos hε₀_ball hε₀_disj using fun v : t ↦ hε_ex v.1 v.2
  -- Actually we can just take `ε v := (1 / 2) * ε₀ ⟨v, hv⟩`? Careful: `ball (p v) (d v + ε_v)`
  -- and `ball (p w) (d w + ε_w)` could meet if `ε_w` is huge! Take the global minimum `ε_min`!
  let ε_min : ℝ := if hne : t.Nonempty then
    (t.attach.image (fun v ↦ ε₀ v)).min' (by simpa using hne) / 2 else 1
  have hε_min_pos : 0 < ε_min := by
    dsimp [ε_min]
    split_ifs with hne
    · have hmem := Finset.min'_mem (t.attach.image (fun v ↦ ε₀ v)) (by simpa using hne)
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      linarith [hε₀_pos v]
    · norm_num
  have hε_min_le : ∀ v : t, 2 * ε_min ≤ ε₀ v := by
    intro v
    have hne : t.Nonempty := ⟨v.1, v.2⟩
    dsimp [ε_min]
    rw [dite_eq_left hne]
    have hle := Finset.min'_le (t.attach.image (fun u ↦ ε₀ u)) (ε₀ v)
      (Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩)
    linarith
  have hball_sub : ∀ v ∈ t, Metric.ball (p v) (d v + ε_min) ⊆ Metric.ball c₀ R := by
    intro v hv
    exact (Metric.ball_subset_ball (by linarith [hε_min_le ⟨v, hv⟩])).trans (hε₀_ball ⟨v, hv⟩)
  have hball_pw : ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
      Disjoint (Metric.ball (p v) (d v + ε_min)) (Metric.ball (p w) (d w + ε_min)) := by
    intro v hv w hw hne
    refine Set.disjoint_left.mpr fun x hxv hxw ↦ ?_
    have hdv := Metric.mem_ball.mp hxv
    have hdw := Metric.mem_ball.mp hxw
    have htri : dist (p v) (p w) < d v + d w + 2 * ε_min := by
      have := dist_triangle (p v) x (p w)
      rw [dist_comm (p v) x] at this
      linarith
    have hdist_ge : d v + d w + ε₀ ⟨v, hv⟩ ≤ dist (p v) (p w) := by
      by_contra hlt; push Not at hlt
      -- Find a point on segment `[p v, p w]` in `ball (p v) (d v + ε₀ v) ∩ closedBall (p w) (d w)`
      have hne_pw : p v ≠ p w := fun heq ↦ by
        have hmem : p v ∈ Metric.closedBall (p v) (d v) ∩ Metric.closedBall (p w) (d w) :=
          ⟨Metric.mem_closedBall_self (hd v hv), heq ▸ Metric.mem_closedBall_self (hd w hw)⟩
        exact Set.disjoint_left.mp (hpw v hv w hw hne) hmem.1 hmem.2
      have hpos : 0 < dist (p v) (p w) := dist_pos.mpr hne_pw
      let q : P := p w + (min (d w / dist (p v) (p w)) 1) • (p v - p w)
      have hq_w : q ∈ Metric.closedBall (p w) (d w) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        have hnn : 0 ≤ min (d w / dist (p v) (p w)) 1 :=
          le_min (div_nonneg (hd w hw) hpos.le) zero_le_one
        rw [abs_of_nonneg hnn]
        calc min (d w / dist (p v) (p w)) 1 * dist (p v) (p w)
            ≤ (d w / dist (p v) (p w)) * dist (p v) (p w) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le
          _ = d w := div_mul_cancel₀ _ hpos.ne'
      have hq_v : q ∈ Metric.ball (p v) (d v + ε₀ ⟨v, hv⟩) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : q - p v = (min (d w / dist (p v) (p w)) 1 - 1) • (p v - p w) := by
          dsimp [q]; rw [sub_smul, one_smul]; abel
        rw [heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        have hle1 : min (d w / dist (p v) (p w)) 1 - 1 ≤ 0 := by linarith [min_le_right (d w / dist (p v) (p w)) 1]
        rw [abs_of_nonpos hle1]
        by_cases hdw_le : d w ≤ dist (p v) (p w)
        · have hmin : min (d w / dist (p v) (p w)) 1 = d w / dist (p v) (p w) :=
            min_eq_left ((div_le_one hpos).mpr hdw_le)
          rw [hmin, neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
          linarith
        · push Not at hdw_le
          have hmin : min (d w / dist (p v) (p w)) 1 = 1 :=
            min_eq_right ((one_le_div hpos).mpr hdw_le.le)
          rw [hmin]; simp; linarith [hd v hv, hε₀_pos ⟨v, hv⟩]
      exact Set.disjoint_left.mp (hε₀_disj ⟨v, hv⟩ w hw hne.symm) hq_v hq_w
    linarith [hε_min_le ⟨v, hv⟩]
  have hcollar_sub : ∀ v ∈ t,
      Metric.ball (p v) (d v + ε_min) \ Metric.closedBall (p v) (d v) ⊆ B' := by
    intro v hv x ⟨hxb, hxnb⟩
    refine ⟨hball_sub v hv hxb, ?_⟩
    intro hxH
    obtain ⟨w, hwt, hxw⟩ := mem_iUnion₂.mp hxH
    by_cases hvw : w = v
    · exact hxnb (hvw ▸ hxw)
    · exact Set.disjoint_left.mp (hball_pw v hv w hwt (Ne.symm hvw)) hxb
        (Metric.closedBall_subset_ball (by linarith) hxw)
  have hcollar_conn : ∀ v ∈ t,
      IsPreconnected (Metric.ball (p v) (d v + ε_min) \ Metric.closedBall (p v) (d v)) := by
    intro v hv
    have hrank : 1 < Module.rank ℝ P := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (show 1 < Module.finrank ℝ P by omega)
    have hsp : IsPreconnected (Metric.sphere (0 : P) 1) :=
      (isConnected_sphere hrank (0 : P) zero_le_one).isPreconnected
    have hioo : IsPreconnected (Ioo (d v) (d v + ε_min)) := isPreconnected_Ioo
    let φ : ℝ × P → P := fun z ↦ p v + z.1 • z.2
    have hcont : ContinuousOn φ (Ioo (d v) (d v + ε_min) ×ˢ Metric.sphere (0 : P) 1) :=
      (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn
    have himg : φ '' (Ioo (d v) (d v + ε_min) ×ˢ Metric.sphere (0 : P) 1) =
        Metric.ball (p v) (d v + ε_min) \ Metric.closedBall (p v) (d v) := by
      ext x; constructor
      · rintro ⟨⟨s, u⟩, ⟨⟨hs1, hs2⟩, hu⟩, rfl⟩
        have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
        have hs_pos : 0 < s := lt_of_le_of_lt (hd v hv) hs1
        have hdist : dist (p v + s • u) (p v) = s := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hs_pos, hu1, mul_one]
        exact ⟨Metric.mem_ball.mpr (hdist.symm ▸ hs2),
          fun h ↦ hs1.not_ge (hdist ▸ Metric.mem_closedBall.mp h)⟩
      · rintro ⟨hxb, hxnb⟩
        have hgt : d v < dist x (p v) := by simpa [Metric.mem_closedBall, not_le] using hxnb
        have hpos : 0 < dist x (p v) := lt_of_le_of_lt (hd v hv) hgt
        refine ⟨(dist x (p v), (dist x (p v))⁻¹ • (x - p v)), ⟨⟨hgt, Metric.mem_ball.mp hxb⟩, ?_⟩, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), ← dist_eq_norm, inv_mul_cancel₀ hpos.ne']
        · dsimp [φ]
          rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
    rw [← himg]
    exact (hioo.prod hsp).image φ hcont
  -- Fill each hole into whichever open set contains its collar annulus!
  intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  by_contra hdisj_int
  rw [Set.not_nonempty_iff_eq_empty] at hdisj_int
  have hcol_side : ∀ v ∈ t,
      (Metric.ball (p v) (d v + ε_min) \ Metric.closedBall (p v) (d v)) ⊆ U₁ ∨
      (Metric.ball (p v) (d v + ε_min) \ Metric.closedBall (p v) (d v)) ⊆ U₂ := by
    intro v hv
    let C_v := Metric.ball (p v) (d v + ε_min) \ Metric.closedBall (p v) (d v)
    have hCv_sub : C_v ⊆ U₁ ∪ U₂ := (hcollar_sub v hv).trans hcov
    have hCv_disj : ¬ (C_v ∩ (U₁ ∩ U₂)).Nonempty := by
      rintro ⟨x, hxC, hxU⟩
      have : x ∈ B' ∩ (U₁ ∩ U₂) := ⟨hcollar_sub v hv hxC, hxU⟩
      rw [hdisj_int] at this; exact this
    by_cases h1 : (C_v ∩ U₁).Nonempty
    · left
      by_contra hnot
      obtain ⟨x, hxC, hxU₁⟩ := not_subset.mp hnot
      have hxU₂ : x ∈ U₂ := (hCv_sub hxC).resolve_left hxU₁
      exact hCv_disj (hcollar_conn v hv U₁ U₂ hU₁ hU₂ hCv_sub h1 ⟨x, hxC, hxU₂⟩)
    · right
      intro x hxC
      exact (hCv_sub hxC).resolve_left fun hxU₁ ↦ h1 ⟨x, hxC, hxU₁⟩
  let t₁ : Finset ι := t.filter fun v ↦
    (Metric.ball (p v) (d v + ε_min) \ Metric.closedBall (p v) (d v)) ⊆ U₁
  let t₂ : Finset ι := t.filter fun v ↦
    ¬ ((Metric.ball (p v) (d v + ε_min) \ Metric.closedBall (p v) (d v)) ⊆ U₁)
  have hB'_open : IsOpen B' :=
    Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)
  let V₁ : Set P := (U₁ ∩ B') ∪ ⋃ v ∈ t₁, Metric.ball (p v) (d v + ε_min)
  let V₂ : Set P := (U₂ ∩ B') ∪ ⋃ v ∈ t₂, Metric.ball (p v) (d v + ε_min)
  have hV₁_open : IsOpen V₁ :=
    (hU₁.inter hB'_open).union (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hV₂_open : IsOpen V₂ :=
    (hU₂.inter hB'_open).union (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hV_cov : Metric.ball c₀ R ⊆ V₁ ∪ V₂ := by
    intro x hx
    by_cases hxH : x ∈ H
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxH
      have hxball : x ∈ Metric.ball (p v) (d v + ε_min) :=
        Metric.closedBall_subset_ball (by linarith) hxv
      by_cases hside : (Metric.ball (p v) (d v + ε_min) \ Metric.closedBall (p v) (d v)) ⊆ U₁
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hside⟩, hxball⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hside⟩, hxball⟩))
    · rcases hcov ⟨hx, hxH⟩ with h1 | h2
      · exact Or.inl (Or.inl ⟨h1, hx, hxH⟩)
      · exact Or.inr (Or.inl ⟨h2, hx, hxH⟩)
  have hV_ne₁ : (Metric.ball c₀ R ∩ V₁).Nonempty := by
    obtain ⟨x, hxB, hxU₁⟩ := hne₁
    exact ⟨x, hxB.1, Or.inl ⟨hxU₁, hxB⟩⟩
  have hV_ne₂ : (Metric.ball c₀ R ∩ V₂).Nonempty := by
    obtain ⟨x, hxB, hxU₂⟩ := hne₂
    exact ⟨x, hxB.1, Or.inl ⟨hxU₂, hxB⟩⟩
  obtain ⟨x, _, hxV₁, hxV₂⟩ :=
    (convex_ball c₀ R).isPreconnected V₁ V₂ hV₁_open hV₂_open hV_cov hV_ne₁ hV_ne₂
  have hnot_in_both_balls : ∀ v ∈ t₁, ∀ w ∈ t₂,
      x ∈ Metric.ball (p v) (d v + ε_min) → x ∉ Metric.ball (p w) (d w + ε_min) := by
    intro v hv w hw hxv hxw
    have hv' := Finset.mem_filter.mp hv
    have hw' := Finset.mem_filter.mp hw
    have hne : v ≠ w := fun heq ↦ hw'.2 (heq ▸ hv'.2)
    exact Set.disjoint_left.mp (hball_pw v hv'.1 w hw'.1 hne) hxv hxw
  rcases hxV₁ with ⟨hxU₁, hxB'⟩ | hxB₁
  · rcases hxV₂ with ⟨hxU₂, _⟩ | hxB₂
    · have : x ∈ B' ∩ (U₁ ∩ U₂) := ⟨hxB', hxU₁, hxU₂⟩
      rw [hdisj_int] at this; exact this
    · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hxB₂
      have hw' := Finset.mem_filter.mp hw
      have hside₂ := (hcol_side w hw'.1).resolve_left hw'.2
      have hxwC : x ∉ Metric.closedBall (p w) (d w) :=
        fun hm ↦ hxB'.2 (mem_iUnion₂.mpr ⟨w, hw'.1, hm⟩)
      have : x ∈ B' ∩ (U₁ ∩ U₂) := ⟨hxB', hxU₁, hside₂ ⟨hxw, hxwC⟩⟩
      rw [hdisj_int] at this; exact this
  · rcases hxV₂ with ⟨hxU₂, hxB'⟩ | hxB₂
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxB₁
      have hv' := Finset.mem_filter.mp hv
      have hxvC : x ∉ Metric.closedBall (p v) (d v) :=
        fun hm ↦ hxB'.2 (mem_iUnion₂.mpr ⟨v, hv'.1, hm⟩)
      have : x ∈ B' ∩ (U₁ ∩ U₂) := ⟨hxB', hv'.2 ⟨hxv, hxvC⟩, hxU₂⟩
      rw [hdisj_int] at this; exact this
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxB₁
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hxB₂
      exact hnot_in_both_balls v hv w hw hxv hxw

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- **Global `InjOn Φ V_open` on any seam-free open subset `V_open ⊆ K_cl`**:
given a compact set `K_cl ⊆ D.atlas.manifold` covered by finitely many open patches
`(W_α, i_α, r_α)` (with `W_α ⊆ range (D.atlas.ιMap i_α)`), there exist `ε_glob > 0` and
`K_glob : ℕ` depending ONLY on `K_cl` and the patch cover (independent of `V_open` and `Φ`)
such that for any `k ≥ K_glob`, any `V_open ⊆ K_cl`, and any map `Φ : D.atlas.manifold → M`
that is `ε_glob`-close to `D.atlas.immersion` on `V_open` and locally right-inverts
`r_α ∘ (S (D.diag k)).position` inside `D.compSet (i_α) k`, `Φ` is globally injective on
`V_open` — without requiring `Φ` to be defined inside any bad seam balls! -/
public theorem injOn_of_glued_normal_lifts
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {K_cl : Set D.atlas.manifold} (hK : IsCompact K_cl)
    {n_pat : ℕ}
    (W_pat : Fin n_pat → Set D.atlas.manifold)
    (hW_open : ∀ α, IsOpen (W_pat α))
    (hW_cov : K_cl ⊆ ⋃ α, W_pat α)
    (i_pat : Fin n_pat → D.atlas.ι)
    (hW_range : ∀ α, W_pat α ⊆ range (D.atlas.ιMap (i_pat α)))
    (r_pat : Fin n_pat → E → D.atlas.manifold) :
    ∃ (ε_glob : ℝ) (K_glob : ℕ), 0 < ε_glob ∧
      ∀ (k : ℕ), K_glob ≤ k →
      ∀ (V_open : Set D.atlas.manifold) (_hV_sub : V_open ⊆ K_cl)
        (Φ : D.atlas.manifold → M),
        (∀ y ∈ V_open, dist ((S (D.diag k)).position (Φ y)) (D.atlas.immersion y) < ε_glob) →
        (∀ α, ∀ y ∈ V_open ∩ W_pat α,
          Φ y ∈ D.compSet (i_pat α) k ∧ r_pat α ((S (D.diag k)).position (Φ y)) = y) →
        InjOn Φ V_open := by
  have hpair : ∀ p ∈ K_cl ×ˢ K_cl,
      ∃ (Wp : Set (D.atlas.manifold × D.atlas.manifold)) (εp : ℝ) (Kp : ℕ),
        IsOpen Wp ∧ p ∈ Wp ∧ 0 < εp ∧
        ∀ (k : ℕ), Kp ≤ k →
        ∀ (V_open : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
          (∀ y ∈ V_open, dist ((S (D.diag k)).position (Φ y)) (D.atlas.immersion y) < εp) →
          (∀ α, ∀ y ∈ V_open ∩ W_pat α,
            Φ y ∈ D.compSet (i_pat α) k ∧ r_pat α ((S (D.diag k)).position (Φ y)) = y) →
          ∀ q ∈ Wp, q.1 ∈ V_open → q.2 ∈ V_open → Φ q.1 = Φ q.2 → q.1 = q.2 := by
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    by_cases hEq : y₁ = y₂
    · subst hEq
      obtain ⟨α, hα⟩ := mem_iUnion.mp (hW_cov hy₁)
      refine ⟨W_pat α ×ˢ W_pat α, 1, 0, (hW_open α).prod (hW_open α), ⟨hα, hα⟩, zero_lt_one, ?_⟩
      intro k _ V_open Φ _ hloc ⟨w₁, w₂⟩ ⟨hw₁W, hw₂W⟩ hw₁V hw₂V heq
      have h1 := (hloc α w₁ ⟨hw₁V, hw₁W⟩).2
      have h2 := (hloc α w₂ ⟨hw₂V, hw₂W⟩).2
      rw [← h1, ← h2, heq]
    · by_cases hImg : D.atlas.immersion y₁ = D.atlas.immersion y₂
      · obtain ⟨α₁, hα₁⟩ := mem_iUnion.mp (hW_cov hy₁)
        obtain ⟨α₂, hα₂⟩ := mem_iUnion.mp (hW_cov hy₂)
        obtain ⟨a₁, ha₁⟩ := hW_range α₁ hα₁
        obtain ⟨a₂, ha₂⟩ := hW_range α₂ hα₂
        let z := D.atlas.immersion y₁
        have hz₁ : z ∈ D.atlas.D (i_pat α₁) ∩ D.atlas.U (i_pat α₁) := by
          have ha₁' : D.atlas.ιMap (i_pat α₁) a₁ = y₁ := ha₁
          change D.atlas.immersion y₁ ∈ _
          rw [← ha₁', D.atlas.immersion_comp_ιMap]
          exact ((D.atlas.chart (i_pat α₁)).regular.2.2 a₁.val a₁.property).1
        have hz₂ : z ∈ D.atlas.D (i_pat α₂) ∩ D.atlas.U (i_pat α₂) := by
          have ha₂' : D.atlas.ιMap (i_pat α₂) a₂ = y₂ := ha₂
          change D.atlas.immersion y₁ ∈ _
          rw [hImg, ← ha₂', D.atlas.immersion_comp_ιMap]
          exact ((D.atlas.chart (i_pat α₂)).regular.2.2 a₂.val a₂.property).1
        have hnotO : z ∉ D.atlas.O (i_pat α₁) (i_pat α₂) := by
          intro hO
          apply hEq
          have ha₁' : D.atlas.ιMap (i_pat α₁) a₁ = y₁ := ha₁
          have ha₂' : D.atlas.ιMap (i_pat α₂) a₂ = y₂ := ha₂
          rw [← ha₁', ← ha₂']
          refine (D.atlas.ιMap_eq_iff (i_pat α₁) (i_pat α₂) a₁ a₂).mpr ⟨?_, ?_⟩
          · have h1 : D.atlas.G (i_pat α₁) a₁.val = z := by
              rw [← D.atlas.immersion_comp_ιMap, ha₁']
            have h2 : D.atlas.G (i_pat α₂) a₂.val = z := by
              rw [← D.atlas.immersion_comp_ιMap, ha₂']; exact hImg.symm
            exact h1.trans h2.symm
          · have h1 : D.atlas.G (i_pat α₁) a₁.val = z := by
              rw [← D.atlas.immersion_comp_ιMap, ha₁']
            exact h1.symm ▸ hO
        obtain ⟨r, hr, hdisj_ev⟩ :=
          D.O_compl_eventually_disjoint (i_pat α₁) (i_pat α₂) z ⟨hz₁, hz₂⟩ hnotO
        obtain ⟨Kp, hKp⟩ := Filter.eventually_atTop.mp hdisj_ev
        let V₁ := W_pat α₁ ∩ D.atlas.immersion ⁻¹' Metric.ball z (r / 2)
        let V₂ := W_pat α₂ ∩ D.atlas.immersion ⁻¹' Metric.ball z (r / 2)
        refine ⟨V₁ ×ˢ V₂, r / 2, Kp,
          ((hW_open α₁).inter (Metric.isOpen_ball.preimage D.atlas.continuous_immersion)).prod
            ((hW_open α₂).inter (Metric.isOpen_ball.preimage D.atlas.continuous_immersion)),
          ⟨⟨hα₁, Metric.mem_ball_self (half_pos hr)⟩,
            ⟨hα₂, by change dist (D.atlas.immersion y₂) z < r / 2; rw [← hImg]; exact Metric.mem_ball_self (half_pos hr)⟩⟩,
          half_pos hr, ?_⟩
        intro k hk V_open Φ hclose hloc ⟨w₁, w₂⟩ ⟨⟨hw₁W, hw₁b⟩, ⟨hw₂W, _⟩⟩ hw₁V hw₂V heq
        exfalso
        have hpos_in : (S (D.diag k)).position (Φ w₁) ∈ Metric.ball z r := by
          rw [Metric.mem_ball]
          calc dist ((S (D.diag k)).position (Φ w₁)) z
              ≤ dist ((S (D.diag k)).position (Φ w₁)) (D.atlas.immersion w₁) +
                dist (D.atlas.immersion w₁) z := dist_triangle _ _ _
            _ < r / 2 + r / 2 := add_lt_add (hclose w₁ hw₁V) (Metric.mem_ball.mp hw₁b)
            _ = r := add_halves r
        have hmem_empty : Φ w₁ ∈
            D.compSet (i_pat α₁) k ∩ D.compSet (i_pat α₂) k ∩
              (S (D.diag k)).position ⁻¹' Metric.ball z r :=
          ⟨⟨(hloc α₁ w₁ ⟨hw₁V, hw₁W⟩).1, heq ▸ (hloc α₂ w₂ ⟨hw₂V, hw₂W⟩).1⟩, hpos_in⟩
        rw [hKp k hk] at hmem_empty
        exact hmem_empty
      · let d := dist (D.atlas.immersion y₁) (D.atlas.immersion y₂)
        have hd : 0 < d := dist_pos.mpr hImg
        let V₁ := D.atlas.immersion ⁻¹' Metric.ball (D.atlas.immersion y₁) (d / 4)
        let V₂ := D.atlas.immersion ⁻¹' Metric.ball (D.atlas.immersion y₂) (d / 4)
        refine ⟨V₁ ×ˢ V₂, d / 4, 0,
          (Metric.isOpen_ball.preimage D.atlas.continuous_immersion).prod
            (Metric.isOpen_ball.preimage D.atlas.continuous_immersion),
          ⟨Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith)⟩,
          by linarith, ?_⟩
        intro k _ V_open Φ hclose _ ⟨w₁, w₂⟩ ⟨hw₁b, hw₂b⟩ hw₁V hw₂V heq
        exfalso
        have heq' : Φ w₁ = Φ w₂ := heq
        have h1 := dist_triangle (D.atlas.immersion y₁) (D.atlas.immersion w₁) (D.atlas.immersion y₂)
        have h2 := dist_triangle (D.atlas.immersion w₁) ((S (D.diag k)).position (Φ w₁)) (D.atlas.immersion y₂)
        have h3 := dist_triangle ((S (D.diag k)).position (Φ w₂)) (D.atlas.immersion w₂) (D.atlas.immersion y₂)
        rw [heq'] at h2
        have hb1 : dist (D.atlas.immersion y₁) (D.atlas.immersion w₁) < d / 4 := by
          rw [dist_comm]; exact Metric.mem_ball.mp hw₁b
        have hb2 : dist (D.atlas.immersion w₁) ((S (D.diag k)).position (Φ w₂)) < d / 4 := by
          rw [dist_comm, ← heq']; exact hclose w₁ hw₁V
        have hb3 : dist ((S (D.diag k)).position (Φ w₂)) (D.atlas.immersion w₂) < d / 4 :=
          hclose w₂ hw₂V
        have hb4 : dist (D.atlas.immersion w₂) (D.atlas.immersion y₂) < d / 4 :=
          Metric.mem_ball.mp hw₂b
        linarith
  choose Wp εp Kp hWp_open hWp_mem hεp_pos hWp_prop using fun p : K_cl ×ˢ K_cl ↦ hpair p.val p.2
  have hcov : K_cl ×ˢ K_cl ⊆ ⋃ p : K_cl ×ˢ K_cl, Wp p := fun p hp ↦
    mem_iUnion.mpr ⟨⟨p, hp⟩, hWp_mem ⟨p, hp⟩⟩
  obtain ⟨t, ht⟩ := (hK.prod hK).elim_finite_subcover Wp hWp_open hcov
  let ε_glob : ℝ := if hne : t.Nonempty then (t.image εp).min' (by simpa using hne) else 1
  let K_glob : ℕ := t.sup Kp
  have hε_glob_pos : 0 < ε_glob := by
    dsimp [ε_glob]
    split_ifs with hne
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem (t.image εp) (by simpa using hne))
      rw [← hp]; exact hεp_pos p
    · exact zero_lt_one
  refine ⟨ε_glob, K_glob, hε_glob_pos, ?_⟩
  intro k hk V_open hV_sub Φ hclose hloc y₁ hy₁ y₂ hy₂ heq
  obtain ⟨p, hp_mem, hq_in⟩ := mem_iUnion₂.mp (ht (show (y₁, y₂) ∈ K_cl ×ˢ K_cl from ⟨hV_sub hy₁, hV_sub hy₂⟩))
  have hε_le : ε_glob ≤ εp p := by
    dsimp [ε_glob]
    rw [dite_eq_left ⟨p, hp_mem⟩]
    exact Finset.min'_le (t.image εp) (εp p) (Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩)
  have hK_le : Kp p ≤ k := (Finset.le_sup hp_mem).trans hk
  exact hWp_prop p k hK_le V_open Φ (fun y hy ↦ (hclose y hy).trans_le hε_le) hloc
    (y₁, y₂) hq_in hy₁ hy₂ heq

omit [Nonempty M] in
/-- **Nonemptiness of the seam-free sheet `U_sheet ∩ g₀ ⁻¹' B₀`**:
if `U_sheet ∩ g₀ ⁻¹' B₀` were empty, any point `z ∈ D.compSet i₀ k ∩ pos ⁻¹' ball x₀ (R'/8)`
would lie in a compact open component `W_v` trapped over a single tiny seam ball
`closedBall (p₀ v) (d₀ v)` (of radius `≤ r / 10000`), giving a `local_multiplicity_bound`
lower bound `> r ^ 2 / 8` that contradicts `D.eventually_embedded_compSet` (`< r ^ 2 / 100000`). -/
public theorem exists_sheet_nonempty_off_seams
    {S : ProperImmersedSurfaceSlice M E}
    {P₀ : Submodule ℝ E}
    {comp : Set M} {U_amb : Set E} {x₀ : E} {r R' R_i : ℝ}
    (hr : 0 < r) (hR'_lo : r / 3 < R') (hR'_hi : R' < r / 2)
    (hRi : r / 1000 ≤ R_i)
    (hcomp_closed : IsClosed comp)
    (hcomp_open : IsOpen (comp ∩ S.position ⁻¹' U_amb))
    (hEmb_area : ∀ z ∈ U_amb, ∀ s ∈ Ioc (0 : ℝ) R_i,
      S.area.real (comp ∩ S.position ⁻¹' Metric.ball z s) < Real.pi * (1 + 1 / 8) * s ^ 2)
    (hball_sub_U : Metric.closedBall x₀ (3 * r) ⊆ U_amb)
    (hCurv : S.curvatureEnergyMeasure (Metric.closedBall x₀ (3 * r)) < ENNReal.ofReal (1 / 16))
    {ι : Type*} (t₀ : Finset ι) (p₀ : ι → P₀) (d₀ : ι → ℝ)
    (hd₀ : ∀ v ∈ t₀, 0 ≤ d₀ v)
    (hpw₀ : ∀ v ∈ t₀, ∀ w ∈ t₀, v ≠ w →
      Disjoint (Metric.closedBall (p₀ v) (d₀ v)) (Metric.closedBall (p₀ w) (d₀ w)))
    (hsum₀ : (∑ v ∈ t₀, d₀ v) ≤ r / 10000)
    (hball_in : ∀ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v) ⊆ Metric.ball (P₀.orthogonalProjectionOnto x₀) R')
    (hz_ex : ∃ z ∈ comp, S.position z ∈ Metric.ball x₀ (R' / 8))
    (hlip : ∀ z₁ ∈ comp, ∀ z₂ ∈ comp,
      S.position z₁ ∈ Metric.ball x₀ (R' / 4) → S.position z₂ ∈ Metric.ball x₀ (R' / 4) →
      dist (P₀.orthogonalProjectionOnto (S.position z₁))
        (P₀.orthogonalProjectionOnto (S.position z₂)) ≤ r / 5000 →
      dist (S.position z₁) (S.position z₂) < r / 1000) :
    let g₀ := P₀.orthogonalProjectionOnto ∘ S.position
    let B₀ := Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \
      ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v)
    ∃ z ∈ comp ∩ S.position ⁻¹' Metric.ball x₀ (R' / 4), g₀ z ∈ B₀ := by
  intro g₀ B₀
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨z, hz_comp, hz_ball⟩ := hz_ex
  have hz_ball4 : S.position z ∈ Metric.ball x₀ (R' / 4) :=
    Metric.ball_subset_ball (by linarith) hz_ball
  have hz_not_B₀ : g₀ z ∉ B₀ := hnot z ⟨hz_comp, hz_ball4⟩
  have hz_proj : g₀ z ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) R' := by
    dsimp only [g₀]
    rw [Metric.mem_ball, dist_eq_norm, Function.comp_apply, ← map_sub]
    calc ‖P₀.orthogonalProjectionOnto (S.position z - x₀)‖
        ≤ ‖S.position z - x₀‖ :=
          Submodule.norm_orthogonalProjectionOnto_apply_le P₀ (S.position z - x₀)
      _ = dist (S.position z) x₀ := (dist_eq_norm _ _).symm
      _ < R' / 8 := Metric.mem_ball.mp hz_ball
      _ < R' := by linarith
  have hz_in_H : g₀ z ∈ ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v) := by
    by_contra hH; exact hz_not_B₀ ⟨hz_proj, hH⟩
  obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp hz_in_H
  have hdv_le : d₀ v ≤ r / 10000 :=
    (Finset.single_le_sum (fun w hw ↦ hd₀ w hw) hv).trans hsum₀
  -- Find `ε_v > 0` such that the collar around `closedBall (p₀ v) (d₀ v)` lies in `B₀`.
  let O_v : Set P₀ := Metric.ball (P₀.orthogonalProjectionOnto x₀) R' ∩
    ⋂ w ∈ t₀.erase v, (Metric.closedBall (p₀ w) (d₀ w))ᶜ
  have hO_v_open : IsOpen O_v :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ ↦ Metric.isClosed_closedBall.isOpen_compl)
  have hsub_Ov : Metric.closedBall (p₀ v) (d₀ v) ⊆ O_v := by
    refine subset_inter (hball_in v hv) (subset_iInter₂ fun w hw ↦ ?_)
    have ⟨hne, hwt⟩ := Finset.mem_erase.mp hw
    exact Set.disjoint_left.mp (hpw₀ v hv w hwt hne.symm)
  obtain ⟨ε_v, hε_v_pos, hε_v_sub⟩ :=
    (ProperSpace.isCompact_closedBall (p₀ v) (d₀ v)).exists_thickening_subset_open hO_v_open hsub_Ov
  let W_v : Set M := comp ∩ S.position ⁻¹' Metric.ball x₀ (R' / 4) ∩
    g₀ ⁻¹' Metric.ball (p₀ v) (d₀ v + ε_v)
  have hW_v_open : IsOpen W_v := by
    have heq : W_v = (comp ∩ S.position ⁻¹' U_amb) ∩
        S.position ⁻¹' Metric.ball x₀ (R' / 4) ∩ g₀ ⁻¹' Metric.ball (p₀ v) (d₀ v + ε_v) := by
      ext m; simp only [W_v, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, hm3⟩
        exact ⟨⟨⟨hm1, hball_sub_U (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hm2))⟩, hm2⟩, hm3⟩
      · rintro ⟨⟨⟨hm1, _⟩, hm2⟩, hm3⟩; exact ⟨⟨hm1, hm2⟩, hm3⟩
    rw [heq]
    exact (hcomp_open.inter (Metric.isOpen_ball.preimage S.proper.continuous)).inter
      (Metric.isOpen_ball.preimage (P₀.orthogonalProjectionOnto.continuous.comp S.proper.continuous))
  have hW_v_in_closed : ∀ m ∈ W_v, g₀ m ∈ Metric.closedBall (p₀ v) (d₀ v) := by
    intro m ⟨⟨hm_comp, hm_ball⟩, hm_gv⟩
    by_contra hm_out
    have hgt : d₀ v < dist (g₀ m) (p₀ v) := by simpa [Metric.mem_closedBall, not_le] using hm_out
    have hpos : 0 < dist (g₀ m) (p₀ v) := lt_of_le_of_lt (hd₀ v hv) hgt
    let q : P₀ := p₀ v + (d₀ v / dist (g₀ m) (p₀ v)) • (g₀ m - p₀ v)
    have hq_in : q ∈ Metric.closedBall (p₀ v) (d₀ v) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (hd₀ v hv) hpos.le), ← dist_eq_norm, div_mul_cancel₀ _ hpos.ne',
        le_refl]
    have hdist_q : dist (g₀ m) q < ε_v := by
      rw [dist_eq_norm]
      have heq : g₀ m - q = (1 - d₀ v / dist (g₀ m) (p₀ v)) • (g₀ m - p₀ v) := by
        dsimp [q]; rw [sub_smul, one_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
      have h1nn : 0 ≤ 1 - d₀ v / dist (g₀ m) (p₀ v) := by
        rw [sub_nonneg, div_le_one hpos]; exact hgt.le
      rw [abs_of_nonneg h1nn, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
      linarith [Metric.mem_ball.mp hm_gv]
    have hm_Ov : g₀ m ∈ O_v := hε_v_sub (Metric.mem_thickening_iff.mpr ⟨q, hq_in, hdist_q⟩)
    have hm_B₀ : g₀ m ∈ B₀ := by
      refine ⟨hm_Ov.1, ?_⟩
      intro hmH
      obtain ⟨w, hwt, hmw⟩ := mem_iUnion₂.mp hmH
      by_cases hvw : w = v
      · exact hm_out (hvw ▸ hmw)
      · exact (mem_iInter₂.mp hm_Ov.2 w (Finset.mem_erase.mpr ⟨hvw, hwt⟩)) hmw
    exact hnot m ⟨hm_comp, hm_ball⟩ hm_B₀
  have hW_v_small : ∀ m ∈ W_v, S.position m ∈ Metric.ball (S.position z) (r / 1000) := by
    intro m hm
    have hm_cl := hW_v_in_closed m hm
    have hd_proj : dist (g₀ m) (g₀ z) ≤ r / 5000 := by
      calc dist (g₀ m) (g₀ z) ≤ dist (g₀ m) (p₀ v) + dist (p₀ v) (g₀ z) := dist_triangle _ _ _
        _ = dist (g₀ m) (p₀ v) + dist (g₀ z) (p₀ v) := by rw [dist_comm (p₀ v) (g₀ z)]
        _ ≤ d₀ v + d₀ v := add_le_add (Metric.mem_closedBall.mp hm_cl) (Metric.mem_closedBall.mp hzv)
        _ ≤ r / 5000 := by linarith
    exact Metric.mem_ball.mpr (hlip m hm.1.1 z hz_comp hm.1.2 hz_ball4 hd_proj)
  have hW_v_eq_closed : W_v = comp ∩ S.position ⁻¹' Metric.closedBall x₀ (R' / 8 + r / 1000) ∩
      g₀ ⁻¹' Metric.closedBall (p₀ v) (d₀ v) := by
    ext m; constructor
    · intro hm
      refine ⟨⟨hm.1.1, ?_⟩, hW_v_in_closed m hm⟩
      rw [Set.mem_preimage, Metric.mem_closedBall]
      have h1 := Metric.mem_ball.mp (hW_v_small m hm)
      have h2 := Metric.mem_ball.mp hz_ball
      linarith [dist_triangle (S.position m) (S.position z) x₀]
    · rintro ⟨⟨hm1, hm2⟩, hm3⟩
      refine ⟨⟨hm1, ?_⟩, Metric.closedBall_subset_ball (by linarith) hm3⟩
      exact Metric.closedBall_subset_ball (by linarith) hm2
  have hW_v_comp : IsCompact W_v := by
    rw [hW_v_eq_closed]
    have hcl : IsClosed (comp ∩ S.position ⁻¹' Metric.closedBall x₀ (R' / 8 + r / 1000) ∩
        g₀ ⁻¹' Metric.closedBall (p₀ v) (d₀ v)) :=
      (hcomp_closed.inter (Metric.isClosed_closedBall.preimage S.proper.continuous)).inter
        (Metric.isClosed_closedBall.preimage
          (P₀.orthogonalProjectionOnto.continuous.comp S.proper.continuous))
    exact (S.proper.isCompact_preimage (isCompact_closedBall x₀ (R' / 8 + r / 1000))).of_isClosed_subset
      hcl (fun _ hm ↦ hm.1.2)
  have hK_comp : IsCompact (W_v ∩ S.position ⁻¹' Metric.closedBall (S.position z) (r / 4)) :=
    hW_v_comp.inter_right (Metric.isClosed_closedBall.preimage S.proper.continuous)
  have hmult := S.local_multiplicity_bound hW_v_open hK_comp (by positivity : 0 < r / 4)
    (η := 1 / 4) (by norm_num) (by norm_num)
  have hz_W : z ∈ W_v := ⟨⟨hz_comp, hz_ball4⟩, Metric.closedBall_subset_ball (by linarith) hzv⟩
  have hcard_ge : (1 : ℝ) ≤ (Nat.card ↥(W_v ∩ S.position ⁻¹' {S.position z}) : ℝ) := by
    let _ := ((S.finite_position_fiber (S.position z)).subset
      (show W_v ∩ S.position ⁻¹' {S.position z} ⊆ _ from inter_subset_right)).to_subtype
    have : Nonempty ↥(W_v ∩ S.position ⁻¹' {S.position z}) := ⟨⟨z, hz_W, rfl⟩⟩
    exact_mod_cast Nat.card_pos (α := ↥(W_v ∩ S.position ⁻¹' {S.position z}))
  have hE_le : (∫ x in W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4),
      ‖S.meanCurvature x‖ ^ 2 ∂S.area) ≤ 1 / 8 := by
    have hsub : W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4) ⊆
        S.position ⁻¹' Metric.closedBall x₀ (3 * r) := fun m hm ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall]
      have h1 := Metric.mem_ball.mp hm.1.1.2
      linarith
    have hmc_le : S.meanCurvatureEnergyMeasure (Metric.closedBall x₀ (3 * r)) ≤
        ENNReal.ofReal (1 / 8) := by
      calc S.meanCurvatureEnergyMeasure (Metric.closedBall x₀ (3 * r))
          ≤ ((2 : ℝ≥0∞) • S.curvatureEnergyMeasure) (Metric.closedBall x₀ (3 * r)) :=
              S.meanCurvatureEnergyMeasure_le_two_curvatureEnergyMeasure _
        _ = 2 * S.curvatureEnergyMeasure (Metric.closedBall x₀ (3 * r)) := by simp
        _ ≤ 2 * ENNReal.ofReal (1 / 16) := by gcongr
        _ = ENNReal.ofReal (1 / 8) := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hlint : ∫⁻ x in W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4),
        ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area ≤ ENNReal.ofReal (1 / 8) := by
      calc ∫⁻ x in W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4),
              ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area
          ≤ ∫⁻ x in S.position ⁻¹' Metric.closedBall x₀ (3 * r),
              ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area := lintegral_mono_set hsub
        _ = S.meanCurvatureEnergyMeasure (Metric.closedBall x₀ (3 * r)) := by
              rw [S.meanCurvatureEnergyMeasure_apply Metric.isClosed_closedBall.measurableSet]
        _ ≤ ENNReal.ofReal (1 / 8) := hmc_le
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (by exact (S.continuous_meanCurvature.norm.pow 2).aestronglyMeasurable)]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hle
  have harea_lo : ((3 / 4 : ℝ) * Real.pi - 1 / 32) * (r / 4) ^ 2 ≤
      S.area.real (W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4)) := by
    have h1 : (3 / 4 : ℝ) * Real.pi ≤
        S.area.real (W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4)) / (r / 4) ^ 2 +
          (1 / 8 : ℝ) / (16 * (1 / 4)) := by
      have hmul : (1 - (1 / 4 : ℝ)) * (Real.pi * 1) ≤
          (1 - (1 / 4 : ℝ)) * (Real.pi * (Nat.card ↥(W_v ∩ S.position ⁻¹' {S.position z}) : ℝ)) := by
        gcongr
      have hdiv : (∫ x in W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4),
            ‖S.meanCurvature x‖ ^ 2 ∂S.area) / (16 * (1 / 4 : ℝ)) ≤ (1 / 8 : ℝ) / (16 * (1 / 4)) := by
        gcongr
      linarith
    have h2 : (3 / 4 : ℝ) * Real.pi - 1 / 32 ≤
        S.area.real (W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4)) / (r / 4) ^ 2 := by
      linarith
    have hr4 : 0 < (r / 4) ^ 2 := by positivity
    rwa [le_div_iff₀ hr4] at h2
  have harea_hi : S.area.real (W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4)) <
      Real.pi * (1 + 1 / 8) * (r / 1000) ^ 2 := by
    have hsub : W_v ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 4) ⊆
        comp ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 1000) := fun m hm ↦
      ⟨hm.1.1.1, hW_v_small m hm.1⟩
    have hz_U : S.position z ∈ U_amb :=
      hball_sub_U (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz_ball))
    have hfin : S.area (comp ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 1000)) ≠ ⊤ := by
      have hsub_cl : comp ∩ S.position ⁻¹' Metric.ball (S.position z) (r / 1000) ⊆
          S.position ⁻¹' Metric.closedBall (S.position z) (r / 1000) :=
        inter_subset_right.trans (preimage_mono Metric.ball_subset_closedBall)
      let _ := S.area_compact_finite
      exact ((measure_mono hsub_cl).trans_lt
        (S.proper.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top).ne
    exact (measureReal_mono hsub hfin).trans_lt (hEmb_area (S.position z) hz_U (r / 1000) ⟨by positivity, hRi⟩)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  nlinarith

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [Nonempty M] [MeasurableSpace E] [BorelSpace E] in
/-- **Single-sheet `m' = 1` on a punctured disk `B₀ = ball (π₀ x₀) R' \ ⋃ closedBall (p₀ v) (d₀ v)`**:
combines `native_cover_fiber_card_mul_area_le_area` (lower bound `m' * volume (b '' B₀)`)
with `D.eventually_embedded_compSet` (upper bound `< π * (9/8) * ((51/50) * R')^2 < 2 * volume (b '' B₀)`)
and `card_eq_one_of_pos_area_and_lt_two_mul`. -/
public theorem card_eq_one_on_punctured_ball
    {S : ProperImmersedSurfaceSlice M E}
    (P₀ : Submodule ℝ E) (b_iso : P₀ ≃ₗᵢ[ℝ] ℂ)
    {U_sheet : Set M} (hU_open : IsOpen U_sheet)
    {comp : Set M} (hU_comp : U_sheet ⊆ comp)
    {x₀ : E} {R' R_i : ℝ} (hR' : 0 < R') (hRi : (51 / 50 : ℝ) * R' ≤ R_i)
    (hEmb_area : ∀ s ∈ Ioc (0 : ℝ) R_i,
      S.area.real (comp ∩ S.position ⁻¹' Metric.ball x₀ s) < Real.pi * (1 + 1 / 8) * s ^ 2)
    {ι : Type*} (t₀ : Finset ι) (p₀ : ι → P₀) (d₀ : ι → ℝ)
    (hd₀ : ∀ v ∈ t₀, 0 ≤ d₀ v)
    (hpw₀ : ∀ v ∈ t₀, ∀ w ∈ t₀, v ≠ w →
      Disjoint (Metric.closedBall (p₀ v) (d₀ v)) (Metric.closedBall (p₀ w) (d₀ w)))
    (hsum₀ : (∑ v ∈ t₀, d₀ v) ≤ R' / 100)
    (hball_in : ∀ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v) ⊆ Metric.ball (P₀.orthogonalProjectionOnto x₀) R')
    (hCov : IsCoveringMapOn (U_sheet.domRestrict (P₀.orthogonalProjectionOnto ∘ S.position))
      (Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \ ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v)))
    (hFin : ∀ w ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \ ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v),
      (U_sheet ∩ (P₀.orthogonalProjectionOnto ∘ S.position) ⁻¹' {w}).Finite)
    (hNonempty : ∃ z ∈ U_sheet,
      (P₀.orthogonalProjectionOnto ∘ S.position) z ∈
        Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \ ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v))
    (hInBall : ∀ z ∈ U_sheet,
      (P₀.orthogonalProjectionOnto ∘ S.position) z ∈
        Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \ ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v) →
      S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) :
    let g₀ := P₀.orthogonalProjectionOnto ∘ S.position
    let B₀ := Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \
      ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v)
    ∀ w ∈ B₀, Nat.card ↥(U_sheet ∩ g₀ ⁻¹' {w}) = 1 := by
  intro g₀ B₀ w hw
  classical
  have hdim : 2 ≤ Module.finrank ℝ P₀ := by
    rw [b_iso.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  have hB₀_open : IsOpen B₀ :=
    Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)
  have hB₀_conn : IsPreconnected B₀ :=
    isPreconnected_ball_sdiff_disjoint_closedBalls hdim (P₀.orthogonalProjectionOnto x₀) hR'
      t₀ p₀ d₀ hd₀ hpw₀ hball_in
  obtain ⟨m', hCount, hPos, _⟩ := exists_const_card_open_patch_fiber_of_covering hCov
    (fun v hv ↦ by
      let e : ↥(U_sheet.domRestrict g₀ ⁻¹' {v}) ≃ ↥(U_sheet ∩ g₀ ⁻¹' {v}) :=
        { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
          invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let _ : Finite ↥(U_sheet ∩ g₀ ⁻¹' {v}) := hFin v hv
      let _ : Finite ↥(U_sheet.domRestrict g₀ ⁻¹' {v}) := Finite.of_equiv _ e.symm
      exact Set.toFinite _)
    Subset.rfl hB₀_conn ⟨w, hw⟩
  rw [(hCount w hw).2]
  have hm_pos : 0 < m' := hPos.mpr hNonempty
  have hpi_coe : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
  have hvol_ball : volume (b_iso '' Metric.ball (P₀.orthogonalProjectionOnto x₀) R') =
      ENNReal.ofReal (Real.pi * R' ^ 2) := by
    have himg : b_iso '' Metric.ball (P₀.orthogonalProjectionOnto x₀) R' =
        Metric.ball (b_iso (P₀.orthogonalProjectionOnto x₀)) R' := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [Metric.mem_ball, b_iso.isometry.dist_eq] using hu
      · intro hz
        refine ⟨b_iso.symm z, ?_, b_iso.apply_symm_apply z⟩
        rw [Metric.mem_ball, ← b_iso.isometry.dist_eq, b_iso.apply_symm_apply]
        exact Metric.mem_ball.mp hz
    rw [himg, Complex.volume_ball, hpi_coe, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hR'.le, mul_comm]
  have hvol_holes : volume (b_iso '' ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v)) ≤
      ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) := by
    have himg : b_iso '' ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v) =
        ⋃ v ∈ t₀, Metric.closedBall (b_iso (p₀ v)) (d₀ v) := by
      ext z; simp only [mem_image, mem_iUnion₂]
      constructor
      · rintro ⟨u, ⟨v, hv, huv⟩, rfl⟩
        exact ⟨v, hv, by simpa [Metric.mem_closedBall, b_iso.isometry.dist_eq] using huv⟩
      · rintro ⟨v, hv, hzv⟩
        refine ⟨b_iso.symm z, ⟨v, hv, ?_⟩, b_iso.apply_symm_apply z⟩
        rw [Metric.mem_closedBall, ← b_iso.isometry.dist_eq, b_iso.apply_symm_apply]
        exact Metric.mem_closedBall.mp hzv
    rw [himg]
    have hsq_sum : ∑ v ∈ t₀, d₀ v ^ 2 ≤ (∑ v ∈ t₀, d₀ v) ^ 2 := by
      revert hd₀
      refine Finset.induction_on t₀ (by simp) fun a s ha ih hnn ↦ ?_
      have hnn_a : 0 ≤ d₀ a := hnn a (Finset.mem_insert_self a s)
      have hnn_s : ∀ v ∈ s, 0 ≤ d₀ v := fun v hv ↦ hnn v (Finset.mem_insert_of_mem hv)
      have hsum_s : 0 ≤ ∑ v ∈ s, d₀ v := Finset.sum_nonneg hnn_s
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hih := ih hnn_s
      nlinarith
    calc volume (⋃ v ∈ t₀, Metric.closedBall (b_iso (p₀ v)) (d₀ v))
        ≤ ∑ v ∈ t₀, volume (Metric.closedBall (b_iso (p₀ v)) (d₀ v)) :=
          measure_biUnion_finset_le t₀ _
      _ = ∑ v ∈ t₀, ENNReal.ofReal (Real.pi * d₀ v ^ 2) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [Complex.volume_closedBall, hpi_coe, ENNReal.ofReal_mul Real.pi_pos.le,
            ENNReal.ofReal_pow (hd₀ v hv), mul_comm]
      _ = ENNReal.ofReal (∑ v ∈ t₀, Real.pi * d₀ v ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun v _ ↦ by positivity]
      _ = ENNReal.ofReal (Real.pi * ∑ v ∈ t₀, d₀ v ^ 2) := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (∑ v ∈ t₀, d₀ v) ^ 2 ≤ (R' / 100) ^ 2 := by
            have hnn : 0 ≤ ∑ v ∈ t₀, d₀ v := Finset.sum_nonneg hd₀
            nlinarith
          nlinarith [Real.pi_pos]
  have hvol_B₀ : ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) ≤
      volume (b_iso '' B₀) := by
    have hdiff : b_iso '' B₀ = (b_iso '' Metric.ball (P₀.orthogonalProjectionOnto x₀) R') \
        (b_iso '' ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v)) :=
      Set.image_sdiff b_iso.injective _ _
    rw [hdiff]
    let A_set := b_iso '' Metric.ball (P₀.orthogonalProjectionOnto x₀) R'
    let H_set := b_iso '' ⋃ v ∈ t₀, Metric.closedBall (p₀ v) (d₀ v)
    have hsub_vol : volume A_set ≤ volume (A_set \ H_set) + volume H_set := by
      calc volume A_set
          ≤ volume ((A_set \ H_set) ∪ H_set) :=
            measure_mono fun x hx ↦ by by_cases h : x ∈ H_set; exact Or.inr h; exact Or.inl ⟨hx, h⟩
        _ ≤ volume (A_set \ H_set) + volume H_set := measure_union_le _ _
    have hadd_eq : ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) +
        ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) = ENNReal.ofReal (Real.pi * R' ^ 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hfin_h : volume H_set ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_holes
    change ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) ≤ volume (A_set \ H_set)
    have hle2 : ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) + volume H_set ≤
        volume (A_set \ H_set) + volume H_set := by
      calc ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) + volume H_set
          ≤ ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) +
              ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) := add_le_add_right hvol_holes _
        _ = volume A_set := hadd_eq.trans hvol_ball.symm
        _ ≤ volume (A_set \ H_set) + volume H_set := hsub_vol
    exact (ENNReal.add_le_add_iff_right hfin_h).mp hle2
  have hmul_le : (m' : ℝ≥0∞) * volume (b_iso '' B₀) ≤ S.area (U_sheet ∩ g₀ ⁻¹' B₀) := by
    have hb := S.native_cover_fiber_card_mul_area_le_area P₀ b_iso hU_open.measurableSet
      hB₀_open hB₀_conn hw hCov (hFin w hw)
    change (Nat.card ↥(U_sheet ∩ g₀ ⁻¹' {w}) : ℝ≥0∞) * volume (b_iso '' B₀) ≤
      S.area (U_sheet ∩ g₀ ⁻¹' B₀) at hb
    rwa [(hCount w hw).2] at hb
  have harea_lt : S.area (U_sheet ∩ g₀ ⁻¹' B₀) < 2 * volume (b_iso '' B₀) := by
    have hsub : U_sheet ∩ g₀ ⁻¹' B₀ ⊆ comp ∩ S.position ⁻¹' Metric.ball x₀ ((51 / 50 : ℝ) * R') :=
      fun z hz ↦ ⟨hU_comp hz.1, hInBall z hz.1 hz.2⟩
    have hfin : S.area (comp ∩ S.position ⁻¹' Metric.ball x₀ ((51 / 50 : ℝ) * R')) ≠ ⊤ := by
      let _ := S.area_compact_finite
      exact ((measure_mono (inter_subset_right.trans (preimage_mono Metric.ball_subset_closedBall))).trans_lt
        (S.proper.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top).ne
    have h1 : S.area (U_sheet ∩ g₀ ⁻¹' B₀) ≤
        ENNReal.ofReal (S.area.real (comp ∩ S.position ⁻¹' Metric.ball x₀ ((51 / 50 : ℝ) * R'))) := by
      rw [measureReal_def, ENNReal.ofReal_toReal hfin]
      exact measure_mono hsub
    have h2 : ENNReal.ofReal (S.area.real (comp ∩ S.position ⁻¹' Metric.ball x₀ ((51 / 50 : ℝ) * R'))) <
        ENNReal.ofReal (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * R') ^ 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hEmb_area ((51 / 50 : ℝ) * R') ⟨by positivity, hRi⟩)
    have h3 : ENNReal.ofReal (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * R') ^ 2) ≤
        2 * ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hR2 : 0 < R' ^ 2 := sq_pos_of_pos hR'
      nlinarith [Real.pi_pos]
    have h4 : 2 * ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) ≤
        2 * volume (b_iso '' B₀) := mul_le_mul_right hvol_B₀ 2
    exact (h1.trans_lt h2).trans_le (h3.trans h4)
  exact card_eq_one_of_pos_area_and_lt_two_mul (fun _ ↦ hm_pos) hmul_le
    (lt_of_lt_of_le (by
      have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have h2 : (1 : ℝ≥0∞) ≤ (m' : ℝ≥0∞) := by exact_mod_cast hm_pos
      calc (0 : ℝ≥0∞) < 1 * ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) := by
            simpa using h1
        _ ≤ (m' : ℝ≥0∞) * volume (b_iso '' B₀) := mul_le_mul' h2 hvol_B₀) hmul_le)
    harea_lt

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
/-- **Gluing finite patch normal lifts into a global smooth local diffeomorphism `Φ` on `V_open`**:
given a late slice `k`, an open set `V_open ⊆ K_cl`, a finite cover `(W_α, i_α, r_α)` of `K_cl`,
and per-patch smooth local-diffeomorphism lifts `Φ_α` on `V_open ∩ W_α` that agree on overlaps
`V_open ∩ W_α ∩ W_β` (e.g. via `normalRetraction_eventually_eq` + single-sheet uniqueness),
produces a single map `Φ : D.atlas.manifold → M` satisfying:
- `ContMDiffOn IP IP ∞ Φ V_open`
- `InjOn Φ V_open`
- `∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M, y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source`. -/
public theorem exists_glued_normal_lift_of_patch_lifts
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {K_cl : Set D.atlas.manifold}
    {n_pat : ℕ}
    (W_pat : Fin n_pat → Set D.atlas.manifold)
    (_hW_open : ∀ α, IsOpen (W_pat α))
    (hW_cov : K_cl ⊆ ⋃ α, W_pat α)
    {V_open : Set D.atlas.manifold} (_hV_open : IsOpen V_open) (hV_sub : V_open ⊆ K_cl)
    (Φ_pat : Fin n_pat → D.atlas.manifold → M)
    (hΦ_agree : ∀ α β, ∀ y ∈ V_open ∩ W_pat α ∩ W_pat β, Φ_pat α y = Φ_pat β y)
    (hΦ_loc : ∀ α, ∀ y ∈ V_open ∩ W_pat α,
      ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
        y ∈ e_y.source ∧ e_y.source ⊆ V_open ∩ W_pat α ∧
        EqOn e_y (Φ_pat α) e_y.source ∧ ContMDiffOn IP IP ∞ e_y e_y.source)
    (hΦ_inj : ∀ Φ : D.atlas.manifold → M,
      (∀ α, ∀ y ∈ V_open ∩ W_pat α, Φ y = Φ_pat α y) → InjOn Φ V_open) :
    ∃ Φ : D.atlas.manifold → M,
      (∀ α, ∀ y ∈ V_open ∩ W_pat α, Φ y = Φ_pat α y) ∧
      ContMDiffOn IP IP ∞ Φ V_open ∧
      InjOn Φ V_open ∧
      ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
        y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source := by
  classical
  let Φ : D.atlas.manifold → M := fun y ↦
    if h : ∃ α : Fin n_pat, y ∈ W_pat α then Φ_pat (Classical.choose h) y else Classical.arbitrary M
  have hΦ_eq : ∀ α, ∀ y ∈ V_open ∩ W_pat α, Φ y = Φ_pat α y := by
    intro α y ⟨hyV, hyW⟩
    have hex : ∃ β : Fin n_pat, y ∈ W_pat β := ⟨α, hyW⟩
    dsimp only [Φ]
    rw [dite_eq_left hex]
    exact hΦ_agree (Classical.choose hex) α y ⟨⟨hyV, Classical.choose_spec hex⟩, hyW⟩
  refine ⟨Φ, hΦ_eq, ?_, hΦ_inj Φ hΦ_eq, ?_⟩
  · intro y hyV
    obtain ⟨α, hyW⟩ := mem_iUnion.mp (hW_cov (hV_sub hyV))
    obtain ⟨e_y, hy_src, he_sub, he_eq, he_smooth⟩ := hΦ_loc α y ⟨hyV, hyW⟩
    have hev : Φ =ᶠ[𝓝 y] e_y := by
      filter_upwards [e_y.open_source.mem_nhds hy_src] with z hz
      exact (hΦ_eq α z (he_sub hz)).trans (he_eq hz).symm
    exact ((he_smooth.contMDiffAt (e_y.open_source.mem_nhds hy_src)).congr_of_eventuallyEq hev).contMDiffWithinAt
  · intro y hyV
    obtain ⟨α, hyW⟩ := mem_iUnion.mp (hW_cov (hV_sub hyV))
    obtain ⟨e_y, hy_src, he_sub, he_eq, _⟩ := hΦ_loc α y ⟨hyV, hyW⟩
    refine ⟨e_y, hy_src, he_sub.trans inter_subset_left, fun z hz ↦ ?_⟩
    exact (he_eq hz).trans (hΦ_eq α z (he_sub hz)).symm

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- **Uniform overlap coincidence of local normal retractions and material components**:
given a finite patch cover `(W_pat α, U_ret α, t_ret α, r_pat α, i_pat α)` of compact `K_cl`
with `closure (W_pat α) ⊆ U_ret α ∩ range (D.atlas.ιMap (i_pat α))`, there exist `ε_ov > 0`
and `K_ov : ℕ` such that for all `k ≥ K_ov`, all `α, β : Fin n_pat`, and all
`y ∈ K_cl ∩ W_pat α ∩ W_pat β`:
1. `r_pat α z = r_pat β z` for all `z ∈ E` with `dist z (D.atlas.immersion y) < ε_ov`, and
2. `m ∈ D.compSet (i_pat α) k ↔ m ∈ D.compSet (i_pat β) k` for all `m : M` with
   `dist ((S (D.diag k)).position m) (D.atlas.immersion y) < ε_ov`. -/
public theorem exists_overlap_retraction_and_compSet_eq
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {K_cl : Set D.atlas.manifold} (hK : IsCompact K_cl)
    {n_pat : ℕ}
    (W_pat U_ret : Fin n_pat → Set D.atlas.manifold)
    (t_ret : Fin n_pat → Set E)
    (ht_open : ∀ α, IsOpen (t_ret α))
    (r_pat : Fin n_pat → E → D.atlas.manifold)
    (hr_smooth : ∀ α, ContMDiffOn 𝓘(ℝ, E) IP ∞ (r_pat α) (t_ret α))
    (hleft : ∀ α, ∀ w ∈ U_ret α, r_pat α (D.atlas.immersion w) = w)
    (hnorm : ∀ α, ∀ z ∈ t_ret α, r_pat α z ∈ U_ret α ∧
      z - D.atlas.immersion (r_pat α z) ∈ TauCeti.normalSubspace IP D.atlas.immersion (r_pat α z))
    (himg : ∀ α, D.atlas.immersion '' U_ret α ⊆ t_ret α)
    (i_pat : Fin n_pat → D.atlas.ι)
    (hW_cl_sub : ∀ α, closure (W_pat α) ⊆ U_ret α ∩ range (D.atlas.ιMap (i_pat α))) :
    ∃ (ε_ov : ℝ) (K_ov : ℕ), 0 < ε_ov ∧
      ∀ (k : ℕ), K_ov ≤ k →
      ∀ (α β : Fin n_pat) (y : D.atlas.manifold),
        y ∈ K_cl ∩ W_pat α ∩ W_pat β →
        (∀ z : E, dist z (D.atlas.immersion y) < ε_ov → r_pat α z = r_pat β z) ∧
        (∀ m : M, dist ((S (D.diag k)).position m) (D.atlas.immersion y) < ε_ov →
          (m ∈ D.compSet (i_pat α) k ↔ m ∈ D.compSet (i_pat β) k)) := by
  have hpair_ov : ∀ α β : Fin n_pat,
      ∃ (ε_ab : ℝ) (K_ab : ℕ), 0 < ε_ab ∧
        ∀ (k : ℕ), K_ab ≤ k →
        ∀ y ∈ K_cl ∩ closure (W_pat α) ∩ closure (W_pat β),
          (∀ z : E, dist z (D.atlas.immersion y) < ε_ab → r_pat α z = r_pat β z) ∧
          (∀ m : M, dist ((S (D.diag k)).position m) (D.atlas.immersion y) < ε_ab →
            (m ∈ D.compSet (i_pat α) k ↔ m ∈ D.compSet (i_pat β) k)) := by
    intro α β
    let K_ab : Set D.atlas.manifold := K_cl ∩ closure (W_pat α) ∩ closure (W_pat β)
    have hK_ab : IsCompact K_ab :=
      (hK.inter_right isClosed_closure).inter_right isClosed_closure
    have hpt : ∀ y ∈ K_ab, ∃ (O_y : Set D.atlas.manifold) (ρ_y : ℝ) (K_y : ℕ),
        IsOpen O_y ∧ y ∈ O_y ∧ 0 < ρ_y ∧
        ∀ (k : ℕ), K_y ≤ k → ∀ w ∈ O_y,
          (∀ z : E, dist z (D.atlas.immersion w) < ρ_y → r_pat α z = r_pat β z) ∧
          (∀ m : M, dist ((S (D.diag k)).position m) (D.atlas.immersion w) < ρ_y →
            (m ∈ D.compSet (i_pat α) k ↔ m ∈ D.compSet (i_pat β) k)) := by
      intro y ⟨⟨_, hyα⟩, hyβ⟩
      have hα_mem := hW_cl_sub α hyα
      have hβ_mem := hW_cl_sub β hyβ
      obtain ⟨ρ₁, hρ₁_pos, hρ₁_eq⟩ := exists_ball_normalRetraction_eq D.atlas
        (ht_open α) (ht_open β) (hr_smooth α) (hr_smooth β)
        (hleft α) (hleft β) (hnorm α) (hnorm β) (himg α) (himg β) hα_mem.1 hβ_mem.1
      obtain ⟨a₁, ha₁⟩ := hα_mem.2
      obtain ⟨a₂, ha₂⟩ := hβ_mem.2
      have hO_mem : D.atlas.immersion y ∈ D.atlas.O (i_pat α) (i_pat β) := by
        have heq_ι : D.atlas.ιMap (i_pat α) a₁ = D.atlas.ιMap (i_pat β) a₂ := ha₁.trans ha₂.symm
        have h2 := ((D.atlas.ιMap_eq_iff (i_pat α) (i_pat β) a₁ a₂).mp heq_ι).2
        rwa [← D.atlas.immersion_comp_ιMap, ha₁] at h2
      obtain ⟨_, ρ₂, hρ₂_pos, _, hcomp_ev⟩ :=
        (D.O_iff_local_eq (i_pat α) (i_pat β) (D.atlas.immersion y)).mp hO_mem
      obtain ⟨K_y, hK_y⟩ := Filter.eventually_atTop.mp hcomp_ev
      let ρ_y : ℝ := min (ρ₁ / 2) (ρ₂ / 2)
      have hρ_y_pos : 0 < ρ_y := by positivity
      let O_y : Set D.atlas.manifold := D.atlas.immersion ⁻¹' Metric.ball (D.atlas.immersion y) ρ_y
      refine ⟨O_y, ρ_y, K_y, Metric.isOpen_ball.preimage D.atlas.continuous_immersion,
        Metric.mem_ball_self hρ_y_pos, hρ_y_pos, fun k hk w hw ↦ ⟨?_, ?_⟩⟩
      · intro z hz
        apply hρ₁_eq z
        rw [Metric.mem_ball]
        have h1 : dist (D.atlas.immersion w) (D.atlas.immersion y) < ρ_y := Metric.mem_ball.mp hw
        have h2 : ρ_y ≤ ρ₁ / 2 := min_le_left _ _
        linarith [dist_triangle z (D.atlas.immersion w) (D.atlas.immersion y)]
      · intro m hm
        have hm_ball : (S (D.diag k)).position m ∈ Metric.ball (D.atlas.immersion y) ρ₂ := by
          rw [Metric.mem_ball]
          have h1 : dist (D.atlas.immersion w) (D.atlas.immersion y) < ρ_y := Metric.mem_ball.mp hw
          have h2 : ρ_y ≤ ρ₂ / 2 := min_le_right _ _
          linarith [dist_triangle ((S (D.diag k)).position m) (D.atlas.immersion w) (D.atlas.immersion y)]
        have heq_set := hK_y k hk
        constructor
        · intro hmα
          have hmem : m ∈ D.compSet (i_pat α) k ∩
              (S (D.diag k)).position ⁻¹' Metric.ball (D.atlas.immersion y) ρ₂ := ⟨hmα, hm_ball⟩
          rw [heq_set] at hmem
          exact hmem.1
        · intro hmβ
          have hmem : m ∈ D.compSet (i_pat β) k ∩
              (S (D.diag k)).position ⁻¹' Metric.ball (D.atlas.immersion y) ρ₂ := ⟨hmβ, hm_ball⟩
          rw [← heq_set] at hmem
          exact hmem.1
    choose O_y ρ_y K_y hO_open hyO hρ_pos hO_prop using fun y : K_ab ↦ hpt y.1 y.2
    obtain ⟨t, ht⟩ := hK_ab.elim_finite_subcover O_y hO_open (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyO ⟨y, hy⟩⟩)
    let ε_ab : ℝ := if hne : t.Nonempty then (t.image ρ_y).min' (by simpa using hne) else 1
    let K_ab_idx : ℕ := t.sup K_y
    have hε_pos : 0 < ε_ab := by
      dsimp [ε_ab]
      split_ifs with hne
      · obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.min'_mem (t.image ρ_y) (by simpa using hne))
        rw [← hy]; exact hρ_pos y
      · exact zero_lt_one
    refine ⟨ε_ab, K_ab_idx, hε_pos, fun k hk w hw ↦ ?_⟩
    obtain ⟨y, hy_mem, hwO⟩ := mem_iUnion₂.mp (ht hw)
    have hε_le : ε_ab ≤ ρ_y y := by
      dsimp [ε_ab]; rw [dite_eq_left ⟨y, hy_mem⟩]
      exact Finset.min'_le (t.image ρ_y) (ρ_y y) (Finset.mem_image.mpr ⟨y, hy_mem, rfl⟩)
    have hK_le : K_y y ≤ k := (Finset.le_sup hy_mem).trans hk
    exact ⟨fun z hz ↦ (hO_prop y k hK_le w hwO).1 z (hz.trans_le hε_le),
      fun m hm ↦ (hO_prop y k hK_le w hwO).2 m (hm.trans_le hε_le)⟩
  choose ε_ab K_ab hε_ab_pos hε_ab_prop using fun p : Fin n_pat × Fin n_pat ↦ hpair_ov p.1 p.2
  let allPairs : Finset (Fin n_pat × Fin n_pat) := Finset.univ
  let ε_ov : ℝ := if hne : allPairs.Nonempty then (allPairs.image ε_ab).min' (by simpa using hne) else 1
  let K_ov : ℕ := allPairs.sup K_ab
  have hε_ov_pos : 0 < ε_ov := by
    dsimp [ε_ov]
    split_ifs with hne
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem (allPairs.image ε_ab) (by simpa using hne))
      rw [← hp]; exact hε_ab_pos p
    · exact zero_lt_one
  refine ⟨ε_ov, K_ov, hε_ov_pos, fun k hk α β y ⟨⟨hyK, hyα⟩, hyβ⟩ ↦ ?_⟩
  have hp_mem : (α, β) ∈ allPairs := Finset.mem_univ _
  have hε_le : ε_ov ≤ ε_ab (α, β) := by
    dsimp [ε_ov]; rw [dite_eq_left ⟨(α, β), hp_mem⟩]
    exact Finset.min'_le (allPairs.image ε_ab) (ε_ab (α, β)) (Finset.mem_image.mpr ⟨(α, β), hp_mem, rfl⟩)
  have hK_le : K_ab (α, β) ≤ k := (Finset.le_sup hp_mem).trans hk
  have hy_cl : y ∈ K_cl ∩ closure (W_pat α) ∩ closure (W_pat β) :=
    ⟨⟨hyK, subset_closure hyα⟩, subset_closure hyβ⟩
  exact ⟨fun z hz ↦ (hε_ab_prop (α, β) k hK_le y hy_cl).1 z (hz.trans_le hε_le),
    fun m hm ↦ (hε_ab_prop (α, β) k hK_le y hy_cl).2 m (hm.trans_le hε_le)⟩

end GluingAndGlobalInjectivity

/-! ## Section 4: Uniform Small-Atom Radius, 2D Packing Bound & Local-Window Seam Budget (B1+B2 Interface) -/

section LocalWindowSeamInterface

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M : Type} {E : Type*}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- **Uniform small-atom radius on compact `K_cl`**:
given compact `K_cl ⊆ D.atlas.manifold` where every point has `Λ {D.atlas.immersion y} < ENNReal.ofReal δ_atom`,
produces a uniform radius `R_* > 0` and uniform strict upper bound `b_* < ENNReal.ofReal δ_atom`
holding simultaneously for every `y ∈ K_cl` and every `r ∈ Ioc 0 R_*`, both for `Λ` and eventually
for `(S (D.diag k)).curvatureEnergyMeasure`. -/
public theorem exists_uniform_radius_small_atom_on_compact
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (Λ : Measure E) [Λ.OuterRegular]
    (hΛ : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    {K_cl : Set D.atlas.manifold} (hK : IsCompact K_cl)
    {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ y ∈ K_cl, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) :
    ∃ (R_star : ℝ) (b_star : ℝ≥0∞), 0 < R_star ∧ b_star < ENNReal.ofReal δ ∧
      (∀ y ∈ K_cl, ∀ r ∈ Ioc (0 : ℝ) R_star,
        Λ (Metric.closedBall (D.atlas.immersion y) (3 * r)) < b_star) ∧
      ∀ᶠ k in atTop, ∀ y ∈ K_cl, ∀ r ∈ Ioc (0 : ℝ) R_star,
        (S (D.diag k)).curvatureEnergyMeasure (Metric.closedBall (D.atlas.immersion y) (3 * r)) < b_star := by
  let _ : ∀ k, IsFiniteMeasureOnCompacts (S (D.diag k)).curvatureEnergyMeasure :=
    fun k ↦ (S (D.diag k)).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hK_img : IsCompact (D.atlas.immersion '' K_cl) :=
    hK.image D.atlas.continuous_immersion
  have hsmall_img : ∀ z ∈ D.atlas.immersion '' K_cl, Λ {z} < ENNReal.ofReal δ := by
    rintro _ ⟨y, hy, rfl⟩; exact hsmall y hy
  obtain ⟨r₀, hr₀, b_star, hb_lt, hΛ_unif, hS_unif⟩ :=
    exists_uniform_closedBall_joint_slack_of_no_large_atom hΛ hK_img
      (ENNReal.ofReal_pos.mpr hδ) hsmall_img
  refine ⟨r₀ / 3, b_star, by positivity, hb_lt, ?_, ?_⟩
  · intro y hy r hr
    have hsub : Metric.closedBall (D.atlas.immersion y) (3 * r) ⊆
        Metric.closedBall (D.atlas.immersion y) r₀ :=
      Metric.closedBall_subset_closedBall (by linarith [hr.2])
    exact (measure_mono hsub).trans_lt (hΛ_unif (D.atlas.immersion y) ⟨y, hy, rfl⟩)
  · filter_upwards [hS_unif] with k hk y hy r hr
    have hsub : Metric.closedBall (D.atlas.immersion y) (3 * r) ⊆
        Metric.closedBall (D.atlas.immersion y) r₀ :=
      Metric.closedBall_subset_closedBall (by linarith [hr.2])
    exact (measure_mono hsub).trans_lt (hk (D.atlas.immersion y) ⟨y, hy, rfl⟩)

/-- Canonical linear isometry equivalence `E2 ≃ₗᵢ[ℝ] ℂ`. -/
private noncomputable def e2ToComplex : E2 ≃ₗᵢ[ℝ] ℂ :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun v ↦ ⟨v 0, v 1⟩
      map_add' := fun u v ↦ Complex.ext (by simp) (by simp)
      map_smul' := fun c v ↦ Complex.ext (by simp) (by simp)
      invFun := fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]
      left_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [EuclideanSpace.equiv]
      right_inv := fun z ↦ Complex.ext (by simp [EuclideanSpace.equiv])
        (by simp [EuclideanSpace.equiv]) }
    (fun v ↦ by
      change ‖(⟨v 0, v 1⟩ : ℂ)‖ ≤ ‖v‖
      have h1 : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
        simp [sq]
      nlinarith [norm_nonneg (⟨v 0, v 1⟩ : ℂ), norm_nonneg v])
    (fun z ↦ by
      change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]‖ ≤ ‖z‖
      have h1 : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
        simp [sq]
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]),
        norm_nonneg z])

/-- **2D Euclidean packing bound**: any `δ`-separated finite subset `T ⊆ Metric.ball c R_out`
in `E2` satisfies `(T.card : ℝ) ≤ (2 * R_out / δ + 1) ^ 2`. -/
public theorem card_separated_net_in_ball_le
    (c : E2) {R_out δ : ℝ} (hR : 0 < R_out) (hδ : 0 < δ)
    (T : Finset E2)
    (hT_sub : ∀ p ∈ T, p ∈ Metric.ball c R_out)
    (hT_sep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist p q) :
    (T.card : ℝ) ≤ (2 * R_out / δ + 1) ^ 2 := by
  let e : E2 ≃ₗᵢ[ℝ] ℂ := e2ToComplex
  have hpi_coe : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
  have hpw : Set.PairwiseDisjoint (T : Set E2) (fun p ↦ Metric.ball (e p) (δ / 2)) := by
    intro p hp q hq hne
    refine Set.disjoint_left.mpr fun z hzp hzq ↦ ?_
    have h1 : dist z (e p) < δ / 2 := Metric.mem_ball.mp hzp
    have h2 : dist z (e q) < δ / 2 := Metric.mem_ball.mp hzq
    have htri := dist_triangle (e p) z (e q)
    rw [dist_comm (e p) z, e.isometry.dist_eq] at htri
    have hsep := hT_sep p hp q hq hne
    linarith
  have hsub_big : (⋃ p ∈ T, Metric.ball (e p) (δ / 2)) ⊆
      Metric.ball (e c) (R_out + δ / 2) := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hz
    rw [Metric.mem_ball]
    have h1 : dist z (e p) < δ / 2 := Metric.mem_ball.mp hzp
    have h2 : dist (e p) (e c) < R_out := by
      rw [e.isometry.dist_eq]; exact Metric.mem_ball.mp (hT_sub p hp)
    linarith [dist_triangle z (e p) (e c)]
  have hvol_le : (∑ p ∈ T, volume (Metric.ball (e p) (δ / 2))) ≤
      volume (Metric.ball (e c) (R_out + δ / 2)) := by
    rw [← MeasureTheory.measure_biUnion_finset hpw (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact measure_mono hsub_big
  have hvol_lhs : (∑ p ∈ T, volume (Metric.ball (e p) (δ / 2))) =
      ENNReal.ofReal ((T.card : ℝ) * (Real.pi * (δ / 2) ^ 2)) := by
    have hterm : ∀ p ∈ T, volume (Metric.ball (e p) (δ / 2)) =
        ENNReal.ofReal (Real.pi * (δ / 2) ^ 2) := fun p _ ↦ by
      rw [Complex.volume_ball, hpi_coe, ENNReal.ofReal_mul Real.pi_pos.le,
        ENNReal.ofReal_pow (by positivity), mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hvol_rhs : volume (Metric.ball (e c) (R_out + δ / 2)) =
      ENNReal.ofReal (Real.pi * (R_out + δ / 2) ^ 2) := by
    rw [Complex.volume_ball, hpi_coe, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow (by positivity), mul_comm]
  rw [hvol_lhs, hvol_rhs] at hvol_le
  have hreal : (T.card : ℝ) * (Real.pi * (δ / 2) ^ 2) ≤ Real.pi * (R_out + δ / 2) ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at this
  have hpos : 0 < Real.pi * (δ / 2) ^ 2 := by positivity
  have hdiv : (T.card : ℝ) ≤ (Real.pi * (R_out + δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2) :=
    (le_div_iff₀ hpos).mpr hreal
  have heq : (Real.pi * (R_out + δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2) =
      (2 * R_out / δ + 1) ^ 2 := by
    field_simp [Real.pi_ne_zero, hδ.ne']
  rwa [heq] at hdiv

/-- **Existence of a maximal `δ`-separated net on any compact subset `K ⊆ E2`**:
every point of `K` lies within distance `< δ` of some point of `T ⊆ K`, and any two
distinct points of `T` have distance `≥ δ`. -/
public theorem exists_maximal_separated_net_of_isCompact
    {K : Set E2} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset E2,
      (∀ p ∈ T, p ∈ K) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist p q) ∧
      (∀ x ∈ K, ∃ p ∈ T, dist x p < δ) := by
  classical
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_ball (0 : E2)
  let R_pos : ℝ := max R_K 1
  have hR_pos : 0 < R_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_ball : K ⊆ Metric.ball (0 : E2) R_pos :=
    hR_K.trans (Metric.ball_subset_ball (le_max_left _ _))
  let M_cap : ℕ := Nat.ceil ((2 * R_pos / δ + 1) ^ 2)
  let P : ℕ → Prop := fun n ↦
    ∃ T : Finset E2, T.card = n ∧ (∀ p ∈ T, p ∈ K) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist p q)
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  have hP_bdd : ∀ n, P n → n ≤ M_cap := by
    rintro n ⟨T, rfl, hTK, hTsep⟩
    have hle := card_separated_net_in_ball_le (0 : E2) hR_pos hδ T
      (fun p hp ↦ hK_ball (hTK p hp)) hTsep
    have hle_cap : (T.card : ℝ) ≤ (M_cap : ℝ) := hle.trans (Nat.le_ceil _)
    exact_mod_cast hle_cap
  let S_cards : Finset ℕ := (Finset.range (M_cap + 1)).filter P
  have hS_ne : S_cards.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), hP0⟩⟩
  let n_max : ℕ := S_cards.max' hS_ne
  have hn_mem : P n_max := (Finset.mem_filter.mp (Finset.max'_mem S_cards hS_ne)).2
  obtain ⟨T, hT_card, hTK, hTsep⟩ := hn_mem
  refine ⟨T, hTK, hTsep, fun x hx ↦ ?_⟩
  by_contra hfar
  push Not at hfar
  have hx_not_T : x ∉ T := fun hxT ↦ by
    have := hfar x hxT
    simp only [dist_self] at this
    linarith
  let T' : Finset E2 := insert x T
  have hT'_card : T'.card = n_max + 1 := by
    rw [Finset.card_insert_of_notMem hx_not_T, hT_card]
  have hT'_K : ∀ p ∈ T', p ∈ K := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hpT
    · exact hx
    · exact hTK p hpT
  have hT'_sep : ∀ p ∈ T', ∀ q ∈ T', p ≠ q → δ ≤ dist p q := by
    intro p hp q hq hne
    rcases Finset.mem_insert.mp hp with rfl | hpT
    · rcases Finset.mem_insert.mp hq with rfl | hqT
      · exact (hne rfl).elim
      · exact hfar q hqT
    · rcases Finset.mem_insert.mp hq with rfl | hqT
      · rw [dist_comm]; exact hfar p hpT
      · exact hTsep p hpT q hqT hne
  have hP_succ : P (n_max + 1) := ⟨T', hT'_card, hT'_K, hT'_sep⟩
  have hle_cap : n_max + 1 ≤ M_cap := hP_bdd (n_max + 1) hP_succ
  have hmem_S : n_max + 1 ∈ S_cards :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_cap), hP_succ⟩
  have hle_max : n_max + 1 ≤ n_max := Finset.le_max' S_cards (n_max + 1) hmem_S
  omega

open Classical in
/-- **Local-window seam budget from separated chart patches**:
suppose `n_pat` patches have `(r / 4)`-separated centers `c_pat α : E2` in a chart,
and each patch `α` contributes a finite list of bad closed balls `B_pat α : List (E2 × ℝ)`
contained in `Metric.ball (c_pat α) (12 * r)` with radii summing to `≤ 2 * (r / 10 ^ 10)`.
Then for EVERY window `Metric.ball w (4 * r)` in `E2`, at most `28224` patches have any bad ball
meeting `Metric.ball w (4 * r)`, and the sum of radii of ALL bad balls meeting `Metric.ball w (4 * r)`
is strictly less than `(4 * r) / 1000`! -/
public theorem local_window_seam_budget_of_separated_patches
    {r : ℝ} (hr : 0 < r)
    {n_pat : ℕ}
    (c_pat : Fin n_pat → E2)
    (hsep : ∀ α β : Fin n_pat, α ≠ β → r / 4 ≤ dist (c_pat α) (c_pat β))
    (B_pat : Fin n_pat → List (E2 × ℝ))
    (hB_in : ∀ α, ∀ b ∈ B_pat α, Metric.closedBall b.1 b.2 ⊆ Metric.ball (c_pat α) (12 * r))
    (hB_sum : ∀ α, ((B_pat α).map Prod.snd).sum ≤ 2 * (r / 10 ^ 10))
    (w : E2) :
    let R_win : ℝ := 4 * r
    let active : Finset (Fin n_pat) := Finset.univ.filter fun α ↦
      ∃ b ∈ B_pat α, (Metric.closedBall b.1 b.2 ∩ Metric.ball w R_win).Nonempty
    active.card ≤ 28224 ∧
    (∑ α ∈ active, ((B_pat α).map Prod.snd).sum) < R_win / 1000 := by
  intro R_win active
  have hc_inj : Injective c_pat := by
    intro α β heq
    by_contra hne
    have h := hsep α β hne
    rw [heq, dist_self] at h
    linarith
  let T : Finset E2 := active.image c_pat
  have hT_card : T.card = active.card := Finset.card_image_of_injective active hc_inj
  have hT_ball : ∀ p ∈ T, p ∈ Metric.ball w (16 * r) := by
    intro p hp
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, ⟨z, hzb, hzw⟩⟩ := (Finset.mem_filter.mp hα).2
    have hzc : dist z (c_pat α) < 12 * r := Metric.mem_ball.mp (hB_in α b hb hzb)
    have hzw' : dist z w < 4 * r := Metric.mem_ball.mp hzw
    rw [Metric.mem_ball]
    have htri := dist_triangle (c_pat α) z w
    rw [dist_comm (c_pat α) z] at htri
    linarith
  have hT_sep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → r / 4 ≤ dist p q := by
    intro p hp q hq hne
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hq
    exact hsep α β (fun h ↦ hne (congrArg c_pat h))
  have hpack := card_separated_net_in_ball_le w (by positivity : 0 < 16 * r)
    (by positivity : 0 < r / 4) T hT_ball hT_sep
  have hpack_num : (2 * (16 * r) / (r / 4) + 1) ^ 2 = (129 : ℝ) ^ 2 := by
    have hrne : r ≠ 0 := hr.ne'
    field_simp [hrne]
    ring
  rw [hT_card, hpack_num] at hpack
  have hcard_le : active.card ≤ 28224 := by
    have h1 : (active.card : ℝ) ≤ (28224 : ℝ) := hpack.trans (by norm_num)
    exact_mod_cast h1
  refine ⟨hcard_le, ?_⟩
  calc ∑ α ∈ active, ((B_pat α).map Prod.snd).sum
      ≤ ∑ _α ∈ active, (2 * (r / 10 ^ 10)) := Finset.sum_le_sum fun α _ ↦ hB_sum α
    _ = (active.card : ℝ) * (2 * (r / 10 ^ 10)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (28224 : ℝ) * (2 * (r / 10 ^ 10)) := by
        have hc : (active.card : ℝ) ≤ 28224 := by exact_mod_cast hcard_le
        gcongr
    _ < R_win / 1000 := by dsimp [R_win]; linarith

open Classical in
omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
/-- **Glued smooth normal-lift with local-window seam budget (B1+B2 interface)**:
given a compact neighborhood `K_cl = closure W_pre` covered by a finite separated family of patches
`(W_pat α, i_pat α, r_pat α)` with per-patch local normal lifts `Φ_pat α` on `W_pat α \ B_set α`
whose chart-coordinate bad closed balls `B_pat α` have radius sum `≤ 2 * (r / 10 ^ 10)` inside
`Metric.ball (c_pat α) (12 * r)`, produces on the seam-free open set
`V_open := W_pre \ ⋃ α, B_set α ⊆ K_cl`:
1. A glued smooth map `Φ : D.atlas.manifold → M` with `ContMDiffOn IP IP ∞ Φ V_open`,
2. Global injectivity `InjOn Φ V_open`,
3. Local `OpenPartialHomeomorph`s `e_y` at every `y ∈ V_open` with `e_y.source ⊆ V_open` and `EqOn e_y Φ e_y.source`,
4. And the **local window budget**: in every chart window `Metric.ball w (4 * r)` (`R_win = 4 * r`),
   at most `28224` patches contribute bad balls meeting the window, with total radius `< R_win / 1000`. -/
public theorem exists_glued_normal_lift_with_local_window_budget
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {W_pre : Set D.atlas.manifold} (hW_pre_open : IsOpen W_pre)
    {r : ℝ} (hr : 0 < r)
    {n_pat : ℕ}
    (W_pat : Fin n_pat → Set D.atlas.manifold)
    (hW_open : ∀ α, IsOpen (W_pat α))
    (hW_cov : closure W_pre ⊆ ⋃ α, W_pat α)
    (B_set : Fin n_pat → Set D.atlas.manifold)
    (hB_closed : ∀ α, IsClosed (B_set α))
    (c_pat : Fin n_pat → E2)
    (hsep : ∀ α β : Fin n_pat, α ≠ β → r / 4 ≤ dist (c_pat α) (c_pat β))
    (B_pat : Fin n_pat → List (E2 × ℝ))
    (hB_in : ∀ α, ∀ b ∈ B_pat α, Metric.closedBall b.1 b.2 ⊆ Metric.ball (c_pat α) (12 * r))
    (hB_sum : ∀ α, ((B_pat α).map Prod.snd).sum ≤ 2 * (r / 10 ^ 10))
    (Φ_pat : Fin n_pat → D.atlas.manifold → M)
    (hΦ_agree : ∀ α β, ∀ y ∈ (W_pre \ ⋃ γ, B_set γ) ∩ W_pat α ∩ W_pat β,
      Φ_pat α y = Φ_pat β y)
    (hΦ_loc : ∀ α, ∀ y ∈ (W_pre \ ⋃ γ, B_set γ) ∩ W_pat α,
      ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
        y ∈ e_y.source ∧ e_y.source ⊆ (W_pre \ ⋃ γ, B_set γ) ∩ W_pat α ∧
        EqOn e_y (Φ_pat α) e_y.source ∧ ContMDiffOn IP IP ∞ e_y e_y.source)
    (hΦ_inj : ∀ Φ : D.atlas.manifold → M,
      (∀ α, ∀ y ∈ (W_pre \ ⋃ γ, B_set γ) ∩ W_pat α, Φ y = Φ_pat α y) →
        InjOn Φ (W_pre \ ⋃ γ, B_set γ)) :
    let V_open : Set D.atlas.manifold := W_pre \ ⋃ γ, B_set γ
    IsOpen V_open ∧ V_open ⊆ closure W_pre ∧
    (∃ Φ : D.atlas.manifold → M,
      ContMDiffOn IP IP ∞ Φ V_open ∧
      InjOn Φ V_open ∧
      ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
        y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source) ∧
    ∀ w : E2,
      let R_win : ℝ := 4 * r
      let active : Finset (Fin n_pat) := Finset.univ.filter fun α ↦
        ∃ b ∈ B_pat α, (Metric.closedBall b.1 b.2 ∩ Metric.ball w R_win).Nonempty
      active.card ≤ 28224 ∧
      (∑ α ∈ active, ((B_pat α).map Prod.snd).sum) < R_win / 1000 := by
  intro V_open
  have hV_open : IsOpen V_open :=
    hW_pre_open.sdiff (isClosed_iUnion_of_finite hB_closed)
  have hV_sub : V_open ⊆ closure W_pre := sdiff_subset.trans subset_closure
  obtain ⟨Φ, _, hΦ_sm, hΦ_inj', hΦ_loc'⟩ :=
    exists_glued_normal_lift_of_patch_lifts D W_pat hW_open hW_cov hV_open hV_sub
      Φ_pat hΦ_agree hΦ_loc hΦ_inj
  refine ⟨hV_open, hV_sub, ⟨Φ, hΦ_sm, hΦ_inj', hΦ_loc'⟩, fun w ↦ ?_⟩
  exact local_window_seam_budget_of_separated_patches hr c_pat hsep B_pat hB_in hB_sum w

end LocalWindowSeamInterface

end LeanGeometry.Ilmanen1995
