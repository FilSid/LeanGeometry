module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker
import Mathlib.Util.AssertNoSorry

/-! # One prescribed zoom, one filling and the full fibers on late material interiors -/

namespace LeanGeometryTests.IlmanenTheorem1Exhaustion

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

variable {M : Type*} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ z : E, ∀ q > 0,
      (∫⁻ w in ball z q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hfin : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) (hT : 0 < T)
    (k : ℕ → ℝ) (hp : ∀ n, 0 < k n) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s))

include hImm hProper hFlow hD hSix hfin hT hp hz hν

example :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G H f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
        ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
          (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
          IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i ∧
          ∀ n, ∀ p ∈ frontier (Y n : Set M), ∃ a : OpenPartialHomeomorph M Plane,
            p ∈ a.source ∧ a p = 0 ∧ ContMDiffOn IP IP ∞ a a.source ∧
            ContMDiffOn IP IP ∞ a.symm a.target ∧
            ∀ x ∈ a.source, (x ∈ (Y n : Set M) ↔ 0 < (a x).1) ∧
              (x ∈ closure (Y n : Set M) ↔ 0 ≤ (a x).1) ∧
              (x ∈ frontier (Y n : Set M) ↔ (a x).1 = 0) :=
  theorem1_material_immersion_exhaustion F hF hImm hProper hFlow y hD hSix hfin hT k hp hz hν

-- Every compact subset off Q has all its sheets identified at all later stages.
example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (Y : ℕ → Opens M)
      (u : ∀ n, Y n → E) (i : ∀ n m, n ≤ m → Y n → Y m),
      StrictMono j ∧ Tendsto t atTop (𝓝 (-1)) ∧ IsDiscrete Q ∧
      (∀ n, ContMDiff IP 𝓘(ℝ, E) ∞ (u n) ∧ ∀ p, Injective (mfderiv IP 𝓘(ℝ, E) (u n) p)) ∧
      (∀ n m h, IsOpenEmbedding (i n m h) ∧ ContMDiff IP IP ∞ (i n m h)) ∧
      (∀ n m h, u m ∘ i n m h = u n) ∧
      ∀ B : Set E, IsCompact B → B ⊆ Qᶜ → ∀ᶠ n in atTop, ∀ m h,
        BijOn (i n m h) (u n ⁻¹' B) (u m ⁻¹' B) := by
  obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, _, hd, _, _, _, _, _, _, _, _, _, _, _,
      Y, V, e, i, h, _⟩ :=
    theorem1_material_immersion_exhaustion F hF hImm hProper hFlow y hD hSix hfin hT k hp hz hν
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  exact ⟨j, t, Q, Y, fun n p ↦ f (e n p).val, i, hj, hf.time_tendsto, hd, h.immersion,
    h.embedding, fun n m hnm ↦ funext fun p ↦ congrArg f (h.compatible n m hnm p), h.stable⟩

example :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G H f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
        (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
          ∀ ρ ∈ Ioc 0 (r n q), HasAnnularMassAt (ν (-1)) f q ρ) ∧
        ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
          (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
          IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i ∧
          (∃ (A : EmbeddedShrinkerChartAtlas E) (W : Opens X)
              (b : Diffeomorph IP IP A.manifold W ∞),
            (W : Set X) = f ⁻¹' Qᶜ ∧ (∀ z, f (b z).val = A.immersion z) ∧
            ∀ n, let C := closedBall (0 : E) (R n) \ ⋃ q ∈ Q, ball q (r n q)
              let O := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
              HasProjectedCut A (H n) C O ∧
              IsProjectedRestriction A (H n) C O (fun z ↦ (b z).val) (Y n)
                (fun x ↦ (e n x).val)) ∧
          ∀ n, ∀ p ∈ frontier (Y n : Set M), ∃ a : OpenPartialHomeomorph M Plane,
            p ∈ a.source ∧ a p = 0 ∧ ContMDiffOn IP IP ∞ a a.source ∧
            ContMDiffOn IP IP ∞ a.symm a.target ∧
            ∀ x ∈ a.source, (x ∈ (Y n : Set M) ↔ 0 < (a x).1) ∧
              (x ∈ closure (Y n : Set M) ↔ 0 ≤ (a x).1) ∧
              (x ∈ frontier (Y n : Set M) ↔ (a x).1 = 0) :=
  theorem1_material_immersion_exhaustion_with_projections F hF hImm hProper hFlow y hD hSix hfin hT k hp hz hν

/- Each material point has a prescribed limiting position. One may
vary the material points with the *earlier* index, uniformly in that index. -/
example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Y : ℕ → Opens M)
        (i : ∀ n m, n ≤ m → Y n → Y m) (u : ∀ n, Y n → E),
      let H := fun m x ↦ (k (j m))⁻¹ • (F (T + k (j m) ^ 2 * t m, x) - y)
      StrictMono j ∧ Tendsto t atTop (𝓝 (-1)) ∧
      (∀ n, ∀ x : Y n, ∀ m (h : n ≤ m), u m (i n m h x) = u n x) ∧
      ∀ (a : ℕ → ℕ) (ha : ∀ m, a m ≤ m) (x : ∀ m, Y (a m)),
        Tendsto (fun m ↦ dist (H m (i (a m) m (ha m) (x m)).val) (u (a m) (x m)))
          atTop (𝓝 0) := by
  obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hflow, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, Y, V, e, i, he, _, _, hlim, _⟩ :=
    theorem1_material_immersion_exhaustion_with_small_projections F hF hImm hProper hFlow y
      hD hSix hfin hT k hp hz hν
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  refine ⟨j, t, Y, i, fun n x ↦ f (e n x).val, hj, hflow.time_tendsto,
    fun n x m h ↦ congrArg f (he.compatible n m h x), ?_⟩
  intro a ha x
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hlim ε hε] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hm (a m) (ha m) (x m)

-- Use the actual hole at the given index and the very same f that counts ν.
example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E)
      (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E)
      (R : ℕ → ℝ) (r : ℕ → E → ℝ),
      StrictMono j ∧ Tendsto t atTop (𝓝 (-1)) ∧ IsBranchedShrinkerParametrization ν Q f ∧
      Tendsto R atTop atTop ∧ (∀ q ∈ Q, Tendsto (fun n ↦ r n q) atTop (𝓝 0)) ∧
      ∀ n, ∀ q ∈ Q ∩ ball 0 (R n), HasAnnularMassAt (ν (-1)) f q (r n q) := by
  obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hflow, _, _, _, _, hc, _, _,
      cap, R, r, K, _, hseq, hends, _⟩ :=
    theorem1_material_immersion_exhaustion_with_ends F hF hImm hProper hFlow y hD hSix hfin hT k hp hz hν
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  refine ⟨j, t, Q, X, tX, cX, f, R, r, hj, hflow.time_tendsto, hc.parametrization,
    hseq.outer_tendsto, fun q hq ↦ (hseq.inner q hq).2.2, ?_⟩
  intro n q hq
  have hr := (hseq.inner q hq.1).1 n
  exact hends n q hq.1 ⟨q, mem_closedBall_self hr.le, ball_subset_closedBall hq.2⟩ _ ⟨hr, le_rfl⟩

assert_no_sorry theorem1_material_immersion_exhaustion_with_small_projections
assert_no_sorry theorem1_material_immersion_exhaustion_with_projections
assert_no_sorry theorem1_material_immersion_exhaustion_with_ends
assert_no_sorry theorem1_material_immersion_exhaustion

end LeanGeometryTests.IlmanenTheorem1Exhaustion
