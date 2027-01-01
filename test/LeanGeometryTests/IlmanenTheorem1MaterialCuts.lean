module

import LeanGeometry.Ilmanen1995.Theorem1MaterialCuts
import LeanGeometry.Ilmanen1995.EmptyMaterialSurface
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenTheorem1MaterialCuts

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

variable {M : Type*} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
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
      StrictMono j ∧ (∀ n, 0 < k (j n)) ∧ Tendsto (k ∘ j) atTop (𝓝 0) ∧
      Tendsto t atTop (𝓝 (-1)) ∧ (∀ n, t n ≤ -1 ∧ T + k (j n) ^ 2 * t n ∈ Ioo 0 T) ∧
      (∀ s < 0, (ν s).Regular ∧
        VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k (j n))
          (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) ∧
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
          ∀ n, ∀ p ∈ frontier (Y n : Set M), ∃ a : OpenPartialHomeomorph M Plane,
            p ∈ a.source ∧ a p = 0 ∧ ContMDiffOn IP IP ∞ a a.source ∧
            ContMDiffOn IP IP ∞ a.symm a.target ∧
            ∀ x ∈ a.source, (x ∈ (Y n : Set M) ↔ 0 < (a x).1) ∧
              (x ∈ closure (Y n : Set M) ↔ 0 ≤ (a x).1) ∧
              (x ∈ frontier (Y n : Set M) ↔ (a x).1 = 0) := by
  exact theorem1_material_immersion_cuts F hF hImm hProper hFlow y hD hSix hfin hT k hp hz hν

/-- A dimension-one ambient space does not carry any tangent two-plane. -/
example : ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → ℝ)
    (R : ℕ → ℝ), IsEmpty X ∧ IsBranchedShrinkerParametrization (fun _ ↦ 0) ∅ f ∧
    StrictMono R ∧ Tendsto R atTop atTop := by
  let M := PEmpty.{1}
  let _ : ChartedSpace Plane M := ChartedSpace.empty Plane M
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let F : ℝ × M → ℝ := fun _ ↦ 0
  have hf : ContMDiffOn ((IR).prod IP) IR ∞ F (Ico 0 1 ×ˢ univ) :=
    fun x ↦ isEmptyElim x.2
  obtain ⟨_, _, Q, _, X, tX, cX, f, _, _, _, _, _, _, _, _, hs, _, hc, _, _,
      _, R, _, _, _, hseq, _⟩ :=
    theorem1_material_immersion_cuts (ν := fun _ ↦ 0) F hf
      (fun _ _ x ↦ isEmptyElim x) (fun _ _ ↦ continuous_of_discreteTopology.isProperMap)
      (fun _ _ x ↦ isEmptyElim x) 0 (D := 0) le_rfl
      (by
        intro z q _
        have h (w : ℝ) : (fun x ↦ F (0, x)) ⁻¹' {w} = ∅ := eq_empty_of_isEmpty _
        simp [h])
      (by rw [materialTwiceCappedGenus_of_isEmpty]; simp) zero_lt_one
      (fun n ↦ 1 / ((n : ℝ) + 1)) (by intro n; positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat (by
        intro s _
        refine ⟨inferInstance, ?_⟩
        intro g _ _
        simp [parabolicAreaFlowRescale, parabolicAreaRescale, Measure.eq_zero_of_isEmpty])
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  have hQ : Q = ∅ := by simpa using hs
  subst Q
  refine ⟨X, tX, cX, f, R, ⟨fun x ↦ ?_⟩, hc.parametrization, hseq.outer_mono, hseq.outer_tendsto⟩
  have hx : f x ∈ range f := mem_range_self _
  rw [hc.parametrization.range_eq] at hx
  simp at hx

assert_no_sorry theorem1_material_immersion_cuts

end LeanGeometryTests.IlmanenTheorem1MaterialCuts
