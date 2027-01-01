module

import LeanGeometry
import Mathlib.Util.AssertNoSorry

/-! # The root exposes the joint comparison, including physical rescalings -/

namespace LeanGeometryTests.IlmanenRootCompat

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

universe uE

variable {M : Type*} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T D : ℝ} {G : ℕ}
    {k t : ℕ → ℝ} {ν : ℝ → Measure E}

example {m : ℝ → Measure E} {W : Measure (SurfaceVarifoldPoint E)}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E} {d : ℝ}
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ
      (gaussianBallGrowthConstant * D)
      (fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * (gaussianBallGrowthConstant * D)) +
        (18 * (gaussianBallGrowthConstant * D)) * R ^ 2))
    (hd : d ∈ Icc 0 D) (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    ∃ (j : ℕ → ℕ) (Q : Set E), StrictMono j ∧
      HasCurvatureConcentrationSet (S ∘ j) Λ (ν (-1)).support Q (branchedConcentrationThreshold D)
        (fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * (gaussianBallGrowthConstant * D)) +
          (18 * (gaussianBallGrowthConstant * D)) * R ^ 2) ∧
      (∀ R > 0, ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      ∃ (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
        HasBranchedShrinkerCuts ν Q θ G (fun n ↦ (S (j n)).position) f :=
  theorem1_blowup_branched_shrinker h hsel hd hG

-- Read the two preimages as open submanifolds, without using the
-- OpenPartsDiffeomorphic abbreviation as the desired conclusion.
example (h : HasBranchedShrinkerFlow F μ y T D G k t ν) :
    ∃ (Q : Set E) (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      ∃ (R : ℕ → ℝ) (r : ℕ → E → ℝ), Tendsto R atTop atTop ∧
        (∀ q ∈ Q, Tendsto (fun n ↦ r n q) atTop (𝓝 0)) ∧
        ∀ n, ∃ (V : Opens X) (U : Opens M),
          (V : Set X) = f ⁻¹' (ball 0 (R n) \ Q) ∧
          (U : Set M) = (fun x ↦ (k n)⁻¹ • (F (T + k n ^ 2 * t n, x) - y)) ⁻¹'
            (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) ∧
          Nonempty (Diffeomorph IP IP V U ∞) := by
  obtain ⟨Q, _, X, tX, cX, f, _, _, _, _, hf, _⟩ := h.cuts
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨_, R, r, K, _, hseq, hcmp⟩ := hf.cuts
  refine ⟨Q, X, tX, cX, f, R, r, hseq.outer_tendsto, fun q hq ↦ (hseq.inner q hq).2.2, ?_⟩
  intro n
  have hd := hcmp n
  rw [hseq.open_part] at hd
  obtain ⟨hV, hU, e⟩ := hd
  exact ⟨⟨_, hV⟩, ⟨_, hU⟩, rfl, rfl, e⟩

example {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Q : Set E} {θ : E → ℝ} {H : ℕ → M → E} {f : X → E}
    (h : HasMatchedMaterialCuts Q H f) (hc : HasBranchedShrinkerCuts ν Q θ G H f) :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
      ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
        (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
        IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i :=
  h.exists_material_immersion_exhaustion hc

-- The annular mass and the immersion tower use the very same radii.
example {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Q : Set E} {θ : E → ℝ} {H : ℕ → M → E} {f : X → E}
    (h : HasAnnularMaterialCuts ν Q H f) (hc : HasBranchedShrinkerCuts ν Q θ G H f) :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    ∃ R r K, ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
        (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
      IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i ∧
      ∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
        HasAnnularMassAt (ν (-1)) f q (r n q) := by
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨cap, R, r, K, _, hseq, hends, hcomp⟩ := h
  obtain ⟨Y, V, e, i, he⟩ := hseq.exists_material_immersion_exhaustion hc hcomp
  exact ⟨R, r, K, Y, V, e, i, he,
    fun n q hq ha ↦ hends n q hq ha _ ⟨(hseq.inner q hq).1 n, le_rfl⟩⟩

assert_no_sorry theorem1_material_immersion_exhaustion_with_ends
assert_no_sorry theorem1_material_immersion_exhaustion
assert_no_sorry UnconditionalShrinkerAtlasData.exists_annular_ends_with_mass
assert_no_sorry theorem4_integral_curvature_via_local_estimate
assert_no_sorry theorem1_blowup_branched_shrinker
assert_no_sorry theorem1_convergent_zoom_branched_shrinker
assert_no_sorry theorem1_prescribed_weak_blowup_branched_shrinker
assert_no_sorry theorem1_slicewise_proper_flow_branched_shrinker

end LeanGeometryTests.IlmanenRootCompat
