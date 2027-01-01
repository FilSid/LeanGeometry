module

import LeanGeometry.Ilmanen1995.PrescribedGraphExhaustion
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPrescribedGraphExhaustion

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

/-- A varying family of marked material points. No marked point lies on
a cut boundary, and the graph windows refer to these same positions. -/
private theorem avoids_marked_points (l : ℕ → ℕ) (a : ∀ n, Fin (l n) → M) :
    ∃ (σ j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E)
        (A : EmbeddedShrinkerChartAtlas E) (S : ℕ → ProperImmersedSurfaceSlice M E)
        (W : Measure (SurfaceVarifoldPoint E)) (Λ : Measure E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ parabolicMaterialPosition y T (k (σ (j n))) F (t (j n), x)
      StrictMono σ ∧ StrictMono j ∧ (∀ n, (S n).position = H n) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ K₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
        HasSelectedGraphWindows S W Λ (ν (-1)) Q θ f A D s K₀ ε₀ ∧
      ∃ cap R r K, IsExcisedMaterialSequence Q cap H f R r K ∧
        ∀ n i, a (j n) i ∈ (K n).carrier → a (j n) i ∉ (K n).ambientBoundary := by
  obtain ⟨s, hs, K₀, hK₀, ε₀, hε₀, σ, t, Q, θ, X, tX, cX, f, S, W, Λ, M₀, _, _, _, _,
    _, _, _, _, u, L, hσ, _, _, _, hpos, _, _, _, _, W', b, _, _, happ⟩ :=
    theorem1_exhaustion_with_prescribed_disks F hF hImm hProper hFlow y hD hSix hfin hT k hp hz hν
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨j, hj, _, _, _, _, _, _, _, _, cap, R, r, K, _, hseq, _, Y, V, e, m, he, _,
      hwin, hproj, _⟩ := happ (fun n i ↦ {a n i})
    (Eventually.of_forall fun n i ↦ ⟨isPreconnected_singleton, by simp⟩)
    (by simp)
  refine ⟨σ, j, t, Q, θ, X, tX, cX, f, L.atlas, S ∘ j, W, Λ, hσ, hj, fun n ↦ hpos (j n),
    s, hs, K₀, hK₀, ε₀, hε₀, hwin, cap, R, r, K, hseq, ?_⟩
  intro n i hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hrest⟩ := hproj n
  obtain ⟨V₀, U₀, g, d, hB, hY, H, K₁, hV, hc, hc₁, h1, hrel, h0, hm, hend, hcut,
    he₀, hx₀, ht₀, hd, ⟨hfirst, _⟩, _⟩ := hrest
  rw [hseq.carrier n] at hx
  have hmem := hfirst.avoids_boundary i ⟨a (j n) i, rfl, hx⟩ rfl
  have hmem₀ : a (j n) i ∈ (K n).carrier \ (K n).ambientBoundary := by
    rw [hseq.open_part n]
    exact hmem
  exact hmem₀.2

assert_no_sorry HasPrescribedProjectedCut.mono_adjustment
assert_no_sorry UnconditionalShrinkerAtlasData.exists_prescribed_projected_cuts_below
assert_no_sorry theorem1_exhaustion_with_prescribed_disks
assert_no_sorry avoids_marked_points

end LeanGeometryTests.IlmanenPrescribedGraphExhaustion
