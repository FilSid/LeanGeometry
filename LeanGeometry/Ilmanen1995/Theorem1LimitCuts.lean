module

public import LeanGeometry.Ilmanen1995.Theorem1Parametrization
public import LeanGeometry.Ilmanen1995.AtlasEndComparison
public import LeanGeometry.Ilmanen1995.AtlasMaterialCuts
import LeanGeometry.Ilmanen1995.SecondCountableManifoldShrink
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The prescribed weak limit and the two excisions of its parametrizing surface

Ilmanen (1995), §4, Theorem 1, pp. 20–21 and 24–27. The concentration
bound, normalized multiplicity, shrinker equation, genus comparison and
end stretching use the same limit, set of exceptional points and filling.
The radii give transverse cuts of the material surface as well. The smooth
comparison from those material cuts to the limit cuts remains separate.
-/

namespace LeanGeometry.Ilmanen1995

open Function Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- A diffeomorphism between open subsets, with their induced smooth structures. -/
@[expose] public def OpenPartsDiffeomorphic {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N]
    (V : Set M) (U : Set N) : Prop :=
  ∃ (hV : IsOpen V) (hU : IsOpen U),
    letI : ChartedSpace Plane ↥V := Opens.instChartedSpace (s := ⟨V, hV⟩)
    letI : ChartedSpace Plane ↥U := Opens.instChartedSpace (s := ⟨U, hU⟩)
    Nonempty (Diffeomorph IP IP ↥V ↥U ∞)

variable {N L : Type*} [TopologicalSpace N] [ChartedSpace Plane N]
    [TopologicalSpace L] [ChartedSpace Plane L]

public theorem OpenPartsDiffeomorphic.symm {V : Set M} {U : Set N}
    (h : OpenPartsDiffeomorphic V U) : OpenPartsDiffeomorphic U V := by
  obtain ⟨hV, hU, ⟨e⟩⟩ := h
  let _ : ChartedSpace Plane ↥V := Opens.instChartedSpace (s := ⟨V, hV⟩)
  let _ : ChartedSpace Plane ↥U := Opens.instChartedSpace (s := ⟨U, hU⟩)
  exact ⟨hU, hV, ⟨e.symm⟩⟩

public theorem OpenPartsDiffeomorphic.trans {V : Set M} {U : Set N} {Z : Set L}
    (h : OpenPartsDiffeomorphic V U) (g : OpenPartsDiffeomorphic U Z) :
    OpenPartsDiffeomorphic V Z := by
  obtain ⟨hV, hU, ⟨e⟩⟩ := h
  obtain ⟨_, hZ, ⟨d⟩⟩ := g
  let _ : ChartedSpace Plane ↥V := Opens.instChartedSpace (s := ⟨V, hV⟩)
  let _ : ChartedSpace Plane ↥U := Opens.instChartedSpace (s := ⟨U, hU⟩)
  let _ : ChartedSpace Plane ↥Z := Opens.instChartedSpace (s := ⟨Z, hZ⟩)
  exact ⟨hV, hZ, ⟨e.trans d⟩⟩

universe uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {Q : Set E} {ν : ℝ → Measure E} {G : ℕ} {θ : E → ℝ}

/-- The data on the filled surface and the matching radii on a sequence
of material maps. Only the two open sets in the filled surface are compared. -/
public structure HasBranchedLimitCuts {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ν : ℝ → Measure E) (Q : Set E) (θ : E → ℝ) (G : ℕ)
    (H : ℕ → M → E) (f : X → E) : Prop where
  parametrization : IsBranchedShrinkerParametrization ν Q f
  genus :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞)
  multiplicity : ∀ z ∈ (ν (-1)).support \ Q, (Nat.card (f ⁻¹' {z}) : ℝ) = θ z
  cuts :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
      ∀ {Z : Set E} {a b δ s : ℝ} {ρ : E → ℝ}, ExcisedSliceBuffer Q cap Z a b δ →
        s ∈ Ioo a b → (∀ q ∈ Q, ρ q ∈ Ioo (δ / 2) δ) →
        OpenPartsDiffeomorphic (f ⁻¹' (ball 0 s \ ⋃ q ∈ Q, closedBall q (ρ q)))
          (f ⁻¹' (ball 0 s \ Q))

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace M]
    [BorelSpace M] [Nonempty M] [FiniteDimensional ℝ E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E} {d D : ℝ}

/-- Theorem 1(i), (ii), genus and the limit-side comparison of (iii) for
the given blowup. The material manifold can lie in any universe. -/
public theorem HasIntegralGaussianBlowup.exists_branched_limit_cuts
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
        HasBranchedLimitCuts ν Q θ G (fun n ↦ (S (j n)).position) f := by
  have hD : 0 ≤ D := hd.1.trans hd.2
  have hC : 0 ≤ gaussianBallGrowthConstant * D := by
    unfold gaussianBallGrowthConstant
    positivity
  let _ : W.Regular := h.2.1
  obtain ⟨M₀, t₀, hT₂, hSC, c₀, hM₀, m₀, hB₀, hn₀, e, _, _⟩ :=
    exists_type0_smooth_surface_equiv M
  have hsel₀ := HasGaussianBlowupSelection.pullback e hsel h.2.2.2.1 hC
  have hG₀ := materialTwiceCappedGenus_le_of_diffeomorph_univ e hG
  obtain ⟨Q, hQ, L, _, _⟩ := h.exists_atlas_with_nested_cuts hsel₀ hd.2
  have hε := branchedConcentrationThreshold_pos D
  obtain ⟨Q', hQ', _⟩ := hsel.2.2.2.2 _ hε
  have heq : Q' = Q := hQ'.1.trans hQ.1.symm
  subst Q'
  refine ⟨L.diag, Q, L.strictMono_diag, hQ'.comp_strictMono L.strictMono_diag,
    fun R hR ↦ hQ'.ncard_ball_le_branchedConcentrationCountConstant hC
      (by rw [max_eq_left hD]) hR, ?_⟩
  let _ : ChartedSpace ℂ L.atlas.manifold := atlasChartedSpaceComplex L.atlas
  have hplane : chartedSpacePlaneOfComplex L.atlas.manifold =
      (inferInstance : ChartedSpace Plane L.atlas.manifold) :=
    chartedSpacePlaneOfComplex_chartedSpaceComplexOfPlane _ _
  obtain ⟨X, tX, cX, f, hf, hg, hmult, hbridge⟩ :=
    exists_branchedShrinkerParametrization_of_atlas h hsel₀ hQ hε L hG₀
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  have _ : IsManifold IP ∞ X := hf.isManifold_plane
  have _ : SecondCountableTopology X := hf.secondCountable
  refine ⟨X, tX, cX, f, hf, hg, hmult, ?_⟩
  obtain ⟨cap, hcap, hcomp⟩ := L.exists_end_comparison h hsel₀ hQ
  obtain ⟨R, r, K, hseq⟩ := exists_excisedMaterialSequence (F := fun n ↦ (S (L.diag n)).position)
    (fun R hR ↦ (hQ'.2.2.2.2.2.1 R hR).1) hQ'.2.2.2.1 hcap
    (fun n ↦ (hsel.1.2.2.2.1 (L.diag n)).2.2.2.2.1)
    (fun n ↦ (S (L.diag n)).proper) hf.smooth_plane
  refine ⟨cap, R, r, K, hcap, hseq, ?_⟩
  intro Z a b δ s ρ H hs hρ
  have hbridge' (U : Set E) (ho : IsOpen U) (hu : U ⊆ Qᶜ) :
      OpenPartsDiffeomorphic (L.atlas.immersion ⁻¹' U) (f ⁻¹' U) := by
    have hb := hbridge U ho hu
    rw [hplane] at hb
    exact hb
  have hδ := H.width_pos
  have hv : IsOpen (ball (0 : E) s \ ⋃ q ∈ Q, closedBall q (ρ q)) := by
    rw [H.sdiff_biUnion (ball_subset_closedBall.trans (closedBall_subset_closedBall hs.2.le))
      (fun q hq ↦ closedBall_subset_closedBall (by linarith [(hρ q hq).2]))]
    exact isOpen_ball.sdiff (H.finite.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
  have hsub : (ball (0 : E) s \ ⋃ q ∈ Q, closedBall q (ρ q)) ⊆ Qᶜ := by
    intro q hq hqQ
    exact hq.2 (mem_iUnion₂.mpr ⟨q, hqQ, mem_closedBall_self
      ((half_pos hδ).trans (hρ q hqQ).1).le⟩)
  refine (hbridge' _ hv hsub).symm.trans (OpenPartsDiffeomorphic.trans ?_
    (hbridge' _ (isOpen_ball.sdiff hQ'.2.2.2.1) (fun _ hx ↦ hx.2)))
  obtain ⟨V, U, hV, hU, g, _⟩ := hcomp H hs hρ
  rw [← hV, ← hU]
  exact ⟨V.isOpen, U.isOpen, ⟨g⟩⟩

end LeanGeometry.Ilmanen1995
