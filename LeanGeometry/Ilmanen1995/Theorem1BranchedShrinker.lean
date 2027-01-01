module

public import LeanGeometry.Ilmanen1995.ExcisedSliceDiffeomorphism
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
public import LeanGeometry.Ilmanen1995.SelectedAtlas
import LeanGeometry.Ilmanen1995.BlowupAtlasDiagonalization
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! # Theorem 1 of Ilmanen (1995) for surfaces moving by mean curvature

See pp. 3–4 and the precise statement on pp. 20–21, with proof on pp. 21–27.
One conformal parametrization realizes the regular multiplicities and the
genus bound. Its punctured preimages agree up to diffeomorphism with whole
material cuts on a single strict subsequence. We use normalized two-dimensional
area density and rescaled times tending to `-1`. The genus bound `G` is in
twice-capped units. Branch values are contained in the concentration set.

The supplied limit is retained both for convergent scales and for a weak
blowup given without a preferred sequence. The last theorem also constructs
a limit on a subsequence of arbitrary positive scales tending to zero.
-/

namespace LeanGeometry.Ilmanen1995

open Function Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

universe uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {Q : Set E} {ν : ℝ → Measure E} {G : ℕ} {θ : E → ℝ}

/-- The conclusions concerning the same filling and the same material maps.
Each open part is equipped with the induced smooth structure. -/
public structure HasBranchedShrinkerCuts {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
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
      ∀ n, OpenPartsDiffeomorphic (f ⁻¹' (ball 0 (R n) \ Q))
        ((K n).carrier \ (K n).ambientBoundary)

/-- The positive holes are the same on the two parameter surfaces.
The second comparison then replaces precisely those holes by punctures
on the filled limit. This retains the intermediate domains of p. 25. -/
@[expose] public def HasMatchedMaterialCuts {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Q : Set E) (H : ℕ → M → E) (f : X → E) : Prop :=
  letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
    ∀ n, let U := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
      OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' U) ∧
      OpenPartsDiffeomorphic (f ⁻¹' U) (f ⁻¹' (ball 0 (R n) \ Q))

/-- The same radii also cut out actual annuli on the filled surface, with
their individual measures. We require this only for holes meeting the
outer ball, as in Step 4 of the proof on p. 25. -/
@[expose] public def HasAnnularMaterialCuts [BorelSpace E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ν : ℝ → Measure E) (Q : Set E) (H : ℕ → M → E) (f : X → E) : Prop :=
  letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
    (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
      ∀ ρ ∈ Ioc 0 (r n q), HasAnnularMassAt (ν (-1)) f q ρ) ∧
    ∀ n, let U := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
      OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' U) ∧
      OpenPartsDiffeomorphic (f ⁻¹' U) (f ⁻¹' (ball 0 (R n) \ Q))

/-- A single identification of the regular atlas with the complement of
the exceptional fibers of the filling transports every projected cut. -/
@[expose] public def HasProjectedMaterialCutsWith [BorelSpace E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (P : EmbeddedShrinkerChartAtlas E → (M → E) → Set E → Set E → ℝ → Prop)
    (ν : ℝ → Measure E) (Q : Set E) (H : ℕ → M → E) (f : X → E) : Prop :=
  letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
    (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
      ∀ ρ ∈ Ioc 0 (r n q), HasAnnularMassAt (ν (-1)) f q ρ) ∧
    (∃ (A : EmbeddedShrinkerChartAtlas E) (V : Opens X) (i : Diffeomorph IP IP A.manifold V ∞),
      (V : Set X) = f ⁻¹' Qᶜ ∧ (∀ y, f (i y).val = A.immersion y) ∧
      ∀ n, P A (H n)
        (closedBall 0 (R n) \ ⋃ q ∈ Q, ball q (r n q))
        (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) (1 / R n)) ∧
    ∀ n, let U := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
      OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' U) ∧
      OpenPartsDiffeomorphic (f ⁻¹' U) (f ⁻¹' (ball 0 (R n) \ Q))

/-- Keep both projection homotopies without prescribing a bound on their tracks. -/
@[expose] public def HasProjectedMaterialCuts [BorelSpace E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ν : ℝ → Measure E) (Q : Set E) (H : ℕ → M → E) (f : X → E) : Prop :=
  HasProjectedMaterialCutsWith (fun A Y C O _ ↦ HasProjectedCut A Y C O) ν Q H f

/-- Bound the position error and second track diameters by the reciprocal outer radius. -/
@[expose] public def HasSmallProjectedMaterialCuts [BorelSpace E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ν : ℝ → Measure E) (Q : Set E) (H : ℕ → M → E) (f : X → E) : Prop :=
  HasProjectedMaterialCutsWith HasSmallProjectedCut ν Q H f

/-- Forget the track bounds on the same cuts. -/
public theorem HasSmallProjectedMaterialCuts.projected
    [BorelSpace E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {H : ℕ → M → E} {f : X → E}
    (h : HasSmallProjectedMaterialCuts ν Q H f) : HasProjectedMaterialCuts ν Q H f := by
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨cap, R, r, K, hcap, hseq, hends, ⟨A, V, i, hV, hi, hp⟩, hc⟩ := h
  exact ⟨cap, R, r, K, hcap, hseq, hends, ⟨A, V, i, hV, hi, fun n ↦ (hp n).projected⟩, hc⟩

section Selection

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace M]
    [BorelSpace M] [Nonempty M] [FiniteDimensional ℝ E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E} {d D : ℝ}

/-- Theorem 1(i)–(iii) for a selected sequence realizing the given integral
blowup. The compact cuts are on the original parameter manifold. -/
private theorem exists_matched_blowup_cuts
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
        HasBranchedShrinkerCuts ν Q θ G (fun n ↦ (S (j n)).position) f ∧
        HasProjectedMaterialCutsWith (fun L H C O κ ↦
          HasSelectedAtlas (S ∘ j) W ν θ Q L ∧ HasSmallProjectedCut L H C O κ)
          ν Q (fun n ↦ (S (j n)).position) f := by
  have hD : 0 ≤ D := hd.1.trans hd.2
  have hC : 0 ≤ gaussianBallGrowthConstant * D := by
    unfold gaussianBallGrowthConstant
    positivity
  let _ : W.Regular := h.2.1
  obtain ⟨M₀, t₀, hT₂, hSC, c₀, hM₀, m₀, hB₀, hn₀, e, _, _⟩ :=
    exists_type0_smooth_surface_equiv M
  have hsel₀ := HasGaussianBlowupSelection.pullback e hsel h.2.2.2.1 hC
  have hG₀ := materialTwiceCappedGenus_le_of_diffeomorph_univ e hG
  obtain ⟨Q, hQ, L, _, hnested⟩ := h.exists_atlas_with_nested_cuts hsel₀ hd.2
  have hε := branchedConcentrationThreshold_pos D
  obtain ⟨Q', hQ', _⟩ := hsel.2.2.2.2 _ hε
  have heq : Q' = Q := hQ'.1.trans hQ.1.symm
  subst Q'
  let _ : ChartedSpace ℂ L.atlas.manifold := atlasChartedSpaceComplex L.atlas
  have hplane : chartedSpacePlaneOfComplex L.atlas.manifold =
      (inferInstance : ChartedSpace Plane L.atlas.manifold) :=
    chartedSpacePlaneOfComplex_chartedSpaceComplexOfPlane _ _
  obtain ⟨X, tX, cX, f, hf, hg, hmult, hends, hincl, hbridge⟩ :=
    exists_branchedShrinkerParametrization_with_inclusion h hsel₀ hQ hε L hG₀
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  have _ : IsManifold IP ∞ X := hf.isManifold_plane
  have _ : SecondCountableTopology X := hf.secondCountable
  have hbridge' (U : Set E) (ho : IsOpen U) (hu : U ⊆ Qᶜ) :
      OpenPartsDiffeomorphic (L.atlas.immersion ⁻¹' U) (f ⁻¹' U) := by
    have hb := hbridge U ho hu
    rw [hplane] at hb
    exact hb
  rw [hplane] at hincl
  obtain ⟨V, i, hV, hi⟩ := hincl
  choose! bound hbound hmass using hends
  obtain ⟨j, hj, cap, R, r, K, hcap, hseq, hsmall, hproj, hcomp⟩ :=
    L.exists_small_projected_cuts_below (X := fun n ↦ (S (L.diag n)).position)
    h hsel₀ hQ hd.2 ⟨hε, le_rfl⟩ hnested e (fun _ ↦ rfl)
    (fun n ↦ (hsel.1.2.2.2.1 (L.diag n)).2.2.2.2.1)
    (fun n ↦ (S (L.diag n)).proper) hf.smooth_plane hbridge' bound hbound
  have hmono := L.strictMono_diag.comp hj
  exact ⟨L.diag ∘ j, Q, hmono, hQ'.comp_strictMono hmono,
    fun R hR ↦ hQ'.ncard_ball_le_branchedConcentrationCountConstant hC
      (by rw [max_eq_left hD]) hR,
    X, tX, cX, f, ⟨hf, hg, hmult, cap, R, r, K, hcap, hseq,
      fun n ↦ ((hcomp n).1.trans (hcomp n).2).symm⟩, cap, R, r, K, hcap, hseq,
    fun n q hq ha ρ hρ ↦ hmass q hq ρ ⟨hρ.1, hρ.2.trans (hsmall n q hq ha).le⟩,
    ⟨L.atlas, V, i, hV, hi, fun n ↦ ⟨⟨M₀, t₀, hT₂, hSC, c₀, hM₀, m₀, hB₀, hn₀, e,
      L.onProjectedSequence hj, rfl, rfl⟩, hproj n⟩⟩, hcomp⟩

/-- Theorem 1(i)–(iii) for a selected sequence realizing the given integral
blowup. The compact cuts are on the original parameter manifold. -/
public theorem theorem1_blowup_branched_shrinker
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
        HasBranchedShrinkerCuts ν Q θ G (fun n ↦ (S (j n)).position) f := by
  obtain ⟨j, Q, hj, hQ, hcount, X, tX, cX, f, hf, _⟩ :=
    exists_matched_blowup_cuts h hsel hd hG
  exact ⟨j, Q, hj, hQ, hcount, X, tX, cX, f, hf⟩

end Selection

section Flow

variable [MeasurableSpace M] [FiniteDimensional ℝ E] [BorelSpace E]

/-- The common sequence of scales and times for the blowup of the flow `F` with
material area `μ`. The cuts use the original parabolic positions at those times.
The integral blowup and curvature selection use the same density and exceptional set. -/
public structure HasBranchedShrinkerFlow (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E) : Prop where
  scale_pos : ∀ n, 0 < k n
  scale_tendsto : Tendsto k atTop (𝓝 0)
  time_tendsto : Tendsto t atTop (𝓝 (-1))
  time_mem : ∀ n, t n ≤ -1 ∧ T + k n ^ 2 * t n ∈ Ioo 0 T
  limit : ∀ s < 0, (ν s).Regular ∧
    VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
      (fun u ↦ (μ u).map (fun x ↦ F (u, x))) s) atTop (ν s)
  cuts :
    let m := fun s ↦ (μ s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B := fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (Q : Set E) (θ : E → ℝ) (X : Type uE) (_ : TopologicalSpace X)
        (_ : ChartedSpace ℂ X) (f : X → E),
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G
        (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f ∧
      ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (τ : A → SurfacePlane E)
          (P : ℝ → E → SurfacePlane E) (d : ℝ) (Λ : Measure E)
          (S : ℕ → ProperImmersedSurfaceSlice M E),
        d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧ Λ.Regular ∧
        HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B ∧
        HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B

/-- The same limit, error measure and scale sequence also support the comparison
with positive holes on the limiting surface, before passage to punctures. -/
@[expose] public def HasMatchedFlowCuts (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E) : Prop :=
  let m := fun s ↦ (μ s).map (fun x ↦ F (s, x))
  let C := gaussianBallGrowthConstant * D
  let B := fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
  ∃ (Q : Set E) (θ : E → ℝ) (X : Type uE) (_ : TopologicalSpace X)
      (_ : ChartedSpace ℂ X) (f : X → E),
    IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
    (∀ R > 0, ((Q ∩ ball 0 R).ncard : ℝ) ≤
      branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
    HasBranchedShrinkerCuts ν Q θ G
      (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f ∧
    HasMatchedMaterialCuts Q (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f ∧
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (τ : A → SurfacePlane E)
        (P : ℝ → E → SurfacePlane E) (d : ℝ) (Λ : Measure E)
        (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧ Λ.Regular ∧
      HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B ∧
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B

/-- The prescribed flow, its concentration measure and one filling for
both material comparisons and the mass of every active end. -/
@[expose] public def HasAnnularFlowCuts (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E) : Prop :=
  let m := fun s ↦ (μ s).map (fun x ↦ F (s, x))
  let C := gaussianBallGrowthConstant * D
  let B := fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
  ∃ (Q : Set E) (θ : E → ℝ) (X : Type uE) (_ : TopologicalSpace X)
      (_ : ChartedSpace ℂ X) (f : X → E),
    IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
    (∀ R > 0, ((Q ∩ ball 0 R).ncard : ℝ) ≤
      branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
    HasBranchedShrinkerCuts ν Q θ G
      (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f ∧
    HasAnnularMaterialCuts ν Q (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f ∧
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (τ : A → SurfacePlane E)
        (P : ℝ → E → SurfacePlane E) (d : ℝ) (Λ : Measure E)
        (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧ Λ.Regular ∧
      HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B ∧
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B

/-- The prescribed limit together with the common atlas inclusion and both
projection deformations on each actual closed material cut. -/
@[expose] public def HasProjectedFlowCutsWith
    (P : EmbeddedShrinkerChartAtlas E → (M → E) → Set E → Set E → ℝ → Prop)
    (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E) : Prop :=
  let m := fun s ↦ (μ s).map (fun x ↦ F (s, x))
  let C := gaussianBallGrowthConstant * D
  let B := fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
  ∃ (Q : Set E) (θ : E → ℝ) (X : Type uE) (_ : TopologicalSpace X)
      (_ : ChartedSpace ℂ X) (f : X → E),
    IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
    (∀ R > 0, ((Q ∩ ball 0 R).ncard : ℝ) ≤
      branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
    HasBranchedShrinkerCuts ν Q θ G
      (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f ∧
    HasProjectedMaterialCutsWith P ν Q (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f ∧
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (τ : A → SurfacePlane E)
        (P : ℝ → E → SurfacePlane E) (d : ℝ) (Λ : Measure E)
        (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧ Λ.Regular ∧
      HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B ∧
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B

/-- Keep both projection homotopies without prescribing a bound on their tracks. -/
@[expose] public def HasProjectedFlowCuts (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E) : Prop :=
  HasProjectedFlowCutsWith (fun A Y C O _ ↦ HasProjectedCut A Y C O) F μ y T D G k t ν

/-- Bound the position error and second track diameters by the reciprocal outer radius. -/
@[expose] public def HasSmallProjectedFlowCuts (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E) : Prop :=
  HasProjectedFlowCutsWith HasSmallProjectedCut F μ y T D G k t ν

/-- Forget the track bounds on the same cuts. -/
public theorem HasSmallProjectedFlowCuts.projected
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T D : ℝ} {k t : ℕ → ℝ}
    (h : HasSmallProjectedFlowCuts F μ y T D G k t ν) : HasProjectedFlowCuts F μ y T D G k t ν := by
  obtain ⟨Q, θ, X, tX, cX, f, hc, hd, hs, hn, hf, hm, hsel⟩ := h
  exact ⟨Q, θ, X, tX, cX, f, hc, hd, hs, hn, hf,
    HasSmallProjectedMaterialCuts.projected hm, hsel⟩

variable [BorelSpace M]

/-- Keep the atlas labels on the same sequence as all the projected cuts. -/
@[expose] public def HasSelectedProjectedFlowCuts
    (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E) : Prop :=
  let m := fun s ↦ (μ s).map (fun x ↦ F (s, x))
  let C := gaussianBallGrowthConstant * D
  let B := fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
  ∃ (Q : Set E) (θ : E → ℝ) (X : Type uE) (_ : TopologicalSpace X)
      (_ : ChartedSpace ℂ X) (f : X → E),
    IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
    (∀ R > 0, ((Q ∩ ball 0 R).ncard : ℝ) ≤
      branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
    HasBranchedShrinkerCuts ν Q θ G
      (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f ∧
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (τ : A → SurfacePlane E)
        (P : ℝ → E → SurfacePlane E) (d : ℝ) (Λ : Measure E)
        (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧ Λ.Regular ∧
      HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B ∧
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B ∧
      HasProjectedMaterialCutsWith (fun L H C O κ ↦
        HasSelectedAtlas S W ν θ Q L ∧ HasSmallProjectedCut L H C O κ)
        ν Q (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f

/-- Forget only the gluing data of the projected atlas. -/
public theorem HasSelectedProjectedFlowCuts.small
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T D : ℝ} {k t : ℕ → ℝ}
    (h : HasSelectedProjectedFlowCuts F μ y T D G k t ν) :
    HasSmallProjectedFlowCuts F μ y T D G k t ν := by
  obtain ⟨Q, θ, X, tX, cX, f, hc, hd, hs, hn, hf, W, A, τ, P, d, Λ, S, hdD, h, hreg,
    hsel, hQ, cap, R, r, K, hcap, hseq, hends, ⟨L, V, i, hV, hi, hp⟩, hcomp⟩ := h
  exact ⟨Q, θ, X, tX, cX, f, hc, hd, hs, hn, hf,
    ⟨cap, R, r, K, hcap, hseq, hends, ⟨L, V, i, hV, hi, fun n ↦ (hp n).2⟩, hcomp⟩,
    W, A, τ, P, d, Λ, S, hdD, h, hreg, hsel, hQ⟩

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]

private theorem exists_branchedShrinkerFlow_of_selection
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T D : ℝ}
    {G : ℕ} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E} {d : ℝ}
    (h : HasIntegralGaussianBlowup (fun s ↦ (μ s).map (fun x ↦ F (s, x))) y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ
      (gaussianBallGrowthConstant * D)
      (fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * (gaussianBallGrowthConstant * D)) +
        (18 * (gaussianBallGrowthConstant * D)) * R ^ 2))
    (hd : d ∈ Icc 0 D) (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hν : ∀ s < 0, VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
      (fun u ↦ (μ u).map (fun x ↦ F (u, x))) s) atTop (ν s)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ HasBranchedShrinkerFlow F μ y T D G (k ∘ j) (t ∘ j) ν ∧
      HasSelectedProjectedFlowCuts F μ y T D G (k ∘ j) (t ∘ j) ν := by
  obtain ⟨j, Q, hj, hQ, hcount, X, tX, cX, f, hf, hmatch⟩ := exists_matched_blowup_cuts h hsel hd hG
  have hs := hsel.comp_strictMono hj
  obtain ⟨_, _, _, hreg⟩ := h.1
  have hpos : (fun n ↦ (S (j n)).position) =
      (fun n x ↦ parabolicMaterialPosition y T ((k ∘ j) n) F ((t ∘ j) n, x)) :=
    funext fun n ↦ (hs.1.2.2.2.1 n).2.2.1
  rw [hpos] at hf hmatch
  refine ⟨j, hj, ⟨hs.1.1, hs.1.2.1, hs.1.2.2.1,
    fun n ↦ ⟨(hs.2.2.1 n).1.2, (hs.1.2.2.2.1 n).2.1⟩,
    fun s hneg ↦ ⟨(hreg s hneg).1, (hν s hneg).comp hj.tendsto_atTop⟩, ?_⟩, ?_⟩
  · exact ⟨Q, θ, X, tX, cX, f, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.1, hcount, hf,
      W, A, τ, P, d, Λ, S ∘ j, hd, h, inferInstance, hs, hQ⟩
  · exact ⟨Q, θ, X, tX, cX, f, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.1, hcount, hf,
      W, A, τ, P, d, Λ, S ∘ j, hd, h, inferInstance, hs, hQ, hmatch⟩

variable (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) (hT : 0 < T)

include hImm hProper hFlow hD hInitial hG hT

/-- Keep the filled parametrization, the matched comparisons and the annulus
decompositions with the exact gluing data on the final subsequence. -/
public theorem theorem1_convergent_zoom_selected_projected_cuts
    (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      HasSelectedProjectedFlowCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν := by
  obtain ⟨W, A, θ, τ, P, d, hd, h, Λ, σ, t, S, hΛ, hσ, hsel⟩ :=
    exists_integral_slices_of_slicewise_convergent_zoom F hF hImm hProper hFlow y hD hInitial
      hG hT k hp hz hν
  obtain ⟨j, hj, hcuts⟩ := exists_branchedShrinkerFlow_of_selection h hsel hd hG
    (fun s hs ↦ (hν s hs).2.comp hσ.tendsto_atTop)
  exact ⟨σ ∘ j, t ∘ j, hσ.comp hj, hcuts⟩

/-- Keep the filled parametrization, the matched comparisons and the annulus
decompositions on a single subsequence with decreasing track bounds. -/
public theorem theorem1_convergent_zoom_small_projected_cuts
    (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      HasSmallProjectedFlowCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν := by
  obtain ⟨j, t, hj, hf, hp'⟩ := theorem1_convergent_zoom_selected_projected_cuts
    F hF hImm hProper hFlow y hD hInitial hG hT k hp hz hν
  exact ⟨j,t,hj,hf,hp'.small⟩

/-- Keep the filled parametrization, the matched comparisons and the annulus
decompositions at the selected radii on a single subsequence. -/
public theorem theorem1_convergent_zoom_projected_cuts
    (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      HasProjectedFlowCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν := by
  obtain ⟨j, t, hj, hf, hp'⟩ := theorem1_convergent_zoom_small_projected_cuts
    F hF hImm hProper hFlow y hD hInitial hG hT k hp hz hν
  exact ⟨j, t, hj, hf, hp'.projected⟩

/-- Keep the annular comparisons without specifying the projection homotopies. -/
public theorem theorem1_convergent_zoom_annular_cuts
    (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      HasAnnularFlowCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν := by
  obtain ⟨j, t, hj, hflow, Q, θ, X, tX, cX, f, hc, hd, hs, hcount, hf, hm, hsel⟩ :=
    theorem1_convergent_zoom_projected_cuts F hF hImm hProper hFlow y hD hInitial hG hT k hp hz hν
  obtain ⟨cap, R, r, K, hcap, hseq, hends, _, hcomp⟩ := hm
  exact ⟨j, t, hj, hflow, Q, θ, X, tX, cX, f, hc, hd, hs, hcount, hf,
    ⟨cap, R, r, K, hcap, hseq, hends, hcomp⟩, hsel⟩

/-- Preserve the prescribed limits at all negative times and take a strict
subsequence of the supplied scales for the material and limit cuts. -/
public theorem theorem1_convergent_zoom_matched_cuts
    (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      HasMatchedFlowCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν := by
  obtain ⟨j, t, hj, hflow, Q, θ, X, tX, cX, f, hc, hd, hs, hcount, hf, hm, hsel⟩ :=
    theorem1_convergent_zoom_annular_cuts F hF hImm hProper hFlow y hD hInitial hG hT k hp hz hν
  obtain ⟨cap, R, r, K, hcap, hseq, _, hcomp⟩ := hm
  exact ⟨j, t, hj, hflow, Q, θ, X, tX, cX, f, hc, hd, hs, hcount, hf,
    ⟨cap, R, r, K, hcap, hseq, hcomp⟩, hsel⟩

/-- Preserve the prescribed limits at all negative times and take a strict
subsequence of the supplied scales for the material and limit cuts. -/
public theorem theorem1_convergent_zoom_branched_shrinker
    (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν := by
  obtain ⟨j, t, hj, hcuts, _⟩ := theorem1_convergent_zoom_matched_cuts
    F hF hImm hProper hFlow y hD hInitial hG hT k hp hz hν
  exact ⟨j, t, hj, hcuts⟩

/-- Realize a given weak blowup by scales carrying the branched limit cuts. -/
public theorem theorem1_prescribed_weak_blowup_branched_shrinker
    {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))) y T ν) :
    ∃ k t, HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G k t ν := by
  obtain ⟨k, W, A, θ, τ, P, d, Λ, t, S, hd, h, hΛ, hν, hsel⟩ :=
    hWeak.exists_integral_slices_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
      hG hT
  obtain ⟨j, _, hcuts, _⟩ := exists_branchedShrinkerFlow_of_selection h hsel hd hG hν
  exact ⟨k ∘ j, t ∘ j, hcuts⟩

/-- Every sequence of positive scales tending to zero admits a strict subsequence
with one negative-time limit and a common choice of material and limit cuts. -/
public theorem theorem1_slicewise_proper_flow_branched_shrinker
    (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    ∃ (j : ℕ → ℕ) (ν : ℝ → Measure E) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν := by
  obtain ⟨σ, ν, W, A, θ, τ, P, d, Λ, t, S, hσ, hd, h, hΛ, hν, hsel⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
      hG hT k hp hz
  obtain ⟨j, hj, hcuts, _⟩ := exists_branchedShrinkerFlow_of_selection h hsel hd hG hν
  exact ⟨σ ∘ j, ν, t ∘ j, hσ.comp hj, hcuts⟩

end Flow

end LeanGeometry.Ilmanen1995
