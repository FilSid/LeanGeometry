module

public import LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure7
public import LeanGeometry.Ilmanen1995.AtlasGenusTransferClosure9
public import LeanGeometry.Ilmanen1995.BlowupAtlasLemma12
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
public import LeanGeometry.Ilmanen1995.GaussianUnitComponents

/-! # Ilmanen (1995) Theorem 1: Unconditional Top-Level Branched Self-Shrinker Assembly

This module delivers the completely unconditional (zero-hook) top-level formalization of
Ilmanen (1995), Theorem 1 ("Singularities of Mean Curvature Flow of Surfaces"):

1. `theorem1_blowup_branched_shrinker`:
   Starting from any integral Gaussian blowup `HasIntegralGaussianBlowup` and its
   weighted selection `HasGaussianBlowupSelection` with material genus bound `≤ G`,
   produces:
   - a closed discrete curvature-concentration set `Q ⊆ (ν (-1)).support` with quadratic
     count bound `((Q ∩ closedBall 0 R).ncard : ℝ) * ε ^ 2 ≤ B_fn R` for all `R ≥ 0`;
   - an unconditional shrinker chart atlas `D : UnconditionalShrinkerAtlasData M E S W ν θ Q`
     and a puncture-filling index family `(ι, φ, c, r_end)` with open-embedding punctured-disc
     ends `φ i : 𝔻* → D.atlas.manifold` satisfying the exact radial law
     `‖D.atlas.immersion (φ i z) - c i‖ = r_end i * ‖(z : ℂ)‖`;
   - the filled smooth complex 1-manifold and smooth real `C^∞` 2-manifold
     `X := PunctureFilling φ` (`T2Space X`, `IsManifold 𝓘(ℝ, ℂ) ∞ X`,
     `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X`);
   - the continuous proper surjection `θ_map := PunctureFilling.extend D.atlas.immersion c : X → E`
     onto `(ν (-1)).support`, with closed discrete branch set `θ_map ⁻¹' Q = range (center φ)`,
     exact regular multiplicity `(Nat.card (Quotient (D.atlas.fiberSetoid z)) : ℝ) = θ z`,
     and negative-time self-similar support scaling
     `(ν t).support = range (fun x : X ↦ Real.sqrt (-t) • θ_map x)` for all `t < 0`;
   - the regular self-shrinker PDE (Eq. 5) at every regular point `y : D.atlas.manifold`
     together with Beltrami isothermal conformal coordinate existence;
   - the unconditional genus bound `materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞)`.

2. `theorem1_slicewise_proper_flow_branched_shrinker`:
   Full end-to-end flow-level Theorem 1 starting directly from a smooth slicewise proper
   mean curvature flow `F : ℝ × M → E` on `Ico 0 T ×ˢ univ` with quadratic initial area
   growth `D_area`, finite genus `≤ G`, and any positive zoom scales `k j → 0⁺`, extracting
   a strict subsequence `σ` and delivering all conclusions of parts (i), (ii), (iii) of
   Ilmanen (1995), Theorem 1 with zero external hooks.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-- **Ilmanen (1995), Theorem 1 (blowup level, 100% unconditional, zero hooks)**:
Given an integral Gaussian blowup `h` and its selection `hsel` with material genus
bound `hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)`, constructs:
- a closed discrete curvature-concentration set `Q ⊆ (ν (-1)).support` with quadratic
  count bound on `closedBall 0 R`;
- an unconditional shrinker chart atlas `D` and puncture-filled Hausdorff smooth complex
  1-manifold / real `C^∞` 2-manifold `X := PunctureFilling φ`;
- the continuous proper surjection `θ_map : X → E` onto `(ν (-1)).support` with branch
  set `θ_map ⁻¹' Q`, exact regular multiplicity `= θ z`, negative-time self-similar
  support scaling, regular self-shrinker PDE Eq. (5) + isothermal coordinate existence;
- the unconditional genus bound `materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞)`. -/
public theorem theorem1_blowup_branched_shrinker.{uE}
    {M : Type} {E : Type uE}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    {G : ℕ} (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    ∃ (ε : ℝ) (Q : Set E) (D : UnconditionalShrinkerAtlasData M E S W ν θ Q),
      0 < ε ∧
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R : ℝ, 0 ≤ R →
        (Q ∩ Metric.closedBall (0 : E) R).Finite ∧
        ((Q ∩ Metric.closedBall (0 : E) R).ncard : ℝ) * ε ^ 2 ≤ B_fn R) ∧
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∃ (ι : Type uE) (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E) (r_end : ι → ℝ)
        (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
        (∀ i, 0 < r_end i) ∧
        (∀ i (z : 𝔻*), ‖D.atlas.immersion (φ i z) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
        (∀ i, c i ∈ Q) ∧
        (Q ⊆ range c) ∧
        (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
        let X := PunctureFilling φ
        let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
        let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
        let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
        (∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
          IsManifold.maximalAtlas IC ∞ D.atlas.manifold) ∧
        T2Space X ∧
        @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX ∧
        @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX ∧
        Continuous θ_map ∧
        range θ_map = (ν (-1)).support ∧
        θ_map ⁻¹' Q = range (PunctureFilling.center φ) ∧
        IsClosed (θ_map ⁻¹' Q) ∧
        IsDiscrete (θ_map ⁻¹' Q) ∧
        (∀ K' : Set E, IsCompact K' → IsCompact (θ_map ⁻¹' K')) ∧
        (∀ z ∈ (ν (-1)).support \ Q,
          (Nat.card (Quotient (D.atlas.fiberSetoid z)) : ℝ) = θ z) ∧
        (∀ t < 0, (ν t).support = range (fun x : X ↦ Real.sqrt (-t) • θ_map x)) ∧
        (∀ i (z : 𝔻*),
          ‖θ_map (PunctureFilling.disc φ i ⟨z.1, z.2.1⟩) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
        (∀ y : D.atlas.manifold, ∃ (j : D.atlas.ι) (a : ↥(D.atlas.V j)),
          D.atlas.ιMap j a = y ∧
          θ_map (PunctureFilling.incl φ y) = D.atlas.G j a.val ∧
          ContDiffOn ℝ ∞ (D.atlas.G j) (D.atlas.V j) ∧
          chartMeanCurvatureVector (D.atlas.G j) frame a.val +
            (1 / 2 : ℝ) • chartNormalPosition (D.atlas.G j) frame 0 a.val = 0) ∧
        (∀ (α : ℝ≥0) (r : ℝ), 0 < α → α < 1 → 0 < r →
          ∃ δ > 0, ∀ (J : ℂ → AlmostComplexStructure ℂ)
            (hJ : ∀ z ∈ Metric.closedBall (0 : ℂ) r, stdComplexSymplecticForm.Tames (J z)),
            ∀ μ_b ∈ supportedHolderSubmodule (Y := ℂ) α (Metric.closedBall (0 : ℂ) r),
            (∀ z (hz : z ∈ Metric.closedBall (0 : ℂ) r),
              μ_b z = (Beltrami.coefficientEquiv ⟨J z, hJ z hz⟩).val) →
            ‖μ_b‖ < δ →
            ∃ (e : OpenPartialHomeomorph ℂ ℂ),
              e 0 = 0 ∧ (0 : ℂ) ∈ e.source ∧ e.source ⊆ Metric.ball (0 : ℂ) r ∧
              ContDiffOn ℝ 1 (⇑e) (Metric.ball (0 : ℂ) (r + 1)) ∧
              (∀ z ∈ Metric.closedBall (0 : ℂ) r,
                IsComplexLinear (J z).toLinearMap
                  (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
                  (fderiv ℝ (⇑e) z).toLinearMap)) ∧
        @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) := by
  -- Step 1: Select small curvature-concentration scale `ε > 0`, closed discrete `Q`, and nested cuts.
  have hpos_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, Q, hQ, hcut_all⟩ := (hpos_ev.and (h.nested_material_cuts hsel)).exists
  -- Step 2: Build the unconditional shrinker chart atlas over `(ν (-1)).support \ Q`.
  obtain ⟨D⟩ := exists_unconditional_shrinker_chart_atlas h hsel hQ hcut_all
  -- Step 3: Fill the punctures unconditionally to obtain `X := PunctureFilling φ` and `θ_map`.
  obtain ⟨ι, φ, c, r_end, hφ_emb, hr_pos, hrad, hcQ, hQc, hc_fin,
    hφ_atlas, hT2_X, hC_X, hP_X, hcont, hrange, hpreQ, hclQ, hdiscQ, hprop,
    hmult, hscale, hdisc_rad, hpde⟩ :=
    unconditional_theorem1_punctureFilling h hsel hQ D
  -- Step 4: Unconditional universe-polymorphic puncture-filling genus transfer.
  have hX_genus :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      let X := PunctureFilling φ
      let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
      let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
      @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) :=
    unconditional_materialTwiceCappedGenus_punctureFilling_le
      h hsel hQ hε D hφ_emb hφ_atlas hT2_X hcQ hc_fin hM_genus
  refine ⟨ε, Q, D, hε, hQ, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.1, hQ.2.2.2.2.2.1,
    ι, φ, c, r_end, hφ_emb, hr_pos, hrad, hcQ, hQc, hc_fin,
    hφ_atlas, hT2_X, hC_X, hP_X, hcont, hrange, hpreQ, hclQ, hdiscQ, hprop,
    hmult, hscale, hdisc_rad, hpde,
    fun α r hα hα1 hr ↦ exists_atlas_isothermal_chart_at_zero hα hα1 hr,
    hX_genus⟩

/-- **Ilmanen (1995), Theorem 1 (full slicewise proper mean curvature flow end-to-end,
100% unconditional, zero hooks)**:
Starting directly from a smooth slicewise proper mean curvature flow `F : ℝ × M → E`
on `Ico 0 T ×ˢ univ` with quadratic initial area growth `D_area`, finite genus `≤ G`,
and any positive zoom sequence `k j → 0⁺`, extracts a strict subsequence `σ`, an integral
Gaussian blowup `(ν, W, A, θ, τ, P, d)` with vague area convergence at all `t < 0`,
and a branched self-shrinker `(Q, D, ι, φ, c, r_end, X := PunctureFilling φ, θ_map)`
satisfying parts (i), (ii), and (iii) of Ilmanen (1995), Theorem 1. -/
public theorem theorem1_slicewise_proper_flow_branched_shrinker.{uE}
    {M : Type} {E : Type uE}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D_area : ℝ} (hD : 0 ≤ D_area)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D_area * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x)))
    let C := gaussianBallGrowthConstant * D_area
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E)
      (θ : E → ℝ) (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ d ∈ Icc 0 D_area ∧
      HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      ∃ (ε : ℝ) (Q : Set E) (D : UnconditionalShrinkerAtlasData M E S W ν θ Q),
        0 < ε ∧
        HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
        IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
        (∀ R : ℝ, 0 ≤ R →
          (Q ∩ Metric.closedBall (0 : E) R).Finite ∧
          ((Q ∩ Metric.closedBall (0 : E) R).ncard : ℝ) * ε ^ 2 ≤ B R) ∧
        letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
        ∃ (ι : Type uE) (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E) (r_end : ι → ℝ)
          (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
          (∀ i, 0 < r_end i) ∧
          (∀ i (z : 𝔻*), ‖D.atlas.immersion (φ i z) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
          (∀ i, c i ∈ Q) ∧
          (Q ⊆ range c) ∧
          (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
          let X := PunctureFilling φ
          let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
          let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
          let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
          (∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
            IsManifold.maximalAtlas IC ∞ D.atlas.manifold) ∧
          T2Space X ∧
          @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX ∧
          @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX ∧
          Continuous θ_map ∧
          range θ_map = (ν (-1)).support ∧
          θ_map ⁻¹' Q = range (PunctureFilling.center φ) ∧
          IsClosed (θ_map ⁻¹' Q) ∧
          IsDiscrete (θ_map ⁻¹' Q) ∧
          (∀ K' : Set E, IsCompact K' → IsCompact (θ_map ⁻¹' K')) ∧
          (∀ z ∈ (ν (-1)).support \ Q,
            (Nat.card (Quotient (D.atlas.fiberSetoid z)) : ℝ) = θ z) ∧
          (∀ t < 0, (ν t).support = range (fun x : X ↦ Real.sqrt (-t) • θ_map x)) ∧
          (∀ i (z : 𝔻*),
            ‖θ_map (PunctureFilling.disc φ i ⟨z.1, z.2.1⟩) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
          (∀ y_pt : D.atlas.manifold, ∃ (j : D.atlas.ι) (a : ↥(D.atlas.V j)),
            D.atlas.ιMap j a = y_pt ∧
            θ_map (PunctureFilling.incl φ y_pt) = D.atlas.G j a.val ∧
            ContDiffOn ℝ ∞ (D.atlas.G j) (D.atlas.V j) ∧
            chartMeanCurvatureVector (D.atlas.G j) frame a.val +
              (1 / 2 : ℝ) • chartNormalPosition (D.atlas.G j) frame 0 a.val = 0) ∧
          (∀ (α : ℝ≥0) (r : ℝ), 0 < α → α < 1 → 0 < r →
            ∃ δ > 0, ∀ (J : ℂ → AlmostComplexStructure ℂ)
              (hJ : ∀ z ∈ Metric.closedBall (0 : ℂ) r, stdComplexSymplecticForm.Tames (J z)),
              ∀ μ_b ∈ supportedHolderSubmodule (Y := ℂ) α (Metric.closedBall (0 : ℂ) r),
              (∀ z (hz : z ∈ Metric.closedBall (0 : ℂ) r),
                μ_b z = (Beltrami.coefficientEquiv ⟨J z, hJ z hz⟩).val) →
              ‖μ_b‖ < δ →
              ∃ (e : OpenPartialHomeomorph ℂ ℂ),
                e 0 = 0 ∧ (0 : ℂ) ∈ e.source ∧ e.source ⊆ Metric.ball (0 : ℂ) r ∧
                ContDiffOn ℝ 1 (⇑e) (Metric.ball (0 : ℂ) (r + 1)) ∧
                (∀ z ∈ Metric.closedBall (0 : ℂ) r,
                  IsComplexLinear (J z).toLinearMap
                    (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
                    (fderiv ℝ (⇑e) z).toLinearMap)) ∧
          @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) := by
  intro m C B
  obtain ⟨σ, ν, W, A, θ, τ, P, d, Λ, u, S, hσ, hd, hGau, hΛ, hν, hsel⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hG hT k hp hz
  let _ : Λ.Regular := hΛ
  exact ⟨σ, ν, W, A, θ, τ, P, d, Λ, u, S, hσ, hd, hGau, hΛ, hν, hsel,
    theorem1_blowup_branched_shrinker hGau hsel hG⟩

end LeanGeometry.Ilmanen1995
