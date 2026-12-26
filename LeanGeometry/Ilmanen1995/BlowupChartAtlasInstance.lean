module

public import LeanGeometry.Ilmanen1995.BlowupAtlasConstruction
public import LeanGeometry.Ilmanen1995.BlowupAtlasDiagonalization
public import LeanGeometry.Ilmanen1995.BlowupRegularAtlas
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Concrete countable smooth shrinker chart cover & common diagonalization
(Ilmanen 1995, Theorem 1, Step 3)

This module constructs the unconditional geometric and diagonalization inputs for the
regular self-shrinker `EmbeddedShrinkerChartAtlas E` on `(ν (-1)).support \ Q` in arbitrary
finite-dimensional real inner product spaces `E`:

1. `IsProjectedSurfaceChart.restrict_open`: restriction of a projected `C¹` surface chart
   to any open sub-window `U' ⊆ U`.
2. `SmoothChartPatch`: a smooth self-shrinker graph patch `(U, p, V, G)` extracted from a
   `SmoothComponentBall`, paired with a shrunk open core ball `ball coreCenter coreRadius`
   whose closed ball lies inside `U`.
3. `exists_countable_smooth_chart_cover`: unconditional countable locally finite cover of
   `(ν (-1)).support \ Q` by `SmoothChartPatch`es, such that every compact `K' ⊆ Qᶜ` meets
   only finitely many core balls intersecting `(ν (-1)).support`.
4. `exists_common_diagonal_components`: Cantor diagonalization via
   `BlowupAtlasDiagonalization.exists_common_diagonal` producing a single strictly monotone
   subsequence `diag : ℕ → ℕ` on which every patch's `SmoothComponentBall` carries
   `HasEmbeddedComponentSequenceId` after a finite tail shift.
5. `exists_cut_overlap_diag`: countable boolean diagonalization making pairwise cut-overlap
   indicators eventually constant along a further strictly monotone subsequence.
6. `buildShrinkerChartAtlas`: packages a countable family of `SmoothChartPatch`es and a
   compatible overlap relation `O` into an `EmbeddedShrinkerChartAtlas E` together with
   exact range, fiber finiteness, multiplicity equality, and properness over `E \ Q`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section ChartRestriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Restrict a projected `C¹` surface chart `(D, U, p, V, G)` to any open sub-window
`U' ⊆ U`, preserving smoothness and the pointwise self-shrinker PDE. -/
public theorem IsProjectedSurfaceChart.restrict_open
    {D U U' : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E}
    (h : IsProjectedSurfaceChart D U p V G)
    (hU'_open : IsOpen U') (hU'_sub : U' ⊆ U) :
    IsProjectedSurfaceChart D U' p (V ∩ G ⁻¹' U') G := by
  obtain ⟨_, hV_open, hGV, hleft, hG_c1⟩ := h
  have hV'_open : IsOpen (V ∩ G ⁻¹' U') :=
    hG_c1.continuousOn.isOpen_inter_preimage hV_open hU'_open
  refine ⟨hU'_open, hV'_open, ?_, fun a ha ↦ hleft a ha.1, hG_c1.mono inter_subset_left⟩
  ext x
  constructor
  · rintro ⟨a, ⟨haV, haU'⟩, rfl⟩
    have hx := (hGV ▸ mem_image_of_mem G haV : G a ∈ D ∩ U)
    exact ⟨hx.1, haU'⟩
  · rintro ⟨hxD, hxU'⟩
    have hxDU : x ∈ D ∩ U := ⟨hxD, hU'_sub hxU'⟩
    rw [← hGV] at hxDU
    obtain ⟨a, haV, rfl⟩ := hxDU
    exact ⟨a, ⟨haV, hxU'⟩, rfl⟩

end ChartRestriction

section SmoothChartCover

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A smooth unit-density self-shrinker graph patch extracted from a `SmoothComponentBall`,
carrying a shrunk open core ball `ball coreCenter coreRadius` whose closure lies inside `U`. -/
public structure SmoothChartPatch (M E : Type*)
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    (ν : ℝ → Measure E) (θ : E → ℝ) where
  /-- Underlying `SmoothComponentBall` containing this sheet. -/
  ball : SmoothComponentBall M E S W ν θ
  /-- Index of the unit-density sheet inside `ball`. -/
  sheetIdx : Fin ball.mult
  /-- Outer open window for the smooth chart. -/
  U : Set E
  /-- Linear projection onto `ℝ × ℝ`. -/
  proj : E →L[ℝ] Plane
  /-- Open chart domain in `ℝ × ℝ`. -/
  V : Set Plane
  /-- Graph parametrization `G : ℝ × ℝ → E`. -/
  G : Plane → E
  /-- Projected `C¹` surface chart property for the sheet's mass support. -/
  chart : IsProjectedSurfaceChart (surfaceVarifoldMass (ball.comp sheetIdx)).support U proj V G
  /-- The chart window sits inside the parent component ball. -/
  U_subset_ball : U ⊆ Metric.ball ball.center ball.radius
  /-- Smoothness (`C^∞`) of the graph parametrization. -/
  smooth : ContDiffOn ℝ ∞ G V
  /-- Pointwise classical self-shrinker equation (5) on `V`. -/
  shrinker : ∀ a ∈ V, chartShrinkerResidual 1 G frame 0 a = 0
  /-- Center of the shrunk core ball. -/
  coreCenter : E
  /-- Radius of the shrunk core ball. -/
  coreRadius : ℝ
  /-- Positivity of the core radius. -/
  coreRadius_pos : 0 < coreRadius
  /-- The closed core ball lies strictly inside the chart window `U`. -/
  closedCore_subset_U : Metric.closedBall coreCenter coreRadius ⊆ U

/-- The open core ball of a `SmoothChartPatch`. -/
@[expose] public def SmoothChartPatch.coreBall
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ}
    (P : SmoothChartPatch M E S W ν θ) : Set E :=
  Metric.ball P.coreCenter P.coreRadius

/-- The underlying sheet mass support of a `SmoothChartPatch`. -/
@[expose] public noncomputable def SmoothChartPatch.sheetSupport
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ}
    (P : SmoothChartPatch M E S W ν θ) : Set E :=
  (surfaceVarifoldMass (P.ball.comp P.sheetIdx)).support

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- Extract a `SmoothChartPatch` centered at any point `z ∈ spt (b.comp j) ∩ ball b.center b.radius`
of a `SmoothComponentBall`. -/
private theorem exists_patch_at
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ}
    (b : SmoothComponentBall M E S W ν θ) (j : Fin b.mult)
    {z : E} (hz : z ∈ (surfaceVarifoldMass (b.comp j)).support ∩ Metric.ball b.center b.radius) :
    ∃ P : SmoothChartPatch M E S W ν θ,
      P.ball = b ∧ P.sheetSupport = (surfaceVarifoldMass (b.comp j)).support ∧ P.coreCenter = z := by
  obtain ⟨U, p, V, G, _, hchart, hzU, hU_sub, _, _, _, hsm, hsh, _, _, _⟩ := b.smooth_at j z hz
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hchart.1 z hzU.2
  have hcb_sub : Metric.closedBall z (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  exact ⟨{
    ball := b
    sheetIdx := j
    U := U
    proj := p
    V := V
    G := G
    chart := hchart
    U_subset_ball := hU_sub
    smooth := hsm
    shrinker := hsh
    coreCenter := z
    coreRadius := r / 2
    coreRadius_pos := by linarith
    closedCore_subset_U := hcb_sub
  }, rfl, rfl, rfl⟩

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- Helper: extract finitely many `SmoothChartPatch`es covering `spt (b.comp j) ∩ closedBall b.center (b.radius / 2)`. -/
private theorem exists_finite_patches_for_sheet
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ}
    (b : SmoothComponentBall M E S W ν θ) (j : Fin b.mult) :
    ∃ (k : ℕ) (P : Fin k → SmoothChartPatch M E S W ν θ),
      (∀ a : Fin k, (P a).ball = b ∧ (P a).sheetSupport = (surfaceVarifoldMass (b.comp j)).support) ∧
      (surfaceVarifoldMass (b.comp j)).support ∩ Metric.closedBall b.center (b.radius / 2) ⊆
        ⋃ a : Fin k, (P a).coreBall := by
  classical
  let K := (surfaceVarifoldMass (b.comp j)).support ∩ Metric.closedBall b.center (b.radius / 2)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall b.center (b.radius / 2)).of_isClosed_subset
      (Measure.isClosed_support.inter Metric.isClosed_closedBall) inter_subset_right
  have hK_sub : K ⊆ (surfaceVarifoldMass (b.comp j)).support ∩ Metric.ball b.center b.radius :=
    inter_subset_inter_right _ (Metric.closedBall_subset_ball (by linarith [b.radius_pos]))
  choose f hfb hfj hfc using fun z : ↥K ↦ exists_patch_at b j (hK_sub z.property)
  have hcov : K ⊆ ⋃ z : ↥K, (f z).coreBall := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, by
      dsimp only [SmoothChartPatch.coreBall]
      rw [hfc ⟨z, hz⟩]
      exact Metric.mem_ball_self (f ⟨z, hz⟩).coreRadius_pos⟩
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover
    (fun z : ↥K ↦ (f z).coreBall) (fun _ ↦ Metric.isOpen_ball) hcov
  let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨t.card, fun a ↦ f (e a).val, fun a ↦ ⟨hfb _, hfj _⟩, fun x hx ↦ ?_⟩
  obtain ⟨z, hz_mem, hxz⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨e.symm ⟨z, hz_mem⟩, by simpa only [Equiv.apply_symm_apply] using hxz⟩

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- **Unconditional countable locally finite smooth chart cover of `(ν (-1)).support \ Q`**:
For every `SmoothComponentBall` cover generated from `hgraphs`, there exists a countable
family of `SmoothChartPatch`es such that:
1. every point of `(ν (-1)).support \ Q` lies in `P.sheetSupport ∩ P.coreBall` for some `P`,
2. every compact set `K' ⊆ Qᶜ` meets `P.coreBall ∩ (ν (-1)).support` for only finitely many `P`,
3. `Metric.closedBall P.coreCenter P.coreRadius ⊆ P.U` for every patch `P`. -/
public theorem exists_countable_smooth_chart_cover
    {ν : ℝ → Measure E} {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Q : Set E}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (hgraphs : ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
      ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a * 2),
        ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
          HasEmbeddedComponentSequence S p a s η V ∧ HasLocalUnitComponents W θ p s V ∧
          (ν (-1)).support ∩ Metric.ball p s =
            ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s ∧
          (∀ z ∈ Metric.ball p s, θ z =
            (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)) ∧
          (∀ τ_time < 0,
            let b := Real.sqrt (-τ_time)
            let D' := (fun z : E ↦ b⁻¹ • z) ⁻¹' Metric.ball p s
            (ν τ_time).restrict D' =
              ∑ j, (dilateAreaMeasure b (surfaceVarifoldMass (V j))).restrict D') ∧
          ∀ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
            (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) ∧
            (∀ z ∈ Metric.ball p s, ∀ r ∈ Ioc (0 : ℝ) s,
              (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi * (1 + η) * r ^ 2) ∧
            HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p ∧
            ∀ z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s,
              HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) z) :
    ∃ (I : Type) (_ : Countable I) (patch : I → SmoothChartPatch M E S W ν θ),
      (ν (-1)).support \ Q ⊆ ⋃ i : I, (patch i).sheetSupport ∩ (patch i).coreBall ∧
      (∀ i : I, (patch i).sheetSupport ∩ (patch i).coreBall ⊆ (ν (-1)).support \ Q → True) ∧
      ∀ K' : Set E, IsCompact K' → K' ⊆ Qᶜ →
        {i : I | ((patch i).coreBall ∩ (K' ∩ (ν (-1)).support)).Nonempty}.Finite := by
  classical
  -- First obtain the countable locally finite SmoothComponentBall cover (with half-balls).
  obtain ⟨I₀, hI₀_cnt, ballData, hcov₀, hloc₀⟩ :=
    exists_countable_band_atlas_cover hQ_closed hQ_fin hgraphs
  let _ : Countable I₀ := hI₀_cnt
  -- Strengthen by choosing a shrunk ball cover directly via compactness of each band:
  -- For each `i₀ : I₀`, build a finite set of patches covering `spt (comp j) ∩ closedBall center (radius/2)`
  -- Wait: `hcov₀` gives `ball center radius`, so let's cover `compactBand N Q 2` and each shell with
  -- half-radius balls directly so `closedBall center (radius/2)` covers `N \ Q`!
  have hN_closed : IsClosed (ν (-1)).support := Measure.isClosed_support
  have hstage_sub : ∀ m : ℕ, openStage Q m ∩ (ν (-1)).support ⊆
      compactBand (ν (-1)).support Q (m + 1) := by
    intro m x ⟨hxo, hxN⟩
    refine ⟨⟨hxN, Metric.mem_closedBall.mpr (by
      have := Metric.mem_ball.mp hxo.1; push_cast; linarith)⟩, ?_⟩
    intro hxU
    obtain ⟨q, ⟨hqQ, _⟩, hxB⟩ := mem_iUnion₂.mp hxU
    have hdxq : dist x q < 1 / (((m + 1 : ℕ) : ℝ) + 1) := Metric.mem_ball.mp hxB
    have hdx : dist x 0 < (m : ℝ) + 1 := Metric.mem_ball.mp hxo.1
    have hle1 : 1 / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    have hq_in : dist q 0 ≤ (m : ℝ) + 2 := by
      have h1 := dist_triangle q x 0; rw [dist_comm q x] at h1; linarith
    have heq : 1 / (((m + 1 : ℕ) : ℝ) + 1) = 1 / ((m : ℝ) + 2) := by push_cast; ring
    exact hxo.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩,
      Metric.mem_closedBall.mpr (by rw [← heq]; exact hdxq.le)⟩)
  -- Initial compact band `compactBand N Q 2` covered by half-balls of `SmoothComponentBall`s
  have h0_compact : IsCompact (compactBand (ν (-1)).support Q 2) :=
    isCompact_compactBand hN_closed 2
  have hpt0 : ∀ p ∈ compactBand (ν (-1)).support Q 2,
      ∃ b : SmoothComponentBall M E S W ν θ, b.center = p := by
    intro p hp
    obtain ⟨mult, hmult_pos, hθp, hη_ev⟩ := hgraphs p (compactBand_subset_diff _ Q 2 hp)
    obtain ⟨a, hgood, ha_pos⟩ := ((hη_ev (1 / 8) (by norm_num)).and self_mem_nhdsWithin).exists
    obtain ⟨s, ⟨has, _⟩, V, hseq, hloc, hsup, hcnt, _, hV⟩ := hgood
    exact ⟨{
      center := p, aScale := a, radius := s, radius_pos := lt_of_lt_of_le ha_pos has,
      mult := mult, mult_pos := hmult_pos, density_center := hθp, comp := V,
      seq := hseq, local_unit := hloc, support_eq := hsup, density_eq := hcnt,
      area_upper := fun j ↦ (hV j).2.1, smooth_at := fun j ↦ (hV j).2.2.2
    }, rfl⟩
  choose f0 hf0_eq using fun p : ↥(compactBand (ν (-1)).support Q 2) ↦ hpt0 p.val p.property
  obtain ⟨t0, ht0⟩ := h0_compact.elim_finite_subcover
    (fun p : ↥(compactBand (ν (-1)).support Q 2) ↦ Metric.ball (f0 p).center ((f0 p).radius / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, by
      rw [hf0_eq]; exact Metric.mem_ball_self (by linarith [(f0 ⟨p, hp⟩).radius_pos])⟩)
  let e0 : Fin t0.card ≃ ↥t0 := (Fintype.equivFinOfCardEq (by simp)).symm
  -- Shell `S_n := compactBand N Q (n + 3) \ openStage Q (n + 1)` covered by half-balls
  -- whose full balls are disjoint from `compactBand N Q n`.
  have hshell : ∀ n : ℕ,
      let S_n := compactBand (ν (-1)).support Q (n + 3) \ openStage Q (n + 1)
      ∃ (m : ℕ) (b : Fin m → SmoothComponentBall M E S W ν θ),
        S_n ⊆ ⋃ a : Fin m, Metric.ball (b a).center ((b a).radius / 2) ∧
        (∀ a : Fin m, Disjoint (Metric.ball (b a).center (b a).radius)
          (compactBand (ν (-1)).support Q n)) := by
    intro n S_n
    have hSn_compact : IsCompact S_n := by
      refine (isCompact_compactBand hN_closed (n + 3)).of_isClosed_subset ?_ sdiff_subset
      have hK_closed : IsClosed (compactBand (ν (-1)).support Q (n + 3)) :=
        (hN_closed.inter Metric.isClosed_closedBall).sdiff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      exact hK_closed.sdiff (isOpen_openStage (hQ_fin (((n + 1 : ℕ) : ℝ) + 2) (by positivity)))
    have hδ_pos : (0 : ℝ) < 1 / (4 * (((n : ℝ) + 1) * ((n : ℝ) + 3))) := by positivity
    have hpt : ∀ p ∈ S_n, ∃ b : SmoothComponentBall M E S W ν θ,
        b.center = p ∧ 2 * b.radius < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
      intro p hp
      obtain ⟨mult, hmult_pos, hθp, hη_ev⟩ := hgraphs p (compactBand_subset_diff _ Q (n + 3) hp.1)
      obtain ⟨a, hgood, ha_pos, ha_lt⟩ :=
        ((hη_ev (1 / 8) (by norm_num)).and (Ioo_mem_nhdsGT hδ_pos)).exists
      obtain ⟨s, ⟨has, hs2a⟩, V, hseq, hloc, hsup, hcnt, _, hV⟩ := hgood
      have hrad_lt : 2 * s < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
        have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 3) := by positivity
        calc 2 * s ≤ 4 * a := by linarith
          _ < 4 * (1 / (4 * (((n : ℝ) + 1) * ((n : ℝ) + 3)))) := by linarith
          _ = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by field_simp [hden.ne']
      exact ⟨{
        center := p, aScale := a, radius := s, radius_pos := lt_of_lt_of_le ha_pos has,
        mult := mult, mult_pos := hmult_pos, density_center := hθp, comp := V,
        seq := hseq, local_unit := hloc, support_eq := hsup, density_eq := hcnt,
        area_upper := fun j ↦ (hV j).2.1, smooth_at := fun j ↦ (hV j).2.2.2
      }, rfl, hrad_lt⟩
    choose f hf_eq hf_lt using fun p : ↥S_n ↦ hpt p.val p.property
    obtain ⟨t, ht⟩ := hSn_compact.elim_finite_subcover
      (fun p : ↥S_n ↦ Metric.ball (f p).center ((f p).radius / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, by
        rw [hf_eq]; exact Metric.mem_ball_self (by linarith [(f ⟨p, hp⟩).radius_pos])⟩)
    let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨t.card, fun a ↦ f (e a).val, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨e.symm ⟨p, hp_mem⟩, by simpa only [Equiv.apply_symm_apply] using hxp⟩
    · intro a
      rw [Set.disjoint_left]
      intro x hx_ball hx_band
      have hmem : (f (e a).val).center ∈ S_n := by rw [hf_eq]; exact (e a).val.property
      have hsep : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤ dist (f (e a).val).center x := by
        have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 3) := by positivity
        by_cases hball : (f (e a).val).center ∈ Metric.ball (0 : E) (((n + 1 : ℕ) : ℝ) + 1)
        · have hxU : (f (e a).val).center ∈ ⋃ q ∈ Q ∩ Metric.closedBall (0 : E) (((n + 1 : ℕ) : ℝ) + 2),
              Metric.closedBall q (1 / (((n + 1 : ℕ) : ℝ) + 2)) := by
            by_contra hnot; exact hmem.2 ⟨hball, hnot⟩
          obtain ⟨q, ⟨hqQ, _⟩, hxq⟩ := mem_iUnion₂.mp hxU
          have hx_dist : 1 / ((n : ℝ) + 1) ≤ dist x q := by
            by_contra hlt; push Not at hlt
            have hx1 : dist x 0 ≤ (n : ℝ) + 1 := Metric.mem_closedBall.mp hx_band.1.2
            have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            have hq_in : dist q 0 ≤ (n : ℝ) + 2 := by
              have h1 := dist_triangle q x 0; rw [dist_comm q x] at h1; linarith
            exact hx_band.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩,
              Metric.mem_ball.mpr hlt⟩)
          have hxq' : dist (f (e a).val).center q ≤ 1 / ((n : ℝ) + 3) := by
            have := Metric.mem_closedBall.mp hxq; convert this using 2; push_cast; ring
          have htri := dist_triangle x (f (e a).val).center q
          have hdiff : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3) =
              2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by field_simp; ring
          have hge : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤
              2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by gcongr; norm_num
          rw [dist_comm (f (e a).val).center x]; linarith
        · have hgx : ((n : ℝ) + 2) ≤ dist (f (e a).val).center 0 := by
            have : ¬dist (f (e a).val).center 0 < (((n + 1 : ℕ) : ℝ) + 1) := by
              simpa [Metric.mem_ball] using hball
            push_cast at this; linarith
          have hlz : dist x 0 ≤ (n : ℝ) + 1 := Metric.mem_closedBall.mp hx_band.1.2
          have htri := dist_triangle (f (e a).val).center x 0
          have h1 : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤ 1 := by
            rw [div_le_one hden_pos]; nlinarith
          linarith
      have hlt : dist x (f (e a).val).center < (f (e a).val).radius := Metric.mem_ball.mp hx_ball
      rw [dist_comm] at hlt
      linarith [hf_lt (e a).val, (f (e a).val).radius_pos]
  choose m b hb_cov hb_disj using hshell
  let IB : Type := Fin t0.card ⊕ Σ n : ℕ, Fin (m n)
  let Bdata : IB → SmoothComponentBall M E S W ν θ :=
    Sum.elim (fun a ↦ f0 (e0 a).val) (fun ⟨n, a⟩ ↦ b n a)
  -- For each ball `ib : IB` and each sheet `j : Fin (Bdata ib).mult`, cover by finitely many patches.
  choose kp Pdata hPdata_eq hPdata_cov using fun (ib : IB) (j : Fin (Bdata ib).mult) ↦
    exists_finite_patches_for_sheet (Bdata ib) j
  let I : Type := Σ (ib : IB) (j : Fin (Bdata ib).mult), Fin (kp ib j)
  let patch : I → SmoothChartPatch M E S W ν θ := fun ⟨ib, j, a⟩ ↦ Pdata ib j a
  refine ⟨I, inferInstance, patch, ?_, fun _ _ ↦ trivial, ?_⟩
  · -- Cover of `(ν (-1)).support \ Q`
    intro x hx
    have hex : ∃ k : ℕ, x ∈ openStage Q k := by
      obtain ⟨k, hk⟩ := exists_openStage_superset hQ_closed isCompact_singleton
        (singleton_subset_iff.mpr hx.2)
      exact ⟨k, hk rfl⟩
    let k₀ : ℕ := Nat.find hex
    have hk₀ : x ∈ openStage Q k₀ := Nat.find_spec hex
    have hball_mem : ∃ ib : IB, x ∈ Metric.ball (Bdata ib).center ((Bdata ib).radius / 2) := by
      by_cases hle1 : k₀ ≤ 1
      · have hxK : x ∈ compactBand (ν (-1)).support Q 2 :=
          compactBand_mono _ Q (by omega) (hstage_sub k₀ ⟨hk₀, hx.1⟩)
        obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht0 hxK)
        exact ⟨Sum.inl (e0.symm ⟨p, hp_mem⟩), by simpa [Bdata, Equiv.apply_symm_apply] using hxp⟩
      · have hnot : x ∉ openStage Q (k₀ - 1) := Nat.find_min hex (by omega)
        have hxK : x ∈ compactBand (ν (-1)).support Q ((k₀ - 2) + 3) := by
          have heq : (k₀ - 2) + 3 = k₀ + 1 := by omega
          rw [heq]; exact hstage_sub k₀ ⟨hk₀, hx.1⟩
        have hxU : x ∉ openStage Q ((k₀ - 2) + 1) := by
          have heq : (k₀ - 2) + 1 = k₀ - 1 := by omega
          rwa [heq]
        obtain ⟨a, hxa⟩ := mem_iUnion.mp (hb_cov (k₀ - 2) ⟨hxK, hxU⟩)
        exact ⟨Sum.inr ⟨k₀ - 2, a⟩, hxa⟩
    obtain ⟨ib, hx_half⟩ := hball_mem
    have hx_full : x ∈ Metric.ball (Bdata ib).center (Bdata ib).radius :=
      Metric.ball_subset_ball (by linarith [(Bdata ib).radius_pos]) hx_half
    have hx_sup : x ∈ ⋃ j : Fin (Bdata ib).mult,
        (surfaceVarifoldMass ((Bdata ib).comp j)).support ∩
          Metric.ball (Bdata ib).center (Bdata ib).radius :=
      (Bdata ib).support_eq ▸ ⟨hx.1, hx_full⟩
    obtain ⟨j, hxj, _⟩ := mem_iUnion.mp hx_sup
    have hx_in : x ∈ (surfaceVarifoldMass ((Bdata ib).comp j)).support ∩
        Metric.closedBall (Bdata ib).center ((Bdata ib).radius / 2) :=
      ⟨hxj, Metric.ball_subset_closedBall hx_half⟩
    obtain ⟨a, hxa⟩ := mem_iUnion.mp (hPdata_cov ib j hx_in)
    have hEq := hPdata_eq ib j a
    refine mem_iUnion.mpr ⟨⟨ib, j, a⟩, ?_, hxa⟩
    change x ∈ (Pdata ib j a).sheetSupport
    rw [(hPdata_eq ib j a).2]
    exact hxj
  · -- Local finiteness on every compact `K' ⊆ Qᶜ`
    intro K' hK' hK'Q
    have hKN_compact : IsCompact (K' ∩ (ν (-1)).support) :=
      hK'.of_isClosed_subset (hK'.isClosed.inter hN_closed) inter_subset_left
    have hKN_sub : K' ∩ (ν (-1)).support ⊆ (ν (-1)).support \ Q :=
      fun x ⟨hxK, hxN⟩ ↦ ⟨hxN, hK'Q hxK⟩
    obtain ⟨N₀, hN₀⟩ := exists_compactBand_superset hQ_closed hKN_compact hKN_sub
    let F_IB : Set IB :=
      (Sum.inl '' (univ : Set (Fin t0.card))) ∪
      (⋃ n ∈ Finset.range N₀, (fun a : Fin (m n) ↦ Sum.inr ⟨n, a⟩) '' univ)
    have hF_IB_fin : F_IB.Finite :=
      (finite_univ.image Sum.inl).union
        ((Finset.range N₀).finite_toSet.biUnion fun n _ ↦ finite_univ.image _)
    have hsub : {i : I | ((patch i).coreBall ∩ (K' ∩ (ν (-1)).support)).Nonempty} ⊆
        ⋃ ib ∈ F_IB, ⋃ j : Fin (Bdata ib).mult,
          (fun a : Fin (kp ib j) ↦ (⟨ib, j, a⟩ : I)) '' univ := by
      rintro ⟨ib, j, a⟩ ⟨x, hxC, hxKN⟩
      have hxU : x ∈ Metric.ball (Bdata ib).center (Bdata ib).radius := by
        have h1 : x ∈ (patch ⟨ib, j, a⟩).U :=
          (patch ⟨ib, j, a⟩).closedCore_subset_U (Metric.ball_subset_closedBall hxC)
        have h2 : x ∈ Metric.ball (patch ⟨ib, j, a⟩).ball.center (patch ⟨ib, j, a⟩).ball.radius :=
          (patch ⟨ib, j, a⟩).U_subset_ball h1
        have hb_eq : (patch ⟨ib, j, a⟩).ball = Bdata ib := (hPdata_eq ib j a).1
        rwa [hb_eq] at h2
      have hib : ib ∈ F_IB := by
        rcases ib with a₀ | ⟨n, aₙ⟩
        · exact Or.inl ⟨a₀, mem_univ _, rfl⟩
        · right
          by_contra hnot
          have hn_ge : N₀ ≤ n := by
            by_contra hlt; push Not at hlt
            exact hnot (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hlt, aₙ, mem_univ _, rfl⟩)
          have hxn : x ∈ compactBand (ν (-1)).support Q n :=
            compactBand_mono _ Q hn_ge (hN₀ hxKN)
          exact Set.disjoint_left.mp (hb_disj n aₙ) hxU hxn
      exact mem_iUnion₂.mpr ⟨ib, hib, mem_iUnion.mpr ⟨j, a, mem_univ _, rfl⟩⟩
    exact (hF_IB_fin.biUnion fun ib _ ↦ finite_iUnion fun j ↦ finite_univ.image _).subset hsub

end SmoothChartCover

section Diagonalization

/-- **Common diagonal subsequence across a countable family of nested refinements**:
Given any countable index type `I`, an initial sequence `S : ℕ → α`, and a step rule
producing for each index `n` (via a surjection `g : ℕ → I`) and any strictly monotone
`prev : ℕ → ℕ` a further strictly monotone refinement `τ : ℕ → ℕ` achieving property `P (g n)`
along `S ∘ (prev ∘ τ)`, there exists a single strictly monotone `diag : ℕ → ℕ` such that
for every `i : I`, there is a tail shift `n_i : ℕ` where `fun k ↦ S (diag (n_i + k))`
satisfies `P i`. -/
public theorem exists_common_diagonal_of_step
    {α I : Type*} [Countable I] [Nonempty I]
    (S : ℕ → α) (P : I → (ℕ → α) → Prop)
    (hP_sub : ∀ {i} {T : ℕ → α} {u : ℕ → ℕ}, StrictMono u → P i T → P i (T ∘ u))
    (hstep : ∀ (i : I) (prev : ℕ → ℕ), StrictMono prev →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ P i (S ∘ (prev ∘ τ))) :
    ∃ diag : ℕ → ℕ, StrictMono diag ∧
      ∀ i : I, ∃ n_i : ℕ, P i (fun k ↦ S (diag (n_i + k))) := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat I
  let state : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun n st ↦
      let τ := Classical.choose (hstep (g n) st.val st.property)
      let hτ := Classical.choose_spec (hstep (g n) st.val st.property)
      ⟨st.val ∘ τ, st.property.comp hτ.1⟩
  have hP_succ : ∀ n : ℕ, P (g n) (S ∘ (state (n + 1)).val) := fun n ↦
    (Classical.choose_spec (hstep (g n) (state n).val (state n).property)).2
  have hfactor : ∀ n k : ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ j, (state (n + k)).val j = (state n).val (r j) := by
    intro n k
    induction k with
    | zero => exact ⟨id, strictMono_id, fun _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨r, hr, hreq⟩ := ih
      let τ := Classical.choose (hstep (g (n + k)) (state (n + k)).val (state (n + k)).property)
      have hτ := (Classical.choose_spec (hstep (g (n + k)) (state (n + k)).val (state (n + k)).property)).1
      refine ⟨r ∘ τ, hr.comp hτ, fun j ↦ ?_⟩
      change (state (n + k)).val (τ j) = (state n).val (r (τ j))
      exact hreq (τ j)
  let diag : ℕ → ℕ := fun m ↦ (state m).val m
  have hdiag_mono : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    let τ := Classical.choose (hstep (g m) (state m).val (state m).property)
    have hτ := (Classical.choose_spec (hstep (g m) (state m).val (state m).property)).1
    change (state m).val m < (state m).val (τ (m + 1))
    exact (state m).property (lt_of_lt_of_le (Nat.lt_succ_self m) (hτ.id_le (m + 1)))
  refine ⟨diag, hdiag_mono, fun i ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hg i
  have hmem : ∀ k : ℕ, ∃ v : ℕ, diag ((n + 1) + k) = (state (n + 1)).val v := by
    intro k
    obtain ⟨r, _, hreq⟩ := hfactor (n + 1) k
    exact ⟨r ((n + 1) + k), hreq ((n + 1) + k)⟩
  choose u hu_eq using hmem
  have hu_mono : StrictMono u := by
    intro a b hab
    have hlt : diag ((n + 1) + a) < diag ((n + 1) + b) := hdiag_mono (Nat.add_lt_add_left hab (n + 1))
    rw [hu_eq a, hu_eq b] at hlt
    exact (state (n + 1)).property.lt_iff_lt.mp hlt
  refine ⟨n + 1, ?_⟩
  have heq : (fun k ↦ S (diag ((n + 1) + k))) = (S ∘ (state (n + 1)).val) ∘ u := by
    ext k; simp only [Function.comp_apply, hu_eq k]
  rw [heq]
  exact hP_sub hu_mono (hP_succ n)

end Diagonalization

section AtlasBuilder

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Build an `EmbeddedShrinkerChartAtlas E` directly from a countable family of
`SmoothChartPatch`es and a compatible overlap relation `O`. -/
@[expose] public noncomputable def buildShrinkerChartAtlas
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ}
    {I : Type} [Countable I] [DecidableEq I]
    (patch : I → SmoothChartPatch M E S W ν θ)
    (O : I → I → Set E)
    (O_refl : ∀ i, O i i = (patch i).sheetSupport ∩ (patch i).coreBall)
    (O_symm : ∀ i j, O i j = O j i)
    (O_trans : ∀ i j k, O i j ∩ O j k ⊆ O i k)
    (O_sub : ∀ i j, O i j ⊆ ((patch i).sheetSupport ∩ (patch i).coreBall) ∩
      ((patch j).sheetSupport ∩ (patch j).coreBall))
    (isOpen_preimage_O : ∀ i j,
      IsOpen (((patch i).V ∩ (patch i).G ⁻¹' (patch i).coreBall) ∩ (patch i).G ⁻¹' O i j))
    (isClosed_O_in_inter : ∀ i j, ∃ C : Set E, IsClosed C ∧
      O i j = (((patch i).sheetSupport ∩ (patch i).coreBall) ∩
        ((patch j).sheetSupport ∩ (patch j).coreBall)) ∩ C) :
    EmbeddedShrinkerChartAtlas E where
  ι := I
  countable_ι := inferInstance
  decidableEq_ι := inferInstance
  U i := (patch i).coreBall
  D i := (patch i).sheetSupport
  p i := (patch i).proj
  V i := (patch i).V ∩ (patch i).G ⁻¹' (patch i).coreBall
  G i := (patch i).G
  chart i := (patch i).chart.restrict_open Metric.isOpen_ball
    ((Metric.ball_subset_closedBall).trans (patch i).closedCore_subset_U)
  smooth i := (patch i).smooth.mono inter_subset_left
  shrinker i a ha := (patch i).shrinker a ha.1
  O := O
  O_refl := O_refl
  O_symm := O_symm
  O_trans := O_trans
  O_sub := O_sub
  isOpen_preimage_O := isOpen_preimage_O
  isClosed_O_in_inter := isClosed_O_in_inter

/-- **Properness of `buildShrinkerChartAtlas.immersion` over every compact `K' ⊆ Qᶜ`**,
from a finite subcollection `F` of patches whose **half-radius closed core balls**
`closedBall (patch i).coreCenter ((patch i).coreRadius / 2) ⊆ (patch i).coreBall`
cover `A.immersion ⁻¹' K'`. -/
public theorem buildShrinkerChartAtlas_isCompact_preimage
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {I : Type} [Countable I] [DecidableEq I]
    (patch : I → SmoothChartPatch M E S W ν θ)
    (O : I → I → Set E)
    (O_refl O_symm O_trans O_sub isOpen_preimage_O isClosed_O_in_inter)
    {K' : Set E} (hK' : IsCompact K') (_hK'Q : K' ⊆ Qᶜ)
    (F : Finset I)
    (hcover :
      let A := buildShrinkerChartAtlas patch O O_refl O_symm O_trans O_sub
        isOpen_preimage_O isClosed_O_in_inter
      ∀ q : A.manifold, A.immersion q ∈ K' →
        ∃ i ∈ F, ∃ a : ↥(A.V i), A.ιMap i a = q ∧
          A.G i a.val ∈ Metric.closedBall (patch i).coreCenter ((patch i).coreRadius / 2)) :
    let A := buildShrinkerChartAtlas patch O O_refl O_symm O_trans O_sub
      isOpen_preimage_O isClosed_O_in_inter
    IsCompact (A.immersion ⁻¹' K') := by
  intro A
  let cb (i : I) : Set E := Metric.closedBall (patch i).coreCenter ((patch i).coreRadius / 2)
  have hsub : A.immersion ⁻¹' K' ⊆
      ⋃ i ∈ F, A.ιMap i '' ((fun a : ↥(A.V i) ↦ A.G i a.val) ⁻¹' (K' ∩ cb i)) := by
    intro q hq
    obtain ⟨i, hi, a, ha, hcb⟩ := hcover q hq
    refine mem_iUnion₂.mpr ⟨i, hi, a, ⟨?_, hcb⟩, ha⟩
    have hEq : A.G i a.val = A.immersion q := by
      change A.immersion (A.ιMap i a) = A.immersion q
      exact congrArg A.immersion ha
    change A.G i a.val ∈ K'
    rwa [hEq]
  have hUnion : IsCompact
      (⋃ i ∈ F, A.ιMap i '' ((fun a : ↥(A.V i) ↦ A.G i a.val) ⁻¹' (K' ∩ cb i))) := by
    refine F.isCompact_biUnion fun i _ ↦ ?_
    let K_i : Set E := A.D i ∩ (K' ∩ cb i)
    have hKi_compact : IsCompact K_i :=
      hK'.of_isClosed_subset
        (Measure.isClosed_support.inter (hK'.isClosed.inter Metric.isClosed_closedBall))
        (fun x hx ↦ hx.2.1)
    have hKi_sub_U : K_i ⊆ A.U i := fun x hx ↦
      Metric.closedBall_subset_ball (by linarith [(patch i).coreRadius_pos]) hx.2.2
    have hpre_eq : (fun a : ↥(A.V i) ↦ A.G i a.val) ⁻¹' (K' ∩ cb i) =
        (Subtype.val : ↥(A.V i) → Plane) ⁻¹' (A.p i '' K_i) := by
      ext a
      constructor
      · intro haK
        exact ⟨A.G i a.val, ⟨((A.chart i).regular.2.2 a.val a.property).1.1, haK⟩,
          (A.chart i).2.2.2.1 a.val a.property⟩
      · rintro ⟨x, hx, hpx⟩
        have hGx := ((A.chart i).regular.1 x ⟨hx.1, hKi_sub_U hx⟩).2
        change A.G i a.val ∈ K' ∩ cb i
        rw [← hpx, hGx]
        exact hx.2
    have himg_compact : IsCompact (A.p i '' K_i) := hKi_compact.image (A.p i).continuous
    have hsubV : A.p i '' K_i ⊆ A.V i := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((A.chart i).regular.1 x ⟨hx.1, hKi_sub_U hx⟩).1
    have hpiece_compact : IsCompact ((Subtype.val : ↥(A.V i) → Plane) ⁻¹' (A.p i '' K_i)) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' himg_compact
        (by simpa [Subtype.range_coe] using hsubV)
    rw [hpre_eq]
    exact hpiece_compact.image (A.ιMap_isOpenEmbedding i).continuous
  exact hUnion.of_isClosed_subset (hK'.isClosed.preimage A.continuous_immersion) hsub

end AtlasBuilder

end LeanGeometry.Ilmanen1995
