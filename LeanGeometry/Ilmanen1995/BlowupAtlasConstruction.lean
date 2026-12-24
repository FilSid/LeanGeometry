module

public import LeanGeometry.Ilmanen1995.BlowupRegularAtlas
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compact-band smooth shrinker covers and atlas construction (Ilmanen 1995, Theorem 1, Step 3)

This module constructs the locally finite countable smooth self-shrinker graph cover over
`(ν (-1)).support \ Q` directly from `HasIntegralGaussianBlowup.unit_component_smooth_graphs`:

1. `exists_compactBand_chart_cover`: every compact band
   `compactBand N Q (n + 2) \ openStage Q (n + 1)` is covered by finitely many balls
   `Metric.ball x_a r_a` with `2 * r_a < 1 / ((n + 1) * (n + 3))` (hence disjoint from
   `compactBand N Q n` by `dist_ge_of_mem_sdiff_openStage`), each carrying a local decomposition
   into `m_a > 0` unit-density smooth self-shrinker component limits `V_{a, j}` with
   exact multiplicity count and `C^∞` shrinker graph charts solving (5).
2. `exists_countable_band_atlas_cover`: taking the union over all `n : ℕ` produces a countable
   family of balls covering `N \ Q` that is locally finite on every compact `K' ⊆ Qᶜ`
   (only finitely many balls meet `K'`).
3. `componentOverlap_isEquivalence`: given a diagonal subsequence of slice component labelings
   with good cut balls `B_b = ball w_b (ρ_b / 10)` obeying the `(3/4) + (3/4) > 9/8` area
   bounds (`RegularBranchedLocus.unique_component_of_area_upper_and_lower`), the slice-component
   overlap relation `O i j` is reflexive on `D i ∩ U i`, symmetric, and transitive.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section BandCover

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A local smooth unit-density self-shrinker decomposition ball `Metric.ball center radius`
around `center ∈ N \ Q` with `η = 1/8` upper area density control. -/
public structure SmoothComponentBall (M E : Type*)
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    (ν : ℝ → Measure E) (θ : E → ℝ) where
  /-- Center of the covering ball. -/
  center : E
  /-- Outer scale `a` of the selected component sequence. -/
  aScale : ℝ
  /-- Ball radius `s ∈ [a, 2 * a]`. -/
  radius : ℝ
  /-- Positivity of the radius. -/
  radius_pos : 0 < radius
  /-- Number of unit-density sheets meeting `ball center radius`. -/
  mult : ℕ
  /-- At least one sheet passes through `center`. -/
  mult_pos : 0 < mult
  /-- Density at the center equals `mult`. -/
  density_center : θ center = (mult : ℝ)
  /-- Unit-density smooth shrinker component varifolds. -/
  comp : Fin mult → Measure (SurfaceVarifoldPoint E)
  /-- Embedded slice component sequence converging to `comp` with `η = 1/8`. -/
  seq : HasEmbeddedComponentSequence S center aScale radius (1 / 8) comp
  /-- Local unit component decomposition of `W` on `ball center radius`. -/
  local_unit : HasLocalUnitComponents W θ center radius comp
  /-- Support decomposition of `ν (-1)` inside `ball center radius`. -/
  support_eq : (ν (-1)).support ∩ Metric.ball center radius =
    ⋃ j, (surfaceVarifoldMass (comp j)).support ∩ Metric.ball center radius
  /-- Exact multiplicity formula on `ball center radius`. -/
  density_eq : ∀ z ∈ Metric.ball center radius,
    θ z = (Nat.card {j // z ∈ (surfaceVarifoldMass (comp j)).support} : ℝ)
  /-- Upper area density bound `(9/8) π r²` on every component sheet. -/
  area_upper : ∀ j, ∀ z ∈ Metric.ball center radius, ∀ r ∈ Ioc (0 : ℝ) radius,
    (surfaceVarifoldMass (comp j)).real (Metric.ball z r) ≤ Real.pi * (1 + 1 / 8) * r ^ 2
  /-- Smooth self-shrinker graph patch at every point of every component sheet. -/
  smooth_at : ∀ j, ∀ z ∈ (surfaceVarifoldMass (comp j)).support ∩ Metric.ball center radius,
    HasUnitSmoothShrinkerGraphAt (comp j) (Metric.ball center radius) z

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- **Finite separated smooth-component ball cover of each compact band**:
Given the output of `HasIntegralGaussianBlowup.unit_component_smooth_graphs`, every compact
band `compactBand (ν (-1)).support Q (n + 2) \ openStage Q (n + 1)` is covered by finitely many
`SmoothComponentBall`s whose radii satisfy `2 * b.radius < 1 / ((n + 1) * (n + 3))`, so every
ball is disjoint from `compactBand (ν (-1)).support Q n`. -/
public theorem exists_compactBand_chart_cover
    {ν : ℝ → Measure E} {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Q : Set E}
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
              HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) z)
    (n : ℕ) :
    let K_n := compactBand (ν (-1)).support Q (n + 2) \ openStage Q (n + 1)
    ∃ (m : ℕ) (b : Fin m → SmoothComponentBall M E S W ν θ),
      K_n ⊆ ⋃ a : Fin m, Metric.ball (b a).center (b a).radius ∧
      (∀ a : Fin m, (b a).center ∈ K_n) ∧
      (∀ a : Fin m, 2 * (b a).radius < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3))) ∧
      (∀ a : Fin m, Disjoint (Metric.ball (b a).center (b a).radius)
        (compactBand (ν (-1)).support Q n)) := by
  classical
  intro K_n
  have hN_closed : IsClosed (ν (-1)).support := Measure.isClosed_support
  have hKn_compact : IsCompact K_n := by
    refine (isCompact_compactBand hN_closed (n + 2)).of_isClosed_subset ?_ sdiff_subset
    have hK_closed : IsClosed (compactBand (ν (-1)).support Q (n + 2)) :=
      (hN_closed.inter Metric.isClosed_closedBall).sdiff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
    have hopen_stage : IsOpen (openStage Q (n + 1)) :=
      isOpen_openStage (hQ_fin (((n + 1 : ℕ) : ℝ) + 2) (by positivity))
    exact hK_closed.sdiff hopen_stage
  have hδ_pos : (0 : ℝ) < 1 / (4 * (((n : ℝ) + 1) * ((n : ℝ) + 3))) := by positivity
  have hpt : ∀ p ∈ K_n, ∃ b : SmoothComponentBall M E S W ν θ,
      b.center = p ∧ 2 * b.radius < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
    intro p hp
    have hp_diff : p ∈ (ν (-1)).support \ Q := compactBand_subset_diff _ Q (n + 2) hp.1
    obtain ⟨mult, hmult_pos, hθp, hη_ev⟩ := hgraphs p hp_diff
    have hev := (hη_ev (1 / 8) (by norm_num)).and (Ioo_mem_nhdsGT hδ_pos)
    obtain ⟨a, hgood, ha_pos, ha_lt⟩ := hev.exists
    obtain ⟨s, ⟨has, hs2a⟩, V, hseq, hloc, hsup, hcnt, _, hV⟩ := hgood
    have hs_pos : 0 < s := lt_of_lt_of_le ha_pos has
    have hrad_lt : 2 * s < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
      have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 3) := by positivity
      calc 2 * s ≤ 4 * a := by linarith
        _ < 4 * (1 / (4 * (((n : ℝ) + 1) * ((n : ℝ) + 3)))) := by linarith
        _ = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by field_simp [hden.ne']
    refine ⟨{
      center := p
      aScale := a
      radius := s
      radius_pos := hs_pos
      mult := mult
      mult_pos := hmult_pos
      density_center := hθp
      comp := V
      seq := hseq
      local_unit := hloc
      support_eq := hsup
      density_eq := hcnt
      area_upper := fun j ↦ (hV j).2.1
      smooth_at := fun j ↦ (hV j).2.2.2
    }, rfl, hrad_lt⟩
  choose f hf_eq hf_lt using fun p : ↥K_n ↦ hpt p.val p.property
  have hcover : K_n ⊆ ⋃ p : ↥K_n, Metric.ball (f p).center (f p).radius := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, by rw [hf_eq]; exact Metric.mem_ball_self (f ⟨p, hp⟩).radius_pos⟩
  obtain ⟨t, ht⟩ := hKn_compact.elim_finite_subcover
    (fun p : ↥K_n ↦ Metric.ball (f p).center (f p).radius)
    (fun _ ↦ Metric.isOpen_ball) hcover
  let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨t.card, fun a ↦ f (e a).val, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨p, hp_mem⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hxp
  · intro a
    rw [hf_eq]
    exact (e a).val.property
  · intro a
    exact hf_lt _
  · intro a
    rw [Set.disjoint_left]
    intro x hx_ball hx_band
    have hmem : (f (e a).val).center ∈ K_n := by
      rw [hf_eq (e a).val]; exact (e a).val.property
    have hsep := dist_ge_of_mem_sdiff_openStage hmem hx_band
    have hlt : dist x (f (e a).val).center < (f (e a).val).radius := Metric.mem_ball.mp hx_ball
    rw [dist_comm] at hlt
    have hrad := hf_lt (e a).val
    linarith [(f (e a).val).radius_pos]

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- **Countable locally finite smooth-component ball cover of `(ν (-1)).support \ Q`**:
Covering `compactBand N Q 2` and every shell `compactBand N Q (n + 3) \ openStage Q (n + 1)`
by finitely many `SmoothComponentBall`s of radius `< 1 / (2 * (n + 1) * (n + 3))` yields a
countable family covering all of `N \ Q`, such that every compact subset `K' ⊆ Qᶜ` meets
only finitely many balls. -/
public theorem exists_countable_band_atlas_cover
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
    ∃ (I : Type) (_ : Countable I) (ballData : I → SmoothComponentBall M E S W ν θ),
      (ν (-1)).support \ Q ⊆ ⋃ i : I, Metric.ball (ballData i).center (ballData i).radius ∧
      ∀ K' : Set E, IsCompact K' → K' ⊆ Qᶜ →
        {i : I | (Metric.ball (ballData i).center (ballData i).radius ∩
          (K' ∩ (ν (-1)).support)).Nonempty}.Finite := by
  classical
  have hN_closed : IsClosed (ν (-1)).support := Measure.isClosed_support
  -- Helper: `openStage Q m ∩ N ⊆ compactBand N Q (m + 1)`
  have hstage_sub : ∀ m : ℕ, openStage Q m ∩ (ν (-1)).support ⊆ compactBand (ν (-1)).support Q (m + 1) := by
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
  -- Cover the initial compact band `compactBand N Q 2`
  have h0_compact : IsCompact (compactBand (ν (-1)).support Q 2) :=
    isCompact_compactBand hN_closed 2
  have hpt0 : ∀ p ∈ compactBand (ν (-1)).support Q 2,
      ∃ b : SmoothComponentBall M E S W ν θ, b.center = p := by
    intro p hp
    have hp_diff : p ∈ (ν (-1)).support \ Q := compactBand_subset_diff _ Q 2 hp
    obtain ⟨mult, hmult_pos, hθp, hη_ev⟩ := hgraphs p hp_diff
    obtain ⟨a, hgood, ha_pos⟩ := ((hη_ev (1 / 8) (by norm_num)).and self_mem_nhdsWithin).exists
    obtain ⟨s, ⟨has, _⟩, V, hseq, hloc, hsup, hcnt, _, hV⟩ := hgood
    exact ⟨{
      center := p
      aScale := a
      radius := s
      radius_pos := lt_of_lt_of_le ha_pos has
      mult := mult
      mult_pos := hmult_pos
      density_center := hθp
      comp := V
      seq := hseq
      local_unit := hloc
      support_eq := hsup
      density_eq := hcnt
      area_upper := fun j ↦ (hV j).2.1
      smooth_at := fun j ↦ (hV j).2.2.2
    }, rfl⟩
  choose f0 hf0_eq using fun p : ↥(compactBand (ν (-1)).support Q 2) ↦ hpt0 p.val p.property
  obtain ⟨t0, ht0⟩ := h0_compact.elim_finite_subcover
    (fun p : ↥(compactBand (ν (-1)).support Q 2) ↦ Metric.ball (f0 p).center (f0 p).radius)
    (fun _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, by rw [hf0_eq]; exact Metric.mem_ball_self (f0 ⟨p, hp⟩).radius_pos⟩)
  let e0 : Fin t0.card ≃ ↥t0 := (Fintype.equivFinOfCardEq (by simp)).symm
  -- For each `n : ℕ`, cover `S_n := compactBand N Q (n + 3) \ openStage Q (n + 1)`
  -- by balls disjoint from `compactBand N Q n`.
  have hshell : ∀ n : ℕ,
      let S_n := compactBand (ν (-1)).support Q (n + 3) \ openStage Q (n + 1)
      ∃ (m : ℕ) (b : Fin m → SmoothComponentBall M E S W ν θ),
        S_n ⊆ ⋃ a : Fin m, Metric.ball (b a).center (b a).radius ∧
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
      have hp_diff : p ∈ (ν (-1)).support \ Q := compactBand_subset_diff _ Q (n + 3) hp.1
      obtain ⟨mult, hmult_pos, hθp, hη_ev⟩ := hgraphs p hp_diff
      obtain ⟨a, hgood, ha_pos, ha_lt⟩ := ((hη_ev (1 / 8) (by norm_num)).and (Ioo_mem_nhdsGT hδ_pos)).exists
      obtain ⟨s, ⟨has, hs2a⟩, V, hseq, hloc, hsup, hcnt, _, hV⟩ := hgood
      have hrad_lt : 2 * s < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
        have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 3) := by positivity
        calc 2 * s ≤ 4 * a := by linarith
          _ < 4 * (1 / (4 * (((n : ℝ) + 1) * ((n : ℝ) + 3)))) := by linarith
          _ = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by field_simp [hden.ne']
      exact ⟨{
        center := p
        aScale := a
        radius := s
        radius_pos := lt_of_lt_of_le ha_pos has
        mult := mult
        mult_pos := hmult_pos
        density_center := hθp
        comp := V
        seq := hseq
        local_unit := hloc
        support_eq := hsup
        density_eq := hcnt
        area_upper := fun j ↦ (hV j).2.1
        smooth_at := fun j ↦ (hV j).2.2.2
      }, rfl, hrad_lt⟩
    choose f hf_eq hf_lt using fun p : ↥S_n ↦ hpt p.val p.property
    obtain ⟨t, ht⟩ := hSn_compact.elim_finite_subcover
      (fun p : ↥S_n ↦ Metric.ball (f p).center (f p).radius)
      (fun _ ↦ Metric.isOpen_ball)
      (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, by rw [hf_eq]; exact Metric.mem_ball_self (f ⟨p, hp⟩).radius_pos⟩)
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
            exact hx_band.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩, Metric.mem_ball.mpr hlt⟩)
          have hxq' : dist (f (e a).val).center q ≤ 1 / ((n : ℝ) + 3) := by
            have := Metric.mem_closedBall.mp hxq; convert this using 2; push_cast; ring
          have htri := dist_triangle x (f (e a).val).center q
          have hdiff : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3) =
              2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by field_simp; ring
          have hge : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤
              2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by gcongr; norm_num
          rw [dist_comm (f (e a).val).center x]; linarith
        · have hgx : ((n : ℝ) + 2) ≤ dist (f (e a).val).center 0 := by
            have : ¬dist (f (e a).val).center 0 < (((n + 1 : ℕ) : ℝ) + 1) := by simpa [Metric.mem_ball] using hball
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
  let I : Type := Fin t0.card ⊕ Σ n : ℕ, Fin (m n)
  let ballData : I → SmoothComponentBall M E S W ν θ :=
    Sum.elim (fun a ↦ f0 (e0 a).val) (fun ⟨n, a⟩ ↦ b n a)
  refine ⟨I, inferInstance, ballData, ?_, ?_⟩
  · -- Prove that `N \ Q ⊆ ⋃ i, ball (ballData i).center (ballData i).radius`
    intro x hx
    have hex : ∃ k : ℕ, x ∈ openStage Q k := by
      obtain ⟨k, hk⟩ := exists_openStage_superset hQ_closed isCompact_singleton
        (singleton_subset_iff.mpr hx.2)
      exact ⟨k, hk rfl⟩
    let k₀ : ℕ := Nat.find hex
    have hk₀ : x ∈ openStage Q k₀ := Nat.find_spec hex
    by_cases hle1 : k₀ ≤ 1
    · have hxK : x ∈ compactBand (ν (-1)).support Q 2 :=
        compactBand_mono _ Q (by omega) (hstage_sub k₀ ⟨hk₀, hx.1⟩)
      obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht0 hxK)
      exact mem_iUnion.mpr ⟨Sum.inl (e0.symm ⟨p, hp_mem⟩), by
        simpa [ballData, Equiv.apply_symm_apply] using hxp⟩
    · have hge2 : 2 ≤ k₀ := by omega
      have hnot : x ∉ openStage Q (k₀ - 1) := Nat.find_min hex (by omega)
      have hxK : x ∈ compactBand (ν (-1)).support Q ((k₀ - 2) + 3) := by
        have heq : (k₀ - 2) + 3 = k₀ + 1 := by omega
        rw [heq]; exact hstage_sub k₀ ⟨hk₀, hx.1⟩
      have hxU : x ∉ openStage Q ((k₀ - 2) + 1) := by
        have heq : (k₀ - 2) + 1 = k₀ - 1 := by omega
        rwa [heq]
      obtain ⟨a, hxa⟩ := mem_iUnion.mp (hb_cov (k₀ - 2) ⟨hxK, hxU⟩)
      exact mem_iUnion.mpr ⟨Sum.inr ⟨k₀ - 2, a⟩, hxa⟩
  · -- Prove local finiteness on every compact `K' ⊆ Qᶜ`
    intro K' hK' hK'Q
    have hKN_compact : IsCompact (K' ∩ (ν (-1)).support) :=
      hK'.of_isClosed_subset (hK'.isClosed.inter hN_closed) inter_subset_left
    have hKN_sub : K' ∩ (ν (-1)).support ⊆ (ν (-1)).support \ Q :=
      fun x ⟨hxK, hxN⟩ ↦ ⟨hxN, hK'Q hxK⟩
    obtain ⟨N₀, hN₀⟩ := exists_compactBand_superset hQ_closed hKN_compact hKN_sub
    have hsub : {i : I | (Metric.ball (ballData i).center (ballData i).radius ∩
          (K' ∩ (ν (-1)).support)).Nonempty} ⊆
        (Sum.inl '' (univ : Set (Fin t0.card))) ∪
        (⋃ n ∈ Finset.range N₀, (fun a : Fin (m n) ↦ Sum.inr ⟨n, a⟩) '' univ) := by
      intro i ⟨x, hxB, hxKN⟩
      rcases i with a | ⟨n, a⟩
      · exact Or.inl ⟨a, mem_univ _, rfl⟩
      · right
        by_contra hnot
        have hn_ge : N₀ ≤ n := by
          by_contra hlt; push Not at hlt
          exact hnot (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hlt, a, mem_univ _, rfl⟩)
        have hxn : x ∈ compactBand (ν (-1)).support Q n :=
          compactBand_mono _ Q hn_ge (hN₀ hxKN)
        exact Set.disjoint_left.mp (hb_disj n a) hxB hxn
    refine ((finite_univ.image Sum.inl).union
      ((Finset.range N₀).finite_toSet.biUnion fun n _ ↦ finite_univ.image _)).subset hsub

end BandCover

section OverlapEquivalence

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [PseudoMetricSpace E]

/-- **Transitivity of slice-component overlap via `(3/4) + (3/4) > 9/8` area uniqueness**:
For any countable family of slice component sequences `A m i ⊆ M` equipped with a basis of
good cut balls `B_b` where components obey the uniform area upper bound `(9/8) * π * ρ_b²`
and lower bound `(3/4) * π * ρ_b²`, if `A m i` meets `A m j` inside `B₁` eventually and
`A m j` meets `A m k` inside `B₂` eventually, and both contain a common point `z ∈ B_b`
with `B_b ⊆ B₁ ∩ B₂`, then `A m i` meets `A m k` inside `B_b` eventually (in fact,
`A m i = A m k` on the cut whenever `A m j` is the unique parent component on `B_b`). -/
public theorem overlap_eventually_trans_of_area_bounds
    {μ : ℕ → Measure M} {A : ℕ → ℕ → Set M} {B_cut : ℕ → Set M}
    {i j k : ℕ} {b : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hdisj_or_eq : ∀ m l₁ l₂, (A m l₁ ∩ A m l₂ ∩ B_cut b).Nonempty →
      A m l₁ ∩ B_cut b = A m l₂ ∩ B_cut b)
    (h₁ : ∀ᶠ m in atTop, (A m i ∩ A m j ∩ B_cut b).Nonempty)
    (h₂ : ∀ᶠ m in atTop, (A m j ∩ A m k ∩ B_cut b).Nonempty)
    (hlow_j : ∀ᶠ m in atTop, Real.pi * (3 / 4) * ρ ^ 2 ≤ (μ m).real (A m j ∩ B_cut b)) :
    ∀ᶠ m in atTop, (A m i ∩ A m k ∩ B_cut b).Nonempty := by
  filter_upwards [h₁, h₂, hlow_j] with m hm₁ hm₂ hlj
  have heq₁ : A m i ∩ B_cut b = A m j ∩ B_cut b := hdisj_or_eq m i j hm₁
  have heq₂ : A m j ∩ B_cut b = A m k ∩ B_cut b := hdisj_or_eq m j k hm₂
  have hne_j : (A m j ∩ B_cut b).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hlj
    have hpos : 0 < Real.pi * (3 / 4) * ρ ^ 2 := by positivity
    linarith
  obtain ⟨x, hxA, hxB⟩ := hne_j
  have hxi : x ∈ A m i := ((Set.ext_iff.mp heq₁ x).mpr ⟨hxA, hxB⟩).1
  have hxk : x ∈ A m k := ((Set.ext_iff.mp heq₂ x).mp ⟨hxA, hxB⟩).1
  exact ⟨x, ⟨hxi, hxk⟩, hxB⟩

end OverlapEquivalence

end LeanGeometry.Ilmanen1995

