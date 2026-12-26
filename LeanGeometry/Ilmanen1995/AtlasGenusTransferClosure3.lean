module

public import LeanGeometry.Ilmanen1995.AtlasGenusTransferClosure2
public import LeanGeometry.Ilmanen1995.BlowupAtlasLemma12
public import LeanGeometry.Ilmanen1995.SelectedGaussProjectionCovers
public import TauCeti.Geometry.Manifold.TubularNeighborhood.LocalInverse

/-! # Unconditional atlas genus transfer hooks, moving-normal retractions & puncture-filling closure
(Ilmanen 1995, Theorem 1, Step 4)

This module closes the remaining structural wiring around `AtlasGenusTransferClosure2`,
`BlowupChartAtlasOverlap.UnconditionalShrinkerAtlasData`, `SelectedGaussProjectionCovers`,
`TauCeti.exists_contMDiffOn_normalRetraction`, and `PunctureRemovalInteriorClosure3`:

1. `hasSelectedGaussProjectionCovers_of_atlas`: extracts
   `HasSelectedGaussProjectionCovers S Λ C (D.atlas.immersion y) (ENNReal.ofReal (ε^2)) δ a b`
   at every point `y : D.atlas.manifold` directly from `hsel`, `hQ`, and `D.range_eq`
   (proving `Q' = Q` automatically from `HasCurvatureConcentrationSet`).
2. `exists_normalRetraction_atlas_immersion`: applies `TauCeti.exists_contMDiffOn_normalRetraction`
   directly to the global smooth immersion `A.immersion : A.manifold → E` (`A.contMDiff_immersion`,
   `A.injective_mfderiv_immersion`) to obtain a sheet-independent `C^∞` moving-normal local
   retraction `r : E → A.manifold` around any point `y₀ : A.manifold`.
3. `countable_atom_points_on_compact` & `countable_atom_preimage_on_compact`: positive-mass atoms
   of any locally finite Borel measure `Λ` on any compact subset of `D.atlas.manifold` have
   countable preimage under `D.atlas.immersion` (via `finite_atom_points_on_compact` and
   `immersion_fiber_finite`).
4. `materialTwiceCappedGenus_atlas_le_of_good_transfer_from_hQ`: discharges `hQ_closed`, `hQ_fin`,
   `hFiber`, `hStep`, and `hBdry_mono` unconditionally from `hQ` and `D`.
5. `materialTwiceCappedGenus_atlas_le_of_local_normal_lift_uncond`: discharges `hQ_closed`,
   `hQ_fin`, `hDisj` (directly from `D.O_compl_eventually_disjoint`), `hFiber`, `hStep`,
   `hBdry_mono`, global injectivity on compact neighborhoods, local-to-global smooth
   `OpenPartialHomeomorph` gluing, and smooth subsurface transport.
6. `materialTwiceCappedGenus_atlas_le_of_punctured_local_lift`: upgrades (5) to allow excising
   small bad seam disks at step `k` (`S_p` with `S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect`).
7. `materialTwiceCappedGenus_punctureFilling_of_atlas_le`: transfers
   `materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)` through
   `atlasChartedSpaceComplex D.atlas` and
   `PunctureRemovalInteriorClosure3.materialTwiceCappedGenus_punctureFilling_le` to obtain
   `@materialTwiceCappedGenus (PunctureFilling φ) _ pX ∞ (univ : Set (PunctureFilling φ)) ≤ (G : ℕ∞)`.
8. `materialTwiceCappedGenus_punctureFilling_le_of_good_transfer_from_hQ`,
   `materialTwiceCappedGenus_punctureFilling_le_of_local_normal_lift_uncond`, and
   `materialTwiceCappedGenus_punctureFilling_le_of_punctured_local_lift`: end-to-end
   `PunctureFilling φ` corollaries of (4), (5), and (6) with (7).
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section GaussCoversAndNormalRetraction

/-- Every point `y : D.atlas.manifold` admits `HasSelectedGaussProjectionCovers` at its image
`z = D.atlas.immersion y` with curvature threshold `ENNReal.ofReal (ε ^ 2)`, for any valid
tilt parameters `(δ, a, b)`. -/
public theorem hasSelectedGaussProjectionCovers_of_atlas
    {M : Type} {E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F_flow : ℝ × M → E} {ν : ℝ → Measure E} {σ : ℝ → Measure M} {y₀ : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}
    {k_seq t_seq : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {Λ : Measure E} {C : ℝ} {B_fn : ℝ → ℝ}
    {Q : Set E} {ε : ℝ}
    (hsel : HasGaussianBlowupSelection F_flow σ y₀ T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (hε : 0 < ε)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (y : D.atlas.manifold)
    {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a < b)
    (hTilt : 2 * Real.sqrt (b ^ 2 + 2 * δ * b) < 1) :
    HasSelectedGaussProjectionCovers S Λ C (D.atlas.immersion y) (ENNReal.ofReal (ε ^ 2)) δ a b := by
  obtain ⟨Q', hQ', hcov⟩ := hsel.2.2.2.2 ε hε
  have hQeq : Q' = Q := hQ'.1.trans hQ.1.symm
  have hy_mem : D.atlas.immersion y ∈ (ν (-1)).support \ Q' := by
    rw [hQeq, ← D.range_eq]
    exact mem_range_self y
  exact hcov (D.atlas.immersion y) hy_mem δ a b hδ ha hab hTilt

/-- Near any point `y₀ : A.manifold`, the smooth shrinker immersion `A.immersion` admits a `C^∞`
local moving-normal tubular retraction `r : E → A.manifold` defined on an open neighborhood `t` of
`A.immersion '' U` that recovers every point of `U` and has intrinsic normal displacement
`z - A.immersion (r z) ∈ TauCeti.normalSubspace IP A.immersion (r z)` everywhere on `t`. -/
public theorem exists_normalRetraction_atlas_immersion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) (y₀ : A.manifold) :
    ∃ U : Set A.manifold, IsOpen U ∧ y₀ ∈ U ∧
      ∃ t : Set E, IsOpen t ∧ A.immersion y₀ ∈ t ∧ A.immersion '' U ⊆ t ∧
        ∃ r : E → A.manifold, ContMDiffOn 𝓘(ℝ, E) IP ∞ r t ∧
          (∀ y ∈ U, r (A.immersion y) = y) ∧
          ∀ z ∈ t, r z ∈ U ∧ z - A.immersion (r z) ∈
            TauCeti.normalSubspace IP A.immersion (r z) := by
  have hadd : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have hsmooth : ContMDiff IP 𝓘(ℝ, E) (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) A.immersion := by
    rw [hadd]
    exact A.contMDiff_immersion
  have : IsManifold IP (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) A.manifold := by
    rw [hadd]
    infer_instance
  exact TauCeti.exists_contMDiffOn_normalRetraction (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
    hsmooth y₀ (A.injective_mfderiv_immersion y₀)
    (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))

end GaussCoversAndNormalRetraction

section CountableAtoms

/-- On any compact set `K ⊆ E`, for any locally finite Borel measure `Λ : Measure E`,
the set of positive-mass atoms `{z ∈ K | 0 < Λ {z}}` is countable. -/
public theorem countable_atom_points_on_compact
    {E : Type*} [PseudoMetricSpace E] [T1Space E] [MeasurableSpace E] [BorelSpace E]
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    {K : Set E} (hK : IsCompact K) :
    {z ∈ K | 0 < Λ {z}}.Countable := by
  have hsub : {z ∈ K | 0 < Λ {z}} ⊆
      ⋃ m : ℕ, {z ∈ K | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ Λ {z}} := by
    rintro z ⟨hzK, hpos⟩
    have hfin : Λ {z} ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (singleton_subset_iff.mpr hzK)) hK.measure_lt_top)
    have htr : 0 < (Λ {z}).toReal := ENNReal.toReal_pos hpos.ne' hfin
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt htr
    refine mem_iUnion.mpr ⟨m, hzK, ?_⟩
    calc ENNReal.ofReal (1 / ((m : ℝ) + 1))
        ≤ ENNReal.ofReal (Λ {z}).toReal := ENNReal.ofReal_le_ofReal hm.le
      _ = Λ {z} := ENNReal.ofReal_toReal hfin
  refine Set.Countable.mono hsub (Set.countable_iUnion fun m ↦ ?_)
  exact (finite_atom_points_on_compact hK (by positivity : 0 < 1 / ((m : ℝ) + 1))).countable

/-- For any compact `K ⊆ D.atlas.manifold` and locally finite Borel measure `Λ : Measure E`,
the preimage of all positive-mass atoms of `Λ` inside `K` is countable. -/
public theorem countable_atom_preimage_on_compact
    {M : Type} {E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ]
    {K : Set D.atlas.manifold} (hK : IsCompact K) :
    {y ∈ K | 0 < Λ {D.atlas.immersion y}}.Countable := by
  have hKc : IsCompact (D.atlas.immersion '' K) := hK.image D.atlas.continuous_immersion
  have hB : {z ∈ D.atlas.immersion '' K | 0 < Λ {z}}.Countable :=
    countable_atom_points_on_compact hKc
  have hsub : {y ∈ K | 0 < Λ {D.atlas.immersion y}} ⊆
      ⋃ z ∈ {z ∈ D.atlas.immersion '' K | 0 < Λ {z}}, D.atlas.immersion ⁻¹' {z} := by
    rintro y ⟨hyK, hpos⟩
    exact mem_iUnion₂.mpr ⟨D.atlas.immersion y, ⟨⟨y, hyK, rfl⟩, hpos⟩, rfl⟩
  refine Set.Countable.mono hsub (hB.biUnion fun z hz ↦ ?_)
  obtain ⟨⟨y, _, rfl⟩, _⟩ := hz
  have hz_reg : D.atlas.immersion y ∈ (ν (-1)).support \ Q :=
    D.range_eq ▸ mem_range_self y
  exact (immersion_fiber_finite D hz_reg).countable

end CountableAtoms

section UnconditionalDischargedReductions

variable {M : Type} {E : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
  {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E} {ε : ℝ} {B_fn : ℝ → ℝ}

omit [T2Space M] [IsManifold IP ∞ M] in
/-- **Atlas genus bound from `hGoodTransfer` alone** (all of `hQ_closed`, `hQ_fin`, `hFiber`,
`hStep`, and `hBdry_mono` discharged unconditionally from `hQ` and `D`). -/
public theorem materialTwiceCappedGenus_atlas_le_of_good_transfer_from_hQ
    {G : ℕ} {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    {δ : ℝ} (hδ : 0 < δ)
    (hGoodTransfer : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ S_M : CompactSmoothSubsurface M ∞, S_good.twiceEulerDefect ≤ S_M.twiceEulerDefect) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_atlas_le_of_good_transfer_uncond
    hQ.2.2.2.1 (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1) D hM_genus Λ hδ hGoodTransfer

omit [IsManifold IP ∞ M] in
/-- **Atlas genus bound from `hLocalLift` alone**: discharges `hQ_closed`, `hQ_fin`,
`hDisj` (directly from `D.O_compl_eventually_disjoint`), `hFiber`, `hStep`, `hBdry_mono`,
compact `K_cl × K_cl` global injectivity, local-to-global smooth `OpenPartialHomeomorph` gluing,
and smooth subsurface transport. -/
public theorem materialTwiceCappedGenus_atlas_le_of_local_normal_lift_uncond
    {G : ℕ} {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    {δ : ℝ} (hδ : 0 < δ)
    (hLocalLift : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ (V_open : Set D.atlas.manifold) (K_cl : Set D.atlas.manifold)
        (Φ : ℕ → D.atlas.manifold → M),
        IsOpen V_open ∧ IsCompact K_cl ∧
        S_good.carrier ⊆ V_open ∧ V_open ⊆ K_cl ∧
        (∀ᶠ k in atTop, ContMDiffOn IP IP ∞ (Φ k) V_open) ∧
        (∀ y ∈ K_cl, ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
          ∀ᶠ k in atTop, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
            U ⊆ e_y.source ∧ EqOn e_y (Φ k) e_y.source) ∧
        (∀ i, ∀ y ∈ K_cl ∩ range (D.atlas.ιMap i),
          ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
          ∀ᶠ k in atTop, ∀ w ∈ U, Φ k w ∈ D.compSet i k) ∧
        (∀ ε' > 0, ∀ᶠ k in atTop, ∀ y ∈ K_cl,
          dist ((S (D.diag k)).position (Φ k y)) (D.atlas.immersion y) < ε')) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_atlas_le_of_local_normal_lift
    hQ.2.2.2.1 (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1)
    D D.O_compl_eventually_disjoint hM_genus Λ hδ hLocalLift

omit [IsManifold IP ∞ M] in
/-- **Atlas genus bound from punctured local normal graphical lifts (seam-disk excision at step `k`)**:
Unconditionally discharges `hQ_closed`, `hQ_fin`, `hDisj` (`D.O_compl_eventually_disjoint`),
`hFiber`, `hStep`, `hBdry_mono`, compact `K_cl × K_cl` global injectivity, local-to-global smooth
`OpenPartialHomeomorph` gluing, and smooth subsurface transport, while permitting excision of
small bad seam disks (`S_p` depending on `k` with `S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect`). -/
public theorem materialTwiceCappedGenus_atlas_le_of_punctured_local_lift
    {G : ℕ} {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    {δ : ℝ} (hδ : 0 < δ)
    (hPuncturedLift : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ (K_cl : Set D.atlas.manifold) (Φ : ℕ → D.atlas.manifold → M),
        IsCompact K_cl ∧
        (∀ y ∈ K_cl, ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
          ∀ᶠ k in atTop, InjOn (Φ k) U) ∧
        (∀ i, ∀ y ∈ K_cl ∩ range (D.atlas.ιMap i),
          ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
          ∀ᶠ k in atTop, ∀ w ∈ U, Φ k w ∈ D.compSet i k) ∧
        (∀ ε' > 0, ∀ᶠ k in atTop, ∀ y ∈ K_cl,
          dist ((S (D.diag k)).position (Φ k y)) (D.atlas.immersion y) < ε') ∧
        (∀ᶠ k in atTop, ∃ (S_p : CompactSmoothSubsurface D.atlas.manifold ∞)
          (V_open : Set D.atlas.manifold),
          IsOpen V_open ∧ S_p.carrier ⊆ V_open ∧ V_open ⊆ K_cl ∧
          S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect ∧
          ContMDiffOn IP IP ∞ (Φ k) V_open ∧
          ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
            y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y (Φ k) e_y.source)) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) := by
  refine materialTwiceCappedGenus_atlas_le_of_good_transfer_from_hQ hQ D hM_genus hδ ?_
  intro n F K₀ S_good hn hF hK₀ hno_atom
  obtain ⟨K_cl, Φ, hK_cl, hLocInj, hInComp, hClose, hEvPunc⟩ :=
    hPuncturedLift n F K₀ S_good hn hF hK₀ hno_atom
  have hGlobalInj_ev : ∀ᶠ k in atTop, InjOn (Φ k) K_cl :=
    exists_global_injOn_of_disj_and_close D D.O_compl_eventually_disjoint hK_cl hLocInj hInComp hClose
  obtain ⟨k, hk_inj, S_p, V_open, hV_open, hSp_V, hV_K, hdef_p, hk_smooth, hk_loc⟩ :=
    (hGlobalInj_ev.and hEvPunc).exists
  by_cases hne : S_p.carrier.Nonempty
  · obtain ⟨e, he_src, _, he_smooth⟩ :=
      exists_smooth_openPartialHomeomorph_of_local_diffeo hV_open (hne.mono hSp_V)
        hk_smooth (hk_inj.mono hV_K) hk_loc
    obtain ⟨S_M, _, hdef_M⟩ :=
      exists_subsurface_of_smooth_openPartialHomeomorph e he_smooth S_p (he_src.symm ▸ hSp_V)
    exact ⟨S_M, hdef_p.trans hdef_M.le⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    let atlasE : ChartedSpace (EuclideanHalfSpace 2) (∅ : Set M) :=
      { atlas := ∅
        chartAt := fun x ↦ x.2.elim
        mem_chart_source := fun x ↦ x.2.elim
        chart_mem_atlas := fun x ↦ x.2.elim }
    have hM_empty : letI := atlasE; IsManifold (𝓡∂ 2) ∞ (∅ : Set M) :=
      let := atlasE
      let : HasGroupoid (∅ : Set M) (contDiffGroupoid ∞ (𝓡∂ 2)) :=
        ⟨fun {e e'} he _ ↦ (show e ∈ (∅ : Set _) from he).elim⟩
      IsManifold.mk
    let S_M : CompactSmoothSubsurface M ∞ :=
      { carrier := ∅
        isCompact_carrier := isCompact_empty
        atlas := atlasE
        isManifold_carrier := hM_empty
        smooth_inclusion := fun x ↦ x.2.elim
        locallyConnected_boundary := by
          let := atlasE
          have : IsEmpty ((𝓡∂ 2).boundary (∅ : Set M)) := ⟨fun x ↦ x.val.2⟩
          infer_instance }
    refine ⟨S_M, hdef_p.trans ?_⟩
    have : IsEmpty S_p.carrier := ⟨fun x ↦ Set.notMem_empty x.val (hne ▸ x.2)⟩
    have : IsEmpty S_p.boundary := ⟨fun x ↦ isEmptyElim x.val⟩
    have : IsEmpty S_M.carrier := ⟨fun x ↦ x.2⟩
    have : IsEmpty S_M.boundary := ⟨fun x ↦ x.val.2⟩
    have hC : Nat.card (ConnectedComponents S_p.carrier) =
        Nat.card (ConnectedComponents S_M.carrier) := by
      have : IsEmpty (ConnectedComponents S_p.carrier) :=
        ⟨fun c ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe c; isEmptyElim x⟩
      have : IsEmpty (ConnectedComponents S_M.carrier) :=
        ⟨fun c ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe c; isEmptyElim x⟩
      simp
    have hB : Nat.card (ConnectedComponents S_p.boundary) =
        Nat.card (ConnectedComponents S_M.boundary) := by
      have : IsEmpty (ConnectedComponents S_p.boundary) :=
        ⟨fun c ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe c; isEmptyElim x⟩
      have : IsEmpty (ConnectedComponents S_M.boundary) :=
        ⟨fun c ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe c; isEmptyElim x⟩
      simp
    let eEmpty : S_p.carrier ≃ₜ S_M.carrier :=
      { toFun := fun x ↦ isEmptyElim x
        invFun := fun y ↦ isEmptyElim y
        left_inv := fun x ↦ isEmptyElim x
        right_inv := fun y ↦ isEmptyElim y
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    have hχ : materialEulerCharacteristic S_p.carrier =
        materialEulerCharacteristic S_M.carrier :=
      materialEulerCharacteristic_congr eEmpty
    exact (by unfold CompactSmoothSubsurface.twiceEulerDefect; rw [hC, hB, hχ] :
      S_p.twiceEulerDefect = S_M.twiceEulerDefect).le

end UnconditionalDischargedReductions

section PunctureFillingClosure

/-- Round-trip equality: converting `ChartedSpace Plane Y` to `ℂ` and back to `Plane` via
`complexToPlaneCLE` recovers the exact original `ChartedSpace Plane Y`. -/
private theorem chartedSpacePlaneOfComplex_complexOfPlane_eq
    (Y : Type*) [TopologicalSpace Y] (cs : ChartedSpace Plane Y) :
    @chartedSpacePlaneOfComplex Y _ (@chartedSpaceComplexOfPlane Y _ cs) = cs := by
  have htrans : ∀ c : OpenPartialHomeomorph Y Plane,
      (c.trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).trans
        complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph = c := by
    intro c
    apply OpenPartialHomeomorph.toPartialEquiv_injective
    apply PartialEquiv.ext
    · intro x
      change complexToPlaneCLE (complexToPlaneCLE.symm (c x)) = c x
      exact complexToPlaneCLE.apply_symm_apply (c x)
    · intro p
      change c.symm (complexToPlaneCLE (complexToPlaneCLE.symm p)) = c.symm p
      exact congrArg c.symm (complexToPlaneCLE.apply_symm_apply p)
    · ext x
      simp [Homeomorph.toOpenPartialHomeomorph_source]
  have hcases : ∀ (c₁ c₂ : ChartedSpace Plane Y),
      c₁.atlas = c₂.atlas → c₁.chartAt = c₂.chartAt → c₁ = c₂ := by
    intro c₁ c₂ h1 h2
    cases c₁; cases c₂
    simp only at h1 h2
    subst h1; subst h2; rfl
  refine hcases _ _ ?_ ?_
  · ext d
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      dsimp only
      rw [htrans c]; exact hc
    · intro hd
      refine ⟨d.trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph,
        ⟨d, hd, rfl⟩, htrans d⟩
  · funext x
    exact htrans (cs.chartAt x)

/-- **Puncture-filling genus bound from the atlas genus bound**: combines
`materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)` directly with
`PunctureRemovalInteriorClosure3.materialTwiceCappedGenus_punctureFilling_le` for any smooth
punctured-disc end family `(φ, hφ_emb, hφ_atlas)` on
`(D.atlas.manifold, atlasChartedSpaceComplex D.atlas)`. -/
public theorem materialTwiceCappedGenus_punctureFilling_of_atlas_le
    {M : Type} {E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    [Nonempty D.atlas.manifold]
    {ι : Type} {φ : ι → 𝔻* → D.atlas.manifold}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold)
    (hT2_X :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      T2Space (PunctureFilling φ))
    {G : ℕ}
    (hAtlas_genus : materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  let _ : IsManifold IC ∞ D.atlas.manifold := atlasIsManifoldComplex D.atlas
  let _ : T2Space (PunctureFilling φ) := hT2_X
  have hY_genus :
      @materialTwiceCappedGenus D.atlas.manifold _
        (chartedSpacePlaneOfComplex D.atlas.manifold) ∞ (univ : Set D.atlas.manifold) ≤
        (G : ℕ∞) := by
    rw [show chartedSpacePlaneOfComplex D.atlas.manifold = D.atlas.instChartedSpaceManifold from
      chartedSpacePlaneOfComplex_complexOfPlane_eq D.atlas.manifold D.atlas.instChartedSpaceManifold]
    exact hAtlas_genus
  exact materialTwiceCappedGenus_punctureFilling_le hφ_emb hφ_atlas hY_genus

/-- **Puncture-filling genus bound from `hGoodTransfer` alone**. -/
public theorem materialTwiceCappedGenus_punctureFilling_le_of_good_transfer_from_hQ
    {M : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E} {ε : ℝ} {B_fn : ℝ → ℝ}
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] {δ : ℝ} {G : ℕ}
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    [Nonempty D.atlas.manifold]
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hδ : 0 < δ)
    (hGoodTransfer : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ S_M : CompactSmoothSubsurface M ∞, S_good.twiceEulerDefect ≤ S_M.twiceEulerDefect)
    {ι : Type} {φ : ι → 𝔻* → D.atlas.manifold}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold)
    (hT2_X :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      T2Space (PunctureFilling φ)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_punctureFilling_of_atlas_le D hφ_emb hφ_atlas hT2_X
    (materialTwiceCappedGenus_atlas_le_of_good_transfer_from_hQ hQ D hM_genus hδ hGoodTransfer)

/-- **Puncture-filling genus bound from `hLocalLift` alone** (with `hDisj` discharged
unconditionally via `D.O_compl_eventually_disjoint`). -/
public theorem materialTwiceCappedGenus_punctureFilling_le_of_local_normal_lift_uncond
    {M : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E} {ε : ℝ} {B_fn : ℝ → ℝ}
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] {δ : ℝ} {G : ℕ}
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    [Nonempty D.atlas.manifold]
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hδ : 0 < δ)
    (hLocalLift : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ (V_open : Set D.atlas.manifold) (K_cl : Set D.atlas.manifold)
        (Φ : ℕ → D.atlas.manifold → M),
        IsOpen V_open ∧ IsCompact K_cl ∧
        S_good.carrier ⊆ V_open ∧ V_open ⊆ K_cl ∧
        (∀ᶠ k in atTop, ContMDiffOn IP IP ∞ (Φ k) V_open) ∧
        (∀ y ∈ K_cl, ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
          ∀ᶠ k in atTop, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
            U ⊆ e_y.source ∧ EqOn e_y (Φ k) e_y.source) ∧
        (∀ i, ∀ y ∈ K_cl ∩ range (D.atlas.ιMap i),
          ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
          ∀ᶠ k in atTop, ∀ w ∈ U, Φ k w ∈ D.compSet i k) ∧
        (∀ ε' > 0, ∀ᶠ k in atTop, ∀ y ∈ K_cl,
          dist ((S (D.diag k)).position (Φ k y)) (D.atlas.immersion y) < ε'))
    {ι : Type} {φ : ι → 𝔻* → D.atlas.manifold}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold)
    (hT2_X :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      T2Space (PunctureFilling φ)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_punctureFilling_of_atlas_le D hφ_emb hφ_atlas hT2_X
    (materialTwiceCappedGenus_atlas_le_of_local_normal_lift_uncond hQ D hM_genus hδ hLocalLift)

/-- **Puncture-filling genus bound from punctured local normal graphical lifts** (seam-disk excision
at step `k`, with `hQ_closed`, `hQ_fin`, `hDisj`, `hFiber`, `hStep`, `hBdry_mono`, global
injectivity, local-to-global smooth `OpenPartialHomeomorph` gluing, and smooth subsurface transport
all discharged unconditionally). -/
public theorem materialTwiceCappedGenus_punctureFilling_le_of_punctured_local_lift
    {M : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E} {ε : ℝ} {B_fn : ℝ → ℝ}
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] {δ : ℝ} {G : ℕ}
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    [Nonempty D.atlas.manifold]
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hδ : 0 < δ)
    (hPuncturedLift : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ (K_cl : Set D.atlas.manifold) (Φ : ℕ → D.atlas.manifold → M),
        IsCompact K_cl ∧
        (∀ y ∈ K_cl, ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
          ∀ᶠ k in atTop, InjOn (Φ k) U) ∧
        (∀ i, ∀ y ∈ K_cl ∩ range (D.atlas.ιMap i),
          ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
          ∀ᶠ k in atTop, ∀ w ∈ U, Φ k w ∈ D.compSet i k) ∧
        (∀ ε' > 0, ∀ᶠ k in atTop, ∀ y ∈ K_cl,
          dist ((S (D.diag k)).position (Φ k y)) (D.atlas.immersion y) < ε') ∧
        (∀ᶠ k in atTop, ∃ (S_p : CompactSmoothSubsurface D.atlas.manifold ∞)
          (V_open : Set D.atlas.manifold),
          IsOpen V_open ∧ S_p.carrier ⊆ V_open ∧ V_open ⊆ K_cl ∧
          S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect ∧
          ContMDiffOn IP IP ∞ (Φ k) V_open ∧
          ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
            y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y (Φ k) e_y.source))
    {ι : Type} {φ : ι → 𝔻* → D.atlas.manifold}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold)
    (hT2_X :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      T2Space (PunctureFilling φ)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_punctureFilling_of_atlas_le D hφ_emb hφ_atlas hT2_X
    (materialTwiceCappedGenus_atlas_le_of_punctured_local_lift hQ D hM_genus hδ hPuncturedLift)

end PunctureFillingClosure

end LeanGeometry.Ilmanen1995
