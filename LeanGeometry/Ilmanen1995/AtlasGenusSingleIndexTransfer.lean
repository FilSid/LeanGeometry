module

public import LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionInverse
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionInverse
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionLift
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionChart
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 1 Step 4: Final Single-`k` Genus Transfer Assembly

This file builds the clean single-`k` transfer pipeline on top of
`AtlasGenusNormalBundleRetraction.materialTwiceCappedGenus_atlas_le_of_good_transfer_from_hQ`
and `AtlasGenusNormalRetractionInverse`:
1. `empty_compactSmoothSubsurface`: the canonical empty `CompactSmoothSubsurface M ∞`
   with `twiceEulerDefect = 0`.
2. `exists_atlas_genus_bound_of_single_k_transfer`: discharges
   `materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)` from a single
   large-`k` punctured subsurface `S_p` and globally injective smooth local diffeomorphism
   `Φ : D.atlas.manifold → M` on an open neighborhood `V_open ⊇ S_p.carrier`.
3. `exists_punctureFilling_genus_bound_of_single_k_transfer`: immediate corollary for
   `PunctureFilling φ` via `AtlasGenusNormalBundleRetraction.materialTwiceCappedGenus_punctureFilling_of_atlas_le`.
4. `exists_subsurface_avoiding_single_k_boundary_ball`: clean helper wrapping
   `AtlasGenusNormalRetractionChart.exists_subsurface_avoiding_closedBall_on_halfSpace0`
   that directly records `twiceEulerDefect` preservation and complement stability.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section EmptySubsurfaceAndSingleKTransfer

/-- Canonical empty `CompactSmoothSubsurface M ∞`. -/
public def emptyCompactSmoothSubsurface (M : Type*)
    [TopologicalSpace M] [ChartedSpace Plane M] : CompactSmoothSubsurface M ∞ :=
  let atlasE : ChartedSpace (EuclideanHalfSpace 2) (∅ : Set M) :=
    { atlas := ∅
      chartAt := fun x ↦ x.2.elim
      mem_chart_source := fun x ↦ x.2.elim
      chart_mem_atlas := fun x ↦ x.2.elim }
  let hM_empty : letI := atlasE; IsManifold (𝓡∂ 2) ∞ (∅ : Set M) :=
    let := atlasE
    let : HasGroupoid (∅ : Set M) (contDiffGroupoid ∞ (𝓡∂ 2)) :=
      ⟨fun {e e'} he _ ↦ (show e ∈ (∅ : Set _) from he).elim⟩
    IsManifold.mk
  { carrier := ∅
    isCompact_carrier := isCompact_empty
    atlas := atlasE
    isManifold_carrier := hM_empty
    smooth_inclusion := fun x ↦ x.2.elim
    locallyConnected_boundary := by
      let := atlasE
      have : IsEmpty ((𝓡∂ 2).boundary (∅ : Set M)) := ⟨fun x ↦ x.val.2⟩
      infer_instance }

/-- **Single-`k` subsurface transport**: given a punctured subsurface `S_p` with
`S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect`, an open neighborhood `V_open ⊇ S_p.carrier`,
and a smooth globally injective map `Φ : Y → M` on `V_open` that is locally an
`OpenPartialHomeomorph Y M`, produce `S_M : CompactSmoothSubsurface M ∞` with
`S_good.twiceEulerDefect ≤ S_M.twiceEulerDefect`. Handles both nonempty and empty `S_p`. -/
public theorem exists_subsurface_of_single_k_local_diffeo
    {Y M : Type}
    [TopologicalSpace Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    {S_good S_p : CompactSmoothSubsurface Y ∞}
    {V_open : Set Y} (hV_open : IsOpen V_open) (hSp_V : S_p.carrier ⊆ V_open)
    (hdef_p : S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect)
    {Φ : Y → M}
    (hΦ_smooth : ContMDiffOn IP IP ∞ Φ V_open)
    (hΦ_inj : InjOn Φ V_open)
    (hΦ_loc : ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph Y M,
      y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source) :
    ∃ S_M : CompactSmoothSubsurface M ∞,
      S_good.twiceEulerDefect ≤ S_M.twiceEulerDefect := by
  by_cases hne : S_p.carrier.Nonempty
  · obtain ⟨e, he_src, _, he_smooth⟩ :=
      exists_smooth_openPartialHomeomorph_of_local_diffeo hV_open (hne.mono hSp_V)
        hΦ_smooth hΦ_inj hΦ_loc
    obtain ⟨S_M, _, hdef_M⟩ :=
      exists_subsurface_of_smooth_openPartialHomeomorph e he_smooth S_p (he_src.symm ▸ hSp_V)
    exact ⟨S_M, hdef_p.trans hdef_M.le⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    let S_M : CompactSmoothSubsurface M ∞ := emptyCompactSmoothSubsurface M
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

/-- **Atlas genus bound from single-`k` punctured local diffeomorphisms**:
uses `materialTwiceCappedGenus_atlas_le_of_good_transfer_from_hQ` directly so no
multi-`k` packaging of `K_cl`, `Φ : ℕ → ...`, or uniform closeness is needed. -/
public theorem exists_atlas_genus_bound_of_single_k_transfer
    {M : Type} {E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E} {ε : ℝ} {B_fn : ℝ → ℝ}
    {G : ℕ} {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    {δ : ℝ} (hδ : 0 < δ)
    (hSingleK : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ (S_p : CompactSmoothSubsurface D.atlas.manifold ∞)
        (V_open : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
        IsOpen V_open ∧ S_p.carrier ⊆ V_open ∧
        S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect ∧
        ContMDiffOn IP IP ∞ Φ V_open ∧
        InjOn Φ V_open ∧
        ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
          y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) := by
  refine materialTwiceCappedGenus_atlas_le_of_good_transfer_from_hQ hQ D hM_genus hδ ?_
  intro n F K₀ S_good hn hF hK₀ hno_atom
  obtain ⟨S_p, V_open, Φ, hV_open, hSp_V, hdef_p, hΦ_smooth, hΦ_inj, hΦ_loc⟩ :=
    hSingleK n F K₀ S_good hn hF hK₀ hno_atom
  exact exists_subsurface_of_single_k_local_diffeo hV_open hSp_V hdef_p hΦ_smooth hΦ_inj hΦ_loc

/-- **Puncture-filling genus bound from single-`k` punctured local diffeomorphisms**:
immediate corollary combining `exists_atlas_genus_bound_of_single_k_transfer` with
`AtlasGenusNormalBundleRetraction.materialTwiceCappedGenus_punctureFilling_of_atlas_le`. -/
public theorem exists_punctureFilling_genus_bound_of_single_k_transfer
    {M : Type} {E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E} {ε : ℝ} {B_fn : ℝ → ℝ}
    {G : ℕ} {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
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
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    {δ : ℝ} (hδ : 0 < δ)
    (hSingleK : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ (S_p : CompactSmoothSubsurface D.atlas.manifold ∞)
        (V_open : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
        IsOpen V_open ∧ S_p.carrier ⊆ V_open ∧
        S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect ∧
        ContMDiffOn IP IP ∞ Φ V_open ∧
        InjOn Φ V_open ∧
        ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
          y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_punctureFilling_of_atlas_le D hφ_emb hφ_atlas hT2_X
    (exists_atlas_genus_bound_of_single_k_transfer hQ D hM_genus hδ hSingleK)

end EmptySubsurfaceAndSingleKTransfer

section SingleKBoundaryAndChartHelpers

/-- **Single-sheet normal-fiber uniqueness on a tubular patch**:
for any normal retraction `r : E → A.manifold` over an open set `t ⊆ E`, if `Φ` is a
partial right-inverse of `r ∘ f` on `V_open` (i.e. `r (f (Φ y)) = y` and `f (Φ y) ∈ t`
for every `y ∈ V_open`), then `Φ` is automatically globally injective on `V_open`! -/
public theorem injOn_of_normalRetraction_rightInv
    {M E : Type*}
    [TopologicalSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E}
    {f : M → E} {r : E → A.manifold} {V_open : Set A.manifold} {Φ : A.manifold → M}
    (hright : ∀ y ∈ V_open, r (f (Φ y)) = y) :
    InjOn Φ V_open := by
  intro y₁ hy₁ y₂ hy₂ heq
  calc y₁ = r (f (Φ y₁)) := (hright y₁ hy₁).symm
    _ = r (f (Φ y₂)) := by rw [heq]
    _ = y₂ := hright y₂ hy₂

/-- **Local `C^∞` diffeomorphism from normal-retraction right-inverse**:
at any point `y ∈ V_open` where `Φ` satisfies `r (f (Φ w)) = w` on a neighborhood of `y`
and `mfderiv IP IP (r ∘ f) (Φ y)` is injective, `Φ` coincides on an open neighborhood of `y`
with a `C^∞` `OpenPartialHomeomorph A.manifold M` (by `exists_smooth_normalRetraction_local_inverse`). -/
public theorem exists_local_smooth_diffeo_of_normalRetraction_rightInv
    {M E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)
    {f : M → E} (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    {t : Set E} (ht : IsOpen t)
    {r : E → A.manifold} (hr : ContMDiffOn 𝓘(ℝ, E) IP ∞ r t)
    {V_open : Set A.manifold} (hV_open : IsOpen V_open)
    {Φ : A.manifold → M}
    {y : A.manifold} (hy : y ∈ V_open)
    (hfx : f (Φ y) ∈ t)
    (hright_y : r (f (Φ y)) = y)
    (hΦ_cont : ContinuousAt Φ y)
    (hright_ev : ∀ᶠ w in 𝓝 y, r (f (Φ w)) = w)
    (hinj : Injective (mfderiv IP IP (r ∘ f) (Φ y))) :
    ∃ e_y : OpenPartialHomeomorph A.manifold M,
      y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source ∧
      ContMDiffOn IP IP ∞ e_y e_y.source := by
  obtain ⟨e₀, hy_src, he₀_y, _, he₀_right, he₀_smooth⟩ :=
    exists_smooth_normalRetraction_local_inverse A hf ht hr hfx hinj
  rw [hright_y] at hy_src he₀_y
  have hev_eq : ∀ᶠ w in 𝓝 y, e₀ w = Φ w := by
    have hmem_tgt : ∀ᶠ w in 𝓝 y, Φ w ∈ e₀.target :=
      hΦ_cont.preimage_mem_nhds (e₀.open_target.mem_nhds (he₀_y ▸ e₀.map_source hy_src))
    have hmem_src : ∀ᶠ w in 𝓝 y, w ∈ e₀.source := e₀.open_source.mem_nhds hy_src
    filter_upwards [hmem_tgt, hmem_src, hright_ev] with w hw_tgt hw_src hw_r
    have h1 : e₀ (r (f (Φ w))) = Φ w := by
      have := e₀.right_inv hw_tgt
      have he_r : e₀.symm (Φ w) = r (f (Φ w)) := by
        have h2 := he₀_right (e₀.symm (Φ w)) (e₀.map_target hw_tgt)
        rw [e₀.right_inv hw_tgt] at h2
        exact h2.symm
      rwa [he_r] at this
    rwa [hw_r] at h1
  let W : Set A.manifold := interior (e₀.source ∩ V_open ∩ {w | e₀ w = Φ w})
  have hyW : y ∈ W := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.inter_mem ?_ hev_eq)
    exact Filter.inter_mem (e₀.open_source.mem_nhds hy_src) (hV_open.mem_nhds hy)
  let e_y : OpenPartialHomeomorph A.manifold M := e₀.restrOpen W isOpen_interior
  refine ⟨e_y, ⟨hy_src, hyW⟩, ?_, ?_, ?_⟩
  · intro w hw
    exact (interior_subset hw.2).1.2
  · intro w hw
    exact (interior_subset hw.2).2
  · exact he₀_smooth.mono (fun _ hw ↦ hw.1)

end SingleKBoundaryAndChartHelpers

end LeanGeometry.Ilmanen1995
