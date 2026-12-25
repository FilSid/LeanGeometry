module

public import LeanGeometry.Ilmanen1995.AtlasGenusTransferClosure
public import LeanGeometry.Ilmanen1995.PunctureRemovalInteriorClosure3

/-! # Unconditional atlas fiber finiteness, atom excision, smooth lift transport & genus transfer
(Ilmanen 1995, Theorem 1, Step 4)

This module discharges `hFiber`, `hStep`, and `hBdry_mono` in
`AtlasGenusTransferClosure.materialTwiceCappedGenus_atlas_le_of_good_transfer`, builds the
smooth subsurface transport along a `C^∞` `OpenPartialHomeomorph`, and establishes the compact
`K_cl × K_cl` global injectivity and local-to-global smooth open-embedding gluing for the
atlas genus bound:
```lean
materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)
```

Main declarations:
1. `immersion_fiber_finite`: unconditional proof of `hFiber` from `D.atlas.fiberEquiv` and
   `D.fiber_finite`.
2. `exists_subsurface_excising_atom_points`: unconditional atom excision on `D.atlas.manifold`
   discharging `hFiber`, `hStep` (`exists_subsurface_excising_interior_point`), and `hBdry_mono`
   (`ambientBoundary_subset_of_carrier_subset`).
3. `materialTwiceCappedGenus_atlas_le_of_good_transfer_uncond`: discharges `hFiber`, `hStep`, and
   `hBdry_mono` in `materialTwiceCappedGenus_atlas_le_of_good_transfer`.
4. `exists_subsurface_of_smooth_openPartialHomeomorph`: transports any
   `S_Y : CompactSmoothSubsurface Y ∞` forward along a smooth `OpenPartialHomeomorph Y M`
   (`S_Y.carrier ⊆ e.source`), preserving `twiceEulerDefect` identically via
   `twiceEulerDefect_eq_of_boundary_preserving_homeomorph`.
5. `materialTwiceCappedGenus_atlas_le_of_smooth_openPartialHomeomorph`: reduces the atlas genus
   bound directly to producing a smooth `OpenPartialHomeomorph D.atlas.manifold M` containing
   `S_good.carrier` in its source.
6. `exists_global_injOn_of_disj_and_close`: compact `K_cl × K_cl` global injectivity from
   local injectivity, closeness to `D.atlas.immersion`, and `hDisj` (distinct sheets disjoint
   off `D.atlas.O i j`).
7. `exists_smooth_openPartialHomeomorph_of_local_diffeo`: upgrades a globally injective map
   `Φ : Y → M` on an open set `V_open` with local smooth inverses at every point of `V_open`
   into a smooth `OpenPartialHomeomorph Y M` with source `V_open`.
8. `materialTwiceCappedGenus_atlas_le_of_local_normal_lift`: end-to-end reduction discharging
   `hFiber`, `hStep`, `hBdry_mono`, global injectivity on compact neighborhoods, local-to-global
   smooth open-embedding gluing, and smooth subsurface transport.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section UnconditionalFiberAndExcision

variable {M : Type} {E : Type*}
  [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
  {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

/-- **Unconditional `hFiber`**: every regular point `z ∈ (ν (-1)).support \ Q` has finite fiber
`D.atlas.immersion ⁻¹' {z}` by `D.atlas.fiberEquiv` and `D.fiber_finite`. -/
public theorem immersion_fiber_finite
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {z : E} (hz : z ∈ (ν (-1)).support \ Q) :
    (D.atlas.immersion ⁻¹' {z}).Finite := by
  have : Finite {i : D.atlas.ι // z ∈ D.atlas.D i ∩ D.atlas.U i} :=
    (D.fiber_finite z hz).to_subtype
  have : Finite (Quotient (D.atlas.fiberSetoid z)) := Quotient.finite _
  have : Finite ↥(D.atlas.immersion ⁻¹' {z}) := Finite.of_equiv _ (D.atlas.fiberEquiv z).symm
  exact Set.toFinite _

/-- **Unconditional atom excision**: removes all preimages of `δ`-atoms of `Λ` in
`D.atlas.immersion '' S_sub.carrier` while preserving `twiceEulerDefect` (up to `≤`), discharging
`hFiber`, `hStep`, and `hBdry_mono` unconditionally. -/
public theorem exists_subsurface_excising_atom_points
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ] {δ : ℝ} (hδ : 0 < δ)
    (S_sub : CompactSmoothSubsurface D.atlas.manifold ∞) :
    ∃ S₁ : CompactSmoothSubsurface D.atlas.manifold ∞,
      S₁.carrier ⊆ S_sub.carrier ∧
      (∀ y ∈ S₁.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) ∧
      S_sub.twiceEulerDefect ≤ S₁.twiceEulerDefect :=
  exists_subsurface_excising_atom_points_of_step D
    (fun _ hz ↦ immersion_fiber_finite D hz)
    (fun T p hp avoid hp_avoid ↦
      exists_subsurface_excising_interior_point T p hp avoid hp_avoid)
    (fun T₀ T hsub ↦ ambientBoundary_subset_of_carrier_subset T₀ T hsub)
    Λ hδ S_sub

/-- **Atlas genus bound reduced solely to `hGoodTransfer`**:
discharges `hFiber`, `hStep`, and `hBdry_mono` unconditionally in
`AtlasGenusTransferClosure.materialTwiceCappedGenus_atlas_le_of_good_transfer`. -/
public theorem materialTwiceCappedGenus_atlas_le_of_good_transfer_uncond
    {G : ℕ}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ] {δ : ℝ} (hδ : 0 < δ)
    (hGoodTransfer : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ S_M : CompactSmoothSubsurface M ∞, S_good.twiceEulerDefect ≤ S_M.twiceEulerDefect) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_atlas_le_of_good_transfer
    hQ_closed hQ_fin D
    (fun _ hz ↦ immersion_fiber_finite D hz)
    hM_genus Λ hδ
    (fun T p hp avoid hp_avoid ↦
      exists_subsurface_excising_interior_point T p hp avoid hp_avoid)
    (fun T₀ T hsub ↦ ambientBoundary_subset_of_carrier_subset T₀ T hsub)
    hGoodTransfer

end UnconditionalFiberAndExcision

section SmoothSubsurfaceTransport

universe u

variable {Y M : Type u}
  [TopologicalSpace Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
  [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]

omit [IsManifold IP ∞ Y] [IsManifold IP ∞ M] in
/-- Push a `CompactSmoothSubsurface Y ∞` forward along a smooth `OpenPartialHomeomorph Y M`
whose source contains `S_Y.carrier`. The resulting subsurface `S_M` has carrier `e '' S_Y.carrier`
and satisfies `S_Y.twiceEulerDefect = S_M.twiceEulerDefect`. -/
public theorem exists_subsurface_of_smooth_openPartialHomeomorph
    (e : OpenPartialHomeomorph Y M)
    (he_smooth : ContMDiffOn IP IP ∞ e e.source)
    (S_Y : CompactSmoothSubsurface Y ∞)
    (hS_sub : S_Y.carrier ⊆ e.source) :
    ∃ S_M : CompactSmoothSubsurface M ∞,
      S_M.carrier = e '' S_Y.carrier ∧
      S_Y.twiceEulerDefect = S_M.twiceEulerDefect := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) S_Y.carrier := S_Y.atlas
  let _ : IsManifold (𝓡∂ 2) ∞ S_Y.carrier := S_Y.isManifold_carrier
  let carrierM : Set M := e '' S_Y.carrier
  have hcompM : IsCompact carrierM :=
    S_Y.isCompact_carrier.image_of_continuousOn (e.continuousOn.mono hS_sub)
  let eS_to : S_Y.carrier → carrierM := fun x ↦ ⟨e x.val, x.val, x.2, rfl⟩
  let eS_inv : carrierM → S_Y.carrier := fun y ↦
    ⟨e.symm y.val, by
      obtain ⟨x, hx, hxy⟩ := y.2
      have : e.symm y.val = x := by rw [← hxy, e.left_inv (hS_sub hx)]
      rwa [this]⟩
  have heS_cont : Continuous eS_to := by
    refine Continuous.subtype_mk ?_ _
    exact (e.continuousOn.mono hS_sub).comp_continuous continuous_subtype_val (fun x ↦ x.2)
  have hcarrierM_sub : carrierM ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hS_sub hx)
  have heS_inv_cont : Continuous eS_inv := by
    refine Continuous.subtype_mk ?_ _
    exact (e.continuousOn_symm.mono hcarrierM_sub).comp_continuous continuous_subtype_val
      (fun y ↦ y.2)
  let eS : S_Y.carrier ≃ₜ carrierM :=
    { toFun := eS_to
      invFun := eS_inv
      left_inv := fun x ↦ Subtype.ext (e.left_inv (hS_sub x.2))
      right_inv := fun y ↦ Subtype.ext <| by
        obtain ⟨x, hx, hxy⟩ := y.2
        change e (e.symm y.val) = y.val
        exact e.right_inv (hcarrierM_sub y.2)
      continuous_toFun := heS_cont
      continuous_invFun := heS_inv_cont }
  let pushChart (c : OpenPartialHomeomorph S_Y.carrier (EuclideanHalfSpace 2)) :
      OpenPartialHomeomorph carrierM (EuclideanHalfSpace 2) :=
    eS.symm.toOpenPartialHomeomorph.trans c
  let atlasM : ChartedSpace (EuclideanHalfSpace 2) carrierM :=
    { atlas := pushChart '' atlas (EuclideanHalfSpace 2) S_Y.carrier
      chartAt := fun y ↦ pushChart (chartAt (EuclideanHalfSpace 2) (eS.symm y))
      mem_chart_source := fun y ↦ by
        change y ∈ univ ∧ eS.symm y ∈ (chartAt (EuclideanHalfSpace 2) (eS.symm y)).source
        exact ⟨trivial, mem_chart_source _ _⟩
      chart_mem_atlas := fun y ↦
        ⟨chartAt (EuclideanHalfSpace 2) (eS.symm y), chart_mem_atlas _ _, rfl⟩ }
  have htrans_eq : ∀ c₁ c₂ : OpenPartialHomeomorph S_Y.carrier (EuclideanHalfSpace 2),
      (pushChart c₁).symm.trans (pushChart c₂) = c₁.symm.trans c₂ := by
    intro c₁ c₂
    apply OpenPartialHomeomorph.toPartialEquiv_injective
    apply PartialEquiv.ext
    · intro w
      change c₂ (eS.symm (eS (c₁.symm w))) = c₂ (c₁.symm w)
      simp
    · intro w
      change c₁ (eS.symm (eS (c₂.symm w))) = c₁ (c₂.symm w)
      simp
    · ext w
      simp [pushChart]
  have hM_hasGroupoid : letI := atlasM
      HasGroupoid carrierM (contDiffGroupoid ∞ (𝓡∂ 2)) := by
    let := atlasM
    refine ⟨?_⟩
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    rw [htrans_eq c₁ c₂]
    exact (contDiffGroupoid ∞ (𝓡∂ 2)).compatible hc₁ hc₂
  have hM_isManifold : letI := atlasM; IsManifold (𝓡∂ 2) ∞ carrierM :=
    let := atlasM
    let := hM_hasGroupoid
    IsManifold.mk
  have heS_symm_smooth : letI := atlasM; ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ eS.symm := by
    let := atlasM
    let := hM_isManifold
    intro y
    rw [contMDiffAt_iff]
    refine ⟨eS.symm.continuous.continuousAt, ?_⟩
    let cy := chartAt (EuclideanHalfSpace 2) (eS.symm y)
    have hch : chartAt (EuclideanHalfSpace 2) y = pushChart cy := rfl
    have heq_on : ∀ z ∈ (extChartAt (𝓡∂ 2) y).target,
        (extChartAt (𝓡∂ 2) (eS.symm y) ∘ eS.symm ∘ (extChartAt (𝓡∂ 2) y).symm) z = z := by
      intro z hz
      rw [extChartAt_target] at hz
      have hcy : (𝓡∂ 2).symm z ∈ cy.target := by
        simpa [hch, pushChart] using hz.1
      simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm, hch, pushChart]
      change (𝓡∂ 2) (cy (eS.symm (eS (cy.symm ((𝓡∂ 2).symm z))))) = z
      rw [eS.symm_apply_apply, cy.right_inv hcy, (𝓡∂ 2).right_inv hz.2]
    have hy_mem : extChartAt (𝓡∂ 2) y y ∈ (extChartAt (𝓡∂ 2) y).target :=
      (extChartAt (𝓡∂ 2) y).map_source (mem_extChartAt_source y)
    have hmem_nhds : (extChartAt (𝓡∂ 2) y).target ∈
        𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) y y) :=
      extChartAt_target_mem_nhdsWithin y
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ (heq_on _ hy_mem)
    exact Filter.eventually_of_mem hmem_nhds fun z hz ↦ heq_on z hz
  have hM_incl_smooth : letI := atlasM
      ContMDiff (𝓡∂ 2) IP ∞ (Subtype.val : carrierM → M) := by
    let := atlasM
    let := hM_isManifold
    intro y
    have hcomp : (Subtype.val : carrierM → M) = e ∘ (Subtype.val : S_Y.carrier → Y) ∘ eS.symm := by
      ext z
      change z.val = e (e.symm z.val)
      exact (e.right_inv (hcarrierM_sub z.2)).symm
    rw [hcomp]
    have he_at : ContMDiffAt IP IP ∞ e (eS.symm y).val :=
      he_smooth.contMDiffAt (e.open_source.mem_nhds (hS_sub (eS.symm y).2))
    exact he_at.comp y ((S_Y.smooth_inclusion (eS.symm y)).comp y (heS_symm_smooth y))
  have hBdry_iff : letI := atlasM
      ∀ p : S_Y.carrier, eS p ∈ (𝓡∂ 2).boundary carrierM ↔ p ∈ (𝓡∂ 2).boundary S_Y.carrier := by
    let := atlasM
    intro p
    change (𝓡∂ 2).IsBoundaryPoint (eS p) ↔ (𝓡∂ 2).IsBoundaryPoint p
    let c := chartAt (EuclideanHalfSpace 2) p
    have hp_src : p ∈ c.source := mem_chart_source _ p
    have hsrc : eS p ∈ (pushChart c).source := by
      change eS p ∈ univ ∧ eS.symm (eS p) ∈ c.source
      exact ⟨trivial, by simpa using hp_src⟩
    rw [OpenPartialHomeomorph.isBoundaryPoint_iff_mem_frontier_range (I := 𝓡∂ 2) (e := pushChart c)
        hsrc,
      c.isBoundaryPoint_iff_mem_frontier_range (I := 𝓡∂ 2) hp_src]
    have hval : (pushChart c) (eS p) = c p := by
      change c (eS.symm (eS p)) = c p
      rw [eS.symm_apply_apply]
    rw [hval]
  have hM_locConn : letI := atlasM
      LocallyConnectedSpace ((𝓡∂ 2).boundary carrierM) := by
    let := atlasM
    let eB : (𝓡∂ 2).boundary S_Y.carrier ≃ₜ (𝓡∂ 2).boundary carrierM :=
      { toFun := fun p ↦ ⟨eS p.val, (hBdry_iff p.val).mpr p.2⟩
        invFun := fun q ↦ ⟨eS.symm q.val, (hBdry_iff (eS.symm q.val)).mp (by simp)⟩
        left_inv := fun p ↦ Subtype.ext (eS.symm_apply_apply p.val)
        right_inv := fun q ↦ Subtype.ext (eS.apply_symm_apply q.val)
        continuous_toFun := (eS.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (eS.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    have : LocallyConnectedSpace ((𝓡∂ 2).boundary S_Y.carrier) := S_Y.locallyConnected_boundary
    exact eB.symm.isOpenEmbedding.locallyConnectedSpace
  let S_M : CompactSmoothSubsurface M ∞ :=
    { carrier := carrierM
      isCompact_carrier := hcompM
      atlas := atlasM
      isManifold_carrier := hM_isManifold
      smooth_inclusion := hM_incl_smooth
      locallyConnected_boundary := hM_locConn }
  refine ⟨S_M, rfl, ?_⟩
  exact twiceEulerDefect_eq_of_boundary_preserving_homeomorph S_Y S_M eS hBdry_iff

end SmoothSubsurfaceTransport

section SmoothLiftAndGlobalInjectivity

variable {M : Type} {E : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
  {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

omit [T2Space M] [IsManifold IP ∞ M] in
/-- **Atlas genus bound reduced to smooth `OpenPartialHomeomorph` lifts**:
combines `materialTwiceCappedGenus_atlas_le_of_good_transfer_uncond` with
`exists_subsurface_of_smooth_openPartialHomeomorph`. -/
public theorem materialTwiceCappedGenus_atlas_le_of_smooth_openPartialHomeomorph
    {G : ℕ}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ] {δ : ℝ} (hδ : 0 < δ)
    (hLift : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ e : OpenPartialHomeomorph D.atlas.manifold M,
        ContMDiffOn IP IP ∞ e e.source ∧
        S_good.carrier ⊆ e.source) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) := by
  refine materialTwiceCappedGenus_atlas_le_of_good_transfer_uncond
    hQ_closed hQ_fin D hM_genus Λ hδ ?_
  intro n F K₀ S_good hn hF hK₀ hno_atom
  obtain ⟨e, he_smooth, hS_sub⟩ := hLift n F K₀ S_good hn hF hK₀ hno_atom
  obtain ⟨S_M, _, hdef⟩ := exists_subsurface_of_smooth_openPartialHomeomorph e he_smooth S_good hS_sub
  exact ⟨S_M, hdef.le⟩

omit [T2Space M] [IsManifold IP ∞ M] in
/-- **Compact `K_cl × K_cl` global injectivity**:
Given a compact set `K_cl ⊆ D.atlas.manifold` and a sequence of maps `Φ : ℕ → D.atlas.manifold → M`
that:
- are eventually locally injective around every point of `K_cl`,
- map every `y ∈ K_cl` eventually into `D.compSet i k` whenever `y ∈ range (D.atlas.ιMap i)`,
- satisfy `∀ ε > 0, ∀ᶠ k in atTop, ∀ y ∈ K_cl, dist ((S (D.diag k)).position (Φ k y)) (D.atlas.immersion y) < ε`,
and given `hDisj` (distinct sheets have disjoint material components off `D.atlas.O i j`),
there exists `k` such that `Φ k` is globally injective on `K_cl`. -/
public theorem exists_global_injOn_of_disj_and_close
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hDisj : ∀ i j, ∀ z ∈ (D.atlas.D i ∩ D.atlas.U i) ∩ (D.atlas.D j ∩ D.atlas.U j),
      z ∉ D.atlas.O i j →
      ∃ r > 0, ∀ᶠ k in atTop,
        D.compSet i k ∩ D.compSet j k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z r = ∅)
    {K_cl : Set D.atlas.manifold} (hK : IsCompact K_cl)
    {Φ : ℕ → D.atlas.manifold → M}
    (hLocInj : ∀ y ∈ K_cl, ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
      ∀ᶠ k in atTop, InjOn (Φ k) U)
    (hInComp : ∀ i, ∀ y ∈ K_cl ∩ range (D.atlas.ιMap i),
      ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
      ∀ᶠ k in atTop, ∀ w ∈ U, Φ k w ∈ D.compSet i k)
    (hClose : ∀ ε > 0, ∀ᶠ k in atTop, ∀ y ∈ K_cl,
      dist ((S (D.diag k)).position (Φ k y)) (D.atlas.immersion y) < ε) :
    ∀ᶠ k in atTop, InjOn (Φ k) K_cl := by
  have hpair : ∀ p ∈ K_cl ×ˢ K_cl,
      ∃ Wp : Set (D.atlas.manifold × D.atlas.manifold), IsOpen Wp ∧ p ∈ Wp ∧
        ∀ᶠ k in atTop, ∀ q ∈ Wp, q.1 ∈ K_cl → q.2 ∈ K_cl → Φ k q.1 = Φ k q.2 → q.1 = q.2 := by
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    by_cases hEq : y₁ = y₂
    · subst hEq
      obtain ⟨U, hU_open, hyU, hU_inj⟩ := hLocInj y₁ hy₁
      refine ⟨U ×ˢ U, hU_open.prod hU_open, ⟨hyU, hyU⟩, ?_⟩
      filter_upwards [hU_inj] with k hk ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩ _ _ heq
      exact hk hw₁ hw₂ heq
    · by_cases hImg : D.atlas.immersion y₁ = D.atlas.immersion y₂
      · -- Distinct points with the same image `z`: separated by `hDisj`.
        obtain ⟨i₁, a₁, ha₁⟩ := D.atlas.ιMap_surjective y₁
        obtain ⟨i₂, a₂, ha₂⟩ := D.atlas.ιMap_surjective y₂
        let z := D.atlas.immersion y₁
        have hz₁ : z ∈ D.atlas.D i₁ ∩ D.atlas.U i₁ := by
          change D.atlas.immersion y₁ ∈ _
          rw [← ha₁, D.atlas.immersion_comp_ιMap]
          exact ((D.atlas.chart i₁).regular.2.2 a₁.val a₁.property).1
        have hz₂ : z ∈ D.atlas.D i₂ ∩ D.atlas.U i₂ := by
          change D.atlas.immersion y₁ ∈ _
          rw [hImg, ← ha₂, D.atlas.immersion_comp_ιMap]
          exact ((D.atlas.chart i₂).regular.2.2 a₂.val a₂.property).1
        have hnotO : z ∉ D.atlas.O i₁ i₂ := by
          intro hO
          apply hEq
          rw [← ha₁, ← ha₂]
          refine (D.atlas.ιMap_eq_iff i₁ i₂ a₁ a₂).mpr ⟨?_, ?_⟩
          · have h1 : D.atlas.G i₁ a₁.val = z := by
              rw [← D.atlas.immersion_comp_ιMap, ha₁]
            have h2 : D.atlas.G i₂ a₂.val = z := by
              rw [← D.atlas.immersion_comp_ιMap, ha₂]; exact hImg.symm
            exact h1.trans h2.symm
          · have h1 : D.atlas.G i₁ a₁.val = z := by
              rw [← D.atlas.immersion_comp_ιMap, ha₁]
            exact h1.symm ▸ hO
        obtain ⟨r, hr, hdisj_ev⟩ := hDisj i₁ i₂ z ⟨hz₁, hz₂⟩ hnotO
        obtain ⟨U₁, hU₁_open, hy₁U, hU₁_comp⟩ := hInComp i₁ y₁ ⟨hy₁, a₁, ha₁⟩
        obtain ⟨U₂, hU₂_open, hy₂U, hU₂_comp⟩ := hInComp i₂ y₂ ⟨hy₂, a₂, ha₂⟩
        let V₁ := U₁ ∩ D.atlas.immersion ⁻¹' Metric.ball z (r / 2)
        let V₂ := U₂ ∩ D.atlas.immersion ⁻¹' Metric.ball z (r / 2)
        refine ⟨V₁ ×ˢ V₂,
          (hU₁_open.inter (Metric.isOpen_ball.preimage D.atlas.continuous_immersion)).prod
            (hU₂_open.inter (Metric.isOpen_ball.preimage D.atlas.continuous_immersion)),
          ⟨⟨hy₁U, Metric.mem_ball_self (half_pos hr)⟩,
            ⟨hy₂U, by change dist (D.atlas.immersion y₂) z < r / 2; rw [← hImg]; exact Metric.mem_ball_self (half_pos hr)⟩⟩, ?_⟩
        filter_upwards [hdisj_ev, hU₁_comp, hU₂_comp, hClose (r / 2) (half_pos hr)]
          with k hk_disj hk₁ hk₂ hk_cl ⟨w₁, w₂⟩ ⟨⟨hw₁U, hw₁b⟩, ⟨hw₂U, _⟩⟩ hw₁K _ heq
        exfalso
        have hpos_in : (S (D.diag k)).position (Φ k w₁) ∈ Metric.ball z r := by
          rw [Metric.mem_ball]
          calc dist ((S (D.diag k)).position (Φ k w₁)) z
              ≤ dist ((S (D.diag k)).position (Φ k w₁)) (D.atlas.immersion w₁) +
                dist (D.atlas.immersion w₁) z := dist_triangle _ _ _
            _ < r / 2 + r / 2 := add_lt_add (hk_cl w₁ hw₁K) (Metric.mem_ball.mp hw₁b)
            _ = r := add_halves r
        have hmem_empty : Φ k w₁ ∈
            D.compSet i₁ k ∩ D.compSet i₂ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z r :=
          ⟨⟨hk₁ w₁ hw₁U, heq ▸ hk₂ w₂ hw₂U⟩, hpos_in⟩
        rw [hk_disj] at hmem_empty
        exact hmem_empty
      · -- Distinct images in `E`: separated by metric balls.
        let d := dist (D.atlas.immersion y₁) (D.atlas.immersion y₂)
        have hd : 0 < d := dist_pos.mpr hImg
        let V₁ := D.atlas.immersion ⁻¹' Metric.ball (D.atlas.immersion y₁) (d / 4)
        let V₂ := D.atlas.immersion ⁻¹' Metric.ball (D.atlas.immersion y₂) (d / 4)
        refine ⟨V₁ ×ˢ V₂,
          (Metric.isOpen_ball.preimage D.atlas.continuous_immersion).prod
            (Metric.isOpen_ball.preimage D.atlas.continuous_immersion),
          ⟨Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith)⟩, ?_⟩
        filter_upwards [hClose (d / 4) (by linarith)] with k hk_cl ⟨w₁, w₂⟩ ⟨hw₁b, hw₂b⟩ hw₁K hw₂K heq
        exfalso
        have htri : d ≤ dist (D.atlas.immersion y₁) (D.atlas.immersion w₁) +
            dist (D.atlas.immersion w₁) ((S (D.diag k)).position (Φ k w₁)) +
            dist ((S (D.diag k)).position (Φ k w₂)) (D.atlas.immersion w₂) +
            dist (D.atlas.immersion w₂) (D.atlas.immersion y₂) := by
          dsimp only at heq
          have h1 := dist_triangle (D.atlas.immersion y₁) (D.atlas.immersion w₁) (D.atlas.immersion y₂)
          have h2 := dist_triangle (D.atlas.immersion w₁) ((S (D.diag k)).position (Φ k w₁)) (D.atlas.immersion y₂)
          have h3 := dist_triangle ((S (D.diag k)).position (Φ k w₂)) (D.atlas.immersion w₂) (D.atlas.immersion y₂)
          rw [heq] at h2 ⊢
          linarith
        have hb1 : dist (D.atlas.immersion y₁) (D.atlas.immersion w₁) < d / 4 := by
          rw [dist_comm]; exact Metric.mem_ball.mp hw₁b
        have hb2 : dist (D.atlas.immersion w₁) ((S (D.diag k)).position (Φ k w₁)) < d / 4 := by
          rw [dist_comm]; exact hk_cl w₁ hw₁K
        have hb3 : dist ((S (D.diag k)).position (Φ k w₂)) (D.atlas.immersion w₂) < d / 4 :=
          hk_cl w₂ hw₂K
        have hb4 : dist (D.atlas.immersion w₂) (D.atlas.immersion y₂) < d / 4 :=
          Metric.mem_ball.mp hw₂b
        linarith
  choose Wp hWp_open hWp_mem hWp_ev using fun p : K_cl ×ˢ K_cl ↦ hpair p.val p.2
  have hcov : K_cl ×ˢ K_cl ⊆ ⋃ p : K_cl ×ˢ K_cl, Wp p := fun p hp ↦
    mem_iUnion.mpr ⟨⟨p, hp⟩, hWp_mem ⟨p, hp⟩⟩
  obtain ⟨t, ht⟩ := (hK.prod hK).elim_finite_subcover Wp hWp_open hcov
  have hall : ∀ᶠ k in atTop, ∀ p ∈ t,
      ∀ q ∈ Wp p, q.1 ∈ K_cl → q.2 ∈ K_cl → Φ k q.1 = Φ k q.2 → q.1 = q.2 :=
    t.eventually_all.mpr fun p _ ↦ hWp_ev p
  filter_upwards [hall] with k hk
  intro y₁ hy₁ y₂ hy₂ heq
  obtain ⟨p, hpt, hpW⟩ := mem_iUnion₂.mp (ht (show (y₁, y₂) ∈ K_cl ×ˢ K_cl from ⟨hy₁, hy₂⟩))
  exact hk p hpt (y₁, y₂) hpW hy₁ hy₂ heq

omit [T2Space M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- Upgrade a globally injective map `Φ : Y → M` on an open set `V_open ⊆ Y`, which is locally
an open `C^∞` map with continuous local inverse around every point of `V_open`, into a smooth
`OpenPartialHomeomorph Y M` with source `V_open`. -/
public theorem exists_smooth_openPartialHomeomorph_of_local_diffeo
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]
    {V_open : Set Y} (hV_open : IsOpen V_open) (hV_ne : V_open.Nonempty)
    {Φ : Y → M} (hΦ_smooth : ContMDiffOn IP IP ∞ Φ V_open)
    (hΦ_inj : InjOn Φ V_open)
    (hΦ_loc : ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph Y M,
      y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source) :
    ∃ e : OpenPartialHomeomorph Y M,
      e.source = V_open ∧
      EqOn e Φ V_open ∧
      ContMDiffOn IP IP ∞ e e.source := by
  classical
  have hopen_img : IsOpen (Φ '' V_open) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e_y, hy_src, hsub, heq⟩ := hΦ_loc y hy
    refine ⟨e_y.target, ?_, e_y.open_target, ?_⟩
    · rintro z hz
      exact ⟨e_y.symm z, hsub (e_y.map_target hz), by
        rw [← heq (e_y.map_target hz), e_y.right_inv hz]⟩
    · rw [← heq hy_src]
      exact e_y.map_source hy_src
  obtain ⟨y₀, _⟩ := hV_ne
  let invFn : M → Y := fun z ↦
    if hz : z ∈ Φ '' V_open then Classical.choose hz else y₀
  have hleft : ∀ y ∈ V_open, invFn (Φ y) = y := by
    intro y hy
    have hmem : Φ y ∈ Φ '' V_open := ⟨y, hy, rfl⟩
    have hch := Classical.choose_spec hmem
    change (if h : Φ y ∈ Φ '' V_open then Classical.choose h else y₀) = y
    rw [dite_eq_left hmem]
    exact hΦ_inj hch.1 hy hch.2
  have hright : ∀ z ∈ Φ '' V_open, Φ (invFn z) = z := by
    intro z hz
    change Φ (if h : z ∈ Φ '' V_open then Classical.choose h else y₀) = z
    rw [dite_eq_left hz]
    exact (Classical.choose_spec hz).2
  have hmap_tgt : ∀ z ∈ Φ '' V_open, invFn z ∈ V_open := by
    intro z hz
    change (if h : z ∈ Φ '' V_open then Classical.choose h else y₀) ∈ V_open
    rw [dite_eq_left hz]
    exact (Classical.choose_spec hz).1
  have hcont_inv : ContinuousOn invFn (Φ '' V_open) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨e_y, hy_src, hsub, heq⟩ := hΦ_loc y hy
    have hze : Φ y ∈ e_y.target := by rw [← heq hy_src]; exact e_y.map_source hy_src
    refine (e_y.continuousOn_symm.continuousAt (e_y.open_target.mem_nhds hze)).continuousWithinAt.congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (e_y.open_target.mem_nhds hze)] with w hw
      calc invFn w = invFn (Φ (e_y.symm w)) := by
            rw [← heq (e_y.map_target hw), e_y.right_inv hw]
        _ = e_y.symm w := hleft (e_y.symm w) (hsub (e_y.map_target hw))
    · calc invFn (Φ y) = y := hleft y hy
        _ = e_y.symm (e_y y) := (e_y.left_inv hy_src).symm
        _ = e_y.symm (Φ y) := by rw [heq hy_src]
  let e : OpenPartialHomeomorph Y M :=
    { toFun := Φ
      invFun := invFn
      source := V_open
      target := Φ '' V_open
      map_source' := fun y hy ↦ ⟨y, hy, rfl⟩
      map_target' := hmap_tgt
      left_inv' := hleft
      right_inv' := hright
      open_source := hV_open
      open_target := hopen_img
      continuousOn_toFun := hΦ_smooth.continuousOn
      continuousOn_invFun := hcont_inv }
  exact ⟨e, rfl, fun _ _ ↦ rfl, hΦ_smooth⟩

omit [IsManifold IP ∞ M] in
/-- **Atlas genus bound from local normal graphical lifts and `hDisj`**:
Unconditionally discharges `hFiber`, `hStep`, `hBdry_mono`, compact `K_cl × K_cl` global
injectivity, local-to-global smooth `OpenPartialHomeomorph` gluing, and smooth subsurface
transport along `e`. -/
public theorem materialTwiceCappedGenus_atlas_le_of_local_normal_lift
    {G : ℕ}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hDisj : ∀ i j, ∀ z ∈ (D.atlas.D i ∩ D.atlas.U i) ∩ (D.atlas.D j ∩ D.atlas.U j),
      z ∉ D.atlas.O i j →
      ∃ r > 0, ∀ᶠ k in atTop,
        D.compSet i k ∩ D.compSet j k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z r = ∅)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ] {δ : ℝ} (hδ : 0 < δ)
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
        (∀ ε > 0, ∀ᶠ k in atTop, ∀ y ∈ K_cl,
          dist ((S (D.diag k)).position (Φ k y)) (D.atlas.immersion y) < ε)) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) := by
  refine materialTwiceCappedGenus_atlas_le_of_good_transfer_uncond
    hQ_closed hQ_fin D hM_genus Λ hδ ?_
  intro n F K₀ S_good hn hF hK₀ hno_atom
  obtain ⟨V_open, K_cl, Φ, hV_open, hK_cl, hS_V, hV_K, hΦ_smooth_ev,
    hΦ_loc_ev, hInComp, hClose⟩ := hLocalLift n F K₀ S_good hn hF hK₀ hno_atom
  by_cases hne : S_good.carrier.Nonempty
  · have hLocInj : ∀ y ∈ K_cl, ∃ U : Set D.atlas.manifold, IsOpen U ∧ y ∈ U ∧
        ∀ᶠ k in atTop, InjOn (Φ k) U := by
      intro y hy
      obtain ⟨U, hU_open, hyU, hU_ev⟩ := hΦ_loc_ev y hy
      refine ⟨U, hU_open, hyU, ?_⟩
      filter_upwards [hU_ev] with k ⟨e_y, hU_sub, heq⟩ w₁ hw₁ w₂ hw₂ hΦeq
      exact e_y.injOn (hU_sub hw₁) (hU_sub hw₂) (by
        rw [heq (hU_sub hw₁), heq (hU_sub hw₂)]; exact hΦeq)
    have hGlobalInj_ev : ∀ᶠ k in atTop, InjOn (Φ k) K_cl :=
      exists_global_injOn_of_disj_and_close D hDisj hK_cl hLocInj hInComp hClose
    choose U_y hU_open hy_mem hU_ev using fun y : S_good.carrier ↦ hΦ_loc_ev y.val (hV_K (hS_V y.2))
    obtain ⟨t, ht⟩ := S_good.isCompact_carrier.elim_finite_subcover U_y hU_open
      (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hy_mem ⟨y, hy⟩⟩)
    let V₁ : Set D.atlas.manifold := V_open ∩ ⋃ y ∈ t, U_y y
    have hV₁_open : IsOpen V₁ := hV_open.inter (isOpen_biUnion fun y _ ↦ hU_open y)
    have hS_V₁ : S_good.carrier ⊆ V₁ := subset_inter hS_V ht
    have hall_loc : ∀ᶠ k in atTop, ∀ y ∈ t,
        ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
          U_y y ⊆ e_y.source ∧ EqOn e_y (Φ k) e_y.source :=
      t.eventually_all.mpr fun y _ ↦ hU_ev y
    obtain ⟨k, hk_smooth, hk_inj, hk_loc⟩ :=
      (hΦ_smooth_ev.and (hGlobalInj_ev.and hall_loc)).exists
    have hΦ_loc_V₁ : ∀ y ∈ V₁, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
        y ∈ e_y.source ∧ e_y.source ⊆ V₁ ∧ EqOn e_y (Φ k) e_y.source := by
      rintro y ⟨hyV, hyU⟩
      obtain ⟨w, hwt, hyUw⟩ := mem_iUnion₂.mp hyU
      obtain ⟨e_w, hUw_sub, heq⟩ := hk_loc w hwt
      let e_y := e_w.restrOpen V₁ hV₁_open
      refine ⟨e_y, ⟨hUw_sub hyUw, hyV, hyU⟩, fun _ hz ↦ hz.2, fun _ hz ↦ heq hz.1⟩
    obtain ⟨e, he_src, _, he_smooth⟩ :=
      exists_smooth_openPartialHomeomorph_of_local_diffeo hV₁_open (hne.mono hS_V₁)
        (hk_smooth.mono inter_subset_left) (hk_inj.mono (inter_subset_left.trans hV_K)) hΦ_loc_V₁
    obtain ⟨S_M, _, hdef⟩ :=
      exists_subsurface_of_smooth_openPartialHomeomorph e he_smooth S_good (he_src.symm ▸ hS_V₁)
    exact ⟨S_M, hdef.le⟩
  · -- Empty subsurface: `carrier = ∅` is a trivial compact smooth subsurface of `M`.
    rw [not_nonempty_iff_eq_empty] at hne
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
    refine ⟨S_M, ?_⟩
    have : IsEmpty S_good.carrier := ⟨fun x ↦ Set.notMem_empty x.val (hne ▸ x.2)⟩
    have : IsEmpty S_good.boundary := ⟨fun x ↦ isEmptyElim x.val⟩
    have : IsEmpty S_M.carrier := ⟨fun x ↦ x.2⟩
    have : IsEmpty S_M.boundary := ⟨fun x ↦ x.val.2⟩
    have hC : Nat.card (ConnectedComponents S_good.carrier) =
        Nat.card (ConnectedComponents S_M.carrier) := by
      have : IsEmpty (ConnectedComponents S_good.carrier) :=
        ⟨fun c ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe c; isEmptyElim x⟩
      have : IsEmpty (ConnectedComponents S_M.carrier) :=
        ⟨fun c ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe c; isEmptyElim x⟩
      simp
    have hB : Nat.card (ConnectedComponents S_good.boundary) =
        Nat.card (ConnectedComponents S_M.boundary) := by
      have : IsEmpty (ConnectedComponents S_good.boundary) :=
        ⟨fun c ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe c; isEmptyElim x⟩
      have : IsEmpty (ConnectedComponents S_M.boundary) :=
        ⟨fun c ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe c; isEmptyElim x⟩
      simp
    let eEmpty : S_good.carrier ≃ₜ S_M.carrier :=
      { toFun := fun x ↦ isEmptyElim x
        invFun := fun y ↦ isEmptyElim y
        left_inv := fun x ↦ isEmptyElim x
        right_inv := fun y ↦ isEmptyElim y
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    have hχ : materialEulerCharacteristic S_good.carrier =
        materialEulerCharacteristic S_M.carrier :=
      materialEulerCharacteristic_congr eEmpty
    exact (by unfold CompactSmoothSubsurface.twiceEulerDefect; rw [hC, hB, hχ] :
      S_good.twiceEulerDefect = S_M.twiceEulerDefect).le

end SmoothLiftAndGlobalInjectivity

end LeanGeometry.Ilmanen1995
