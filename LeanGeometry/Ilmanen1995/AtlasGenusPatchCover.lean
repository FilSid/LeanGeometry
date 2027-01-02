module

public import LeanGeometry.Ilmanen1995.AtlasGenusSubsurfaceLift
public import LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush

/-! # Atlas genus transfer closure & atom excision (Ilmanen 1995, Step 4)

This module proves the unconditional finite-atom and fiber-excision reductions connecting
`AtlasGenusSubsurfaceLift.lean` with `PunctureRemovalSubsurfacePush.lean`:

1. **`finite_atom_points_on_compact`**: on any compact set `K ⊆ E`, for any `δ > 0` and any
   locally finite Borel measure `Λ : Measure E`, the set `{z ∈ K | ENNReal.ofReal δ ≤ Λ {z}}`
   is finite.
2. **`finite_immersion_preimage_of_finite`**: for any `D : UnconditionalShrinkerAtlasData ...`
   and finite set `B ⊆ E`, the preimage `D.atlas.immersion ⁻¹' B` is finite (via `D.fiber_finite`).
3. **`exists_subsurface_excising_atom_points_of_step`**: combines (1), (2),
   `exists_subsurface_avoiding_boundary_finset` (`PunctureRemovalSubsurfacePush.lean`), and a single-point
   interior excision step `hStep` to remove all `δ`-atom points from any compact smooth subsurface
   `S_sub : CompactSmoothSubsurface D.atlas.manifold ∞` while preserving `twiceEulerDefect`.
4. **`materialTwiceCappedGenus_atlas_le_of_good_transfer`**: reduces
   `materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)` via
   `materialTwiceCappedGenus_atlas_le_of_common_tail_defect` to transferring `δ`-atom-free compact
   subsurfaces covered by finitely many sheets `F : Finset D.atlas.ι` past common tail `K₀` along
   `D.diag`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ

section AtomExcision

/-- For any compact set `K ⊆ E`, any threshold `δ > 0`, and any locally finite Borel measure
`Λ : Measure E`, the set of `δ`-atoms `{z ∈ K | ENNReal.ofReal δ ≤ Λ {z}}` is finite. -/
public theorem finite_atom_points_on_compact
    {E : Type*} [PseudoMetricSpace E] [T1Space E] [MeasurableSpace E] [BorelSpace E]
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    {K : Set E} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    {z ∈ K | ENNReal.ofReal δ ≤ Λ {z}}.Finite := by
  by_contra hinf
  have hfinK : Λ K ≠ ⊤ := hK.measure_lt_top.ne
  obtain ⟨N, hN⟩ := exists_nat_gt ((Λ K).toReal / δ)
  have hN_gt : Λ K < N * ENNReal.ofReal δ := by
    have hmul : (Λ K).toReal < (N : ℝ) * δ := by
      exact (div_lt_iff₀ hδ).mp hN
    calc Λ K = ENNReal.ofReal (Λ K).toReal := (ENNReal.ofReal_toReal hfinK).symm
      _ < ENNReal.ofReal ((N : ℝ) * δ) :=
        ENNReal.ofReal_lt_ofReal_iff (mul_pos (by
          have : 0 ≤ (Λ K).toReal / δ := div_nonneg ENNReal.toReal_nonneg hδ.le
          exact lt_of_le_of_lt this hN) hδ) |>.mpr hmul
      _ = N * ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hsum_le : (∑ z ∈ F, Λ {z}) ≤ Λ K := by
    have hdisj : (F : Set E).PairwiseDisjoint (fun z : E ↦ ({z} : Set E)) := by
      intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    calc ∑ z ∈ F, Λ {z}
        = Λ (⋃ z ∈ F, ({z} : Set E)) := by
          rw [measure_biUnion_finset hdisj (fun z _ ↦ measurableSet_singleton z)]
      _ ≤ Λ K := measure_mono fun x hx ↦ by
          obtain ⟨z, hzF, rfl⟩ := mem_iUnion₂.mp hx
          exact (hF_sub hzF).1
  have hsum_ge : (N : ℝ≥0∞) * ENNReal.ofReal δ ≤ ∑ z ∈ F, Λ {z} := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal δ
        = F.card • ENNReal.ofReal δ := by rw [hF_card, nsmul_eq_mul]
      _ = ∑ _z ∈ F, ENNReal.ofReal δ := by rw [Finset.sum_const]
      _ ≤ ∑ z ∈ F, Λ {z} := Finset.sum_le_sum fun z hzF ↦ (hF_sub hzF).2
  exact not_lt_of_ge (hsum_ge.trans hsum_le) hN_gt

/-- For any finite set `B ⊆ E` with finite fibers under `D.atlas.immersion`, its preimage
`D.atlas.immersion ⁻¹' B` is finite. -/
public theorem finite_immersion_preimage_of_finite
    {M E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {B : Set E} (hB : B.Finite)
    (hFiber : ∀ z ∈ B, (D.atlas.immersion ⁻¹' {z}).Finite) :
    (D.atlas.immersion ⁻¹' B).Finite := by
  have heq : D.atlas.immersion ⁻¹' B = ⋃ z ∈ B, D.atlas.immersion ⁻¹' {z} := by
    ext y; simp
  rw [heq]
  exact hB.biUnion hFiber

/-- Finite induction excising a finite set `F` of interior points from `S`. -/
private theorem exists_subsurface_excising_interior_finset_aux
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    (hStep : ∀ (S : CompactSmoothSubsurface X ∞) (p : X),
      p ∈ S.carrier \ S.ambientBoundary →
      ∀ (avoid : Finset X), p ∉ avoid →
      ∃ S₁ : CompactSmoothSubsurface X ∞,
        S₁.carrier ⊆ S.carrier \ {p} ∧
        (∀ q ∈ avoid, q ∈ S.carrier \ S.ambientBoundary → q ∈ S₁.carrier \ S₁.ambientBoundary) ∧
        S.twiceEulerDefect = S₁.twiceEulerDefect)
    (S : CompactSmoothSubsurface X ∞) (F : Finset X)
    (hF_int : ∀ p ∈ F, p ∈ S.carrier \ S.ambientBoundary) :
    ∃ S₁ : CompactSmoothSubsurface X ∞,
      S₁.carrier ⊆ S.carrier \ (F : Set X) ∧
      S.twiceEulerDefect = S₁.twiceEulerDefect := by
  classical
  have hgen : ∀ (G : Finset X), (∀ p ∈ G, p ∈ S.carrier \ S.ambientBoundary) →
      ∀ (av : Finset X), Disjoint G av →
      ∃ S₁ : CompactSmoothSubsurface X ∞,
        S₁.carrier ⊆ S.carrier \ (G : Set X) ∧
        (∀ q ∈ av, q ∈ S.carrier \ S.ambientBoundary → q ∈ S₁.carrier \ S₁.ambientBoundary) ∧
        S.twiceEulerDefect = S₁.twiceEulerDefect := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _ av _
      exact ⟨S, by simp, fun _ _ h ↦ h, rfl⟩
    | @insert p G hpG ih =>
      intro hG_int av hdisj
      have hdisjG : Disjoint G (insert p av) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨hpG, (Finset.disjoint_insert_left.mp hdisj).2⟩
      obtain ⟨S₀, hS₀_sub, hS₀_av, hS₀_def⟩ :=
        ih (fun q hq ↦ hG_int q (Finset.mem_insert_of_mem hq)) (insert p av) hdisjG
      have hp_S₀ : p ∈ S₀.carrier \ S₀.ambientBoundary :=
        hS₀_av p (Finset.mem_insert_self p av) (hG_int p (Finset.mem_insert_self p G))
      have hp_not_av : p ∉ av := (Finset.disjoint_insert_left.mp hdisj).1
      obtain ⟨S₁, hS₁_sub, hS₁_av, hS₁_def⟩ := hStep S₀ p hp_S₀ av hp_not_av
      refine ⟨S₁, ?_, ?_, hS₀_def.trans hS₁_def⟩
      · intro x hx
        obtain ⟨hxS₀, hxp⟩ := hS₁_sub hx
        obtain ⟨hxS, hxG⟩ := hS₀_sub hxS₀
        refine ⟨hxS, fun hmem ↦ ?_⟩
        simp only [Finset.mem_coe, Finset.mem_insert] at hmem
        exact hmem.elim hxp hxG
      · intro q hq hqi
        exact hS₁_av q hq (hS₀_av q (Finset.mem_insert_of_mem hq) hqi)
  obtain ⟨S₁, hsub, _, hdef⟩ := hgen F hF_int ∅ (Finset.disjoint_empty_right F)
  exact ⟨S₁, hsub, hdef⟩

/-- Given a compact smooth subsurface `S_sub` of `D.atlas.manifold`, a locally finite measure
`Λ : Measure E`, and a threshold `δ > 0`, excises all preimages of `δ`-atom points in
`D.atlas.immersion '' S_sub.carrier` while preserving `twiceEulerDefect`, assuming single-point
interior disk excision `hStep`. -/
public theorem exists_subsurface_excising_atom_points_of_step
    {M : Type} {E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hFiber : ∀ z ∈ (ν (-1)).support \ Q, (D.atlas.immersion ⁻¹' {z}).Finite)
    (hStep : ∀ (T : CompactSmoothSubsurface D.atlas.manifold ∞) (p : D.atlas.manifold),
      p ∈ T.carrier \ T.ambientBoundary →
      ∀ (avoid : Finset D.atlas.manifold), p ∉ avoid →
      ∃ T₁ : CompactSmoothSubsurface D.atlas.manifold ∞,
        T₁.carrier ⊆ T.carrier \ {p} ∧
        (∀ q ∈ avoid, q ∈ T.carrier \ T.ambientBoundary → q ∈ T₁.carrier \ T₁.ambientBoundary) ∧
        T.twiceEulerDefect = T₁.twiceEulerDefect)
    (hBdry_mono : ∀ (T₀ T : CompactSmoothSubsurface D.atlas.manifold ∞),
      T₀.carrier ⊆ T.carrier → T₀.carrier ∩ T.ambientBoundary ⊆ T₀.ambientBoundary)
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ] {δ : ℝ} (hδ : 0 < δ)
    (S_sub : CompactSmoothSubsurface D.atlas.manifold ∞) :
    ∃ S₁ : CompactSmoothSubsurface D.atlas.manifold ∞,
      S₁.carrier ⊆ S_sub.carrier ∧
      (∀ y ∈ S₁.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) ∧
      S_sub.twiceEulerDefect ≤ S₁.twiceEulerDefect := by
  classical
  have hK : IsCompact (D.atlas.immersion '' S_sub.carrier) :=
    S_sub.isCompact_carrier.image D.atlas.continuous_immersion
  have hB_fin : {z ∈ D.atlas.immersion '' S_sub.carrier | ENNReal.ofReal δ ≤ Λ {z}}.Finite :=
    finite_atom_points_on_compact hK hδ
  have hB_fiber : ∀ z ∈ {z ∈ D.atlas.immersion '' S_sub.carrier | ENNReal.ofReal δ ≤ Λ {z}},
      (D.atlas.immersion ⁻¹' {z}).Finite := by
    rintro z ⟨⟨y, _, rfl⟩, _⟩
    exact hFiber (D.atlas.immersion y) (D.range_eq ▸ mem_range_self y)
  have hpre_fin : (D.atlas.immersion ⁻¹'
      {z ∈ D.atlas.immersion '' S_sub.carrier | ENNReal.ofReal δ ≤ Λ {z}}).Finite :=
    finite_immersion_preimage_of_finite D hB_fin hB_fiber
  let F_all : Finset D.atlas.manifold := hpre_fin.toFinset
  let F_bdry : Finset D.atlas.manifold := F_all.filter (fun p ↦ p ∈ S_sub.ambientBoundary)
  let F_int : Finset D.atlas.manifold :=
    F_all.filter (fun p ↦ p ∈ S_sub.carrier \ S_sub.ambientBoundary)
  -- Step 1: excise all interior atoms `F_int` first.
  obtain ⟨S₀, hS₀_sub, hS₀_def⟩ :=
    exists_subsurface_excising_interior_finset_aux hStep S_sub F_int
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  -- Step 2: every remaining point of `F_bdry` in `S₀.carrier` is in `S₀.ambientBoundary`.
  let F_bdry₀ : Finset D.atlas.manifold := F_bdry.filter (fun p ↦ p ∈ S₀.carrier)
  have hF_bdry₀_mem : ∀ p ∈ F_bdry₀, p ∈ S₀.carrier → p ∈ S₀.ambientBoundary := by
    intro p hp hpS₀
    have hp_sub_bdry : p ∈ S_sub.ambientBoundary :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact hBdry_mono S₀ S_sub (fun x hx ↦ (hS₀_sub hx).1) ⟨hpS₀, hp_sub_bdry⟩
  obtain ⟨S₁, hS₁_sub, _, hS₁_def⟩ :=
    exists_subsurface_avoiding_boundary_finset S₀ F_bdry₀ ∅ hF_bdry₀_mem
      (Finset.disjoint_empty_right F_bdry₀)
  refine ⟨S₁, fun y hy ↦ (hS₀_sub (hS₁_sub hy).1).1, ?_, (hS₀_def.trans hS₁_def).le⟩
  intro y hy
  by_contra hge
  push Not at hge
  have hy_S₀ : y ∈ S₀.carrier := (hS₁_sub hy).1
  have hy_sub : y ∈ S_sub.carrier := (hS₀_sub hy_S₀).1
  have hy_all : y ∈ F_all := hpre_fin.mem_toFinset.mpr ⟨⟨y, hy_sub, rfl⟩, hge⟩
  by_cases hbdry : y ∈ S_sub.ambientBoundary
  · exact (hS₁_sub hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy_all, hbdry⟩, hy_S₀⟩)
  · exact (hS₀_sub hy_S₀).2 (Finset.mem_filter.mpr ⟨hy_all, hy_sub, hbdry⟩)

/-- **Atlas genus bound reduced to `δ`-atom-free common-tail transfer**:
Combines `materialTwiceCappedGenus_atlas_le_of_common_tail_defect` with
`exists_subsurface_excising_atom_points_of_step`. -/
public theorem materialTwiceCappedGenus_atlas_le_of_good_transfer
    {M : Type} {E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {G : ℕ}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hFiber : ∀ z ∈ (ν (-1)).support \ Q, (D.atlas.immersion ⁻¹' {z}).Finite)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ] {δ : ℝ} (hδ : 0 < δ)
    (hStep : ∀ (T : CompactSmoothSubsurface D.atlas.manifold ∞) (p : D.atlas.manifold),
      p ∈ T.carrier \ T.ambientBoundary →
      ∀ (avoid : Finset D.atlas.manifold), p ∉ avoid →
      ∃ T₁ : CompactSmoothSubsurface D.atlas.manifold ∞,
        T₁.carrier ⊆ T.carrier \ {p} ∧
        (∀ q ∈ avoid, q ∈ T.carrier \ T.ambientBoundary → q ∈ T₁.carrier \ T₁.ambientBoundary) ∧
        T.twiceEulerDefect = T₁.twiceEulerDefect)
    (hBdry_mono : ∀ (T₀ T : CompactSmoothSubsurface D.atlas.manifold ∞),
      T₀.carrier ⊆ T.carrier → T₀.carrier ∩ T.ambientBoundary ⊆ T₀.ambientBoundary)
    (hGoodTransfer : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_good : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_good.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_good.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      (∀ y ∈ S_good.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) →
      ∃ S_M : CompactSmoothSubsurface M ∞, S_good.twiceEulerDefect ≤ S_M.twiceEulerDefect) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) := by
  refine materialTwiceCappedGenus_atlas_le_of_common_tail_defect
    hQ_closed hQ_fin D hM_genus ?_
  intro n F K₀ S_sub hn hF hK₀
  obtain ⟨S_good, hsub, hno_atom, hdef⟩ :=
    exists_subsurface_excising_atom_points_of_step D hFiber hStep hBdry_mono Λ hδ S_sub
  obtain ⟨S_M, hM_def⟩ := hGoodTransfer n F K₀ S_good
    (hsub.trans hn) (hsub.trans hF) hK₀ hno_atom
  exact ⟨S_M, hdef.trans hM_def⟩

end AtomExcision

end LeanGeometry.Ilmanen1995
