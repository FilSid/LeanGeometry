module

public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import Mathlib.Tactic.Linarith

/-! # An inward push into the interior of a compact subsurface

The same topological collar is available for the finite-regularity surfaces
testing genus in the local estimate and the smooth ones used in excision.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology TauCeti
open scoped ContDiff Manifold Topology

universe u

local notation "Plane" => ℝ × ℝ

/-- The compact core is disjoint from the manifold boundary, and pushing
onto it followed by inclusion is homotopic to the identity. -/
public theorem CompactSmoothSubsurface.exists_compact_retract_interior
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    {n : ℕ∞ω} (T : CompactSmoothSubsurface X n) (hn : n ≠ 0) :
    ∃ (K : Set X) (r : T.carrier → K),
      IsCompact K ∧
      K ⊆ T.carrier \ ((Subtype.val : T.carrier → X) '' T.boundary) ∧
      Continuous r ∧
      (∀ x : T.carrier, (r x).val ∈ T.carrier) ∧
      ∃ (r' : C(T.carrier, T.carrier)),
        (∀ x, (r' x).val = (r x).val) ∧
        r'.Homotopic (ContinuousMap.id T.carrier) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace 2) T.carrier := T.atlas
  let _ : IsManifold (𝓡∂ 2) n T.carrier := T.isManifold_carrier
  let _ : CompactSpace T.carrier := isCompact_iff_compactSpace.mp T.isCompact_carrier
  have hcoll : IsCollared ((↑) : (𝓡∂ 2).boundary T.carrier → T.carrier) :=
    isCollared_subtypeVal_boundary_of_compactSpace
  obtain ⟨c, hc⟩ := isCollared_iff.mp hcoll
  let sHalf : ℝ := 1 / 2
  have hsHalf_mem : sHalf ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num [sHalf]
  let openBand : Set T.carrier :=
    c '' (univ ×ˢ {t : Ico (0 : ℝ) 1 | t.1 < sHalf})
  have hopenBand_open : IsOpen openBand :=
    hc.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod (isOpen_lt continuous_subtype_val continuous_const))
  let K_sub : Set T.carrier := openBandᶜ
  have hK_sub_compact : IsCompact K_sub := hopenBand_open.isClosed_compl.isCompact
  have hK_sub_int : ∀ x ∈ K_sub, x.val ∉ ((Subtype.val : T.carrier → X) '' T.boundary) := by
    intro x hx hbdry_mem
    obtain ⟨q, hq_bdry, hq_eq⟩ : ∃ q ∈ T.boundary, q.val = x.val := by
      exact hbdry_mem
    have hqx : q = x := Subtype.ext hq_eq
    apply hx
    refine ⟨(⟨q, hq_bdry⟩, ⟨0, by norm_num⟩), ⟨mem_univ _, by norm_num [sHalf]⟩, ?_⟩
    rw [hc.apply_zero]
    exact hqx
  -- Define the inward push map `f : T.carrier → T.carrier` that pushes collar parameter `< 1/2` to `1/2`.
  let pushMap : T.carrier → T.carrier := fun x ↦
    if hx : x ∈ range c then
      let p := hx.choose
      c (p.1, ⟨max p.2.1 sHalf, le_trans (by norm_num [sHalf]) (le_max_right _ _),
        max_lt p.2.2.2 (by norm_num [sHalf])⟩)
    else x
  have hpush_on_c : ∀ (b : (𝓡∂ 2).boundary T.carrier) (t : Ico (0 : ℝ) 1),
      pushMap (c (b, t)) = c (b, ⟨max t.1 sHalf, le_trans (by norm_num [sHalf]) (le_max_right _ _),
        max_lt t.2.2 (by norm_num [sHalf])⟩) := by
    intro b t
    have hmem : c (b, t) ∈ range c := ⟨(b, t), rfl⟩
    have hspec : c hmem.choose = c (b, t) := hmem.choose_spec
    have heq : hmem.choose = (b, t) := hc.isOpenEmbedding.injective hspec
    simp only [pushMap, dite_eq_left hmem, heq]
  have hpush_out : ∀ x ∉ range c, pushMap x = x := fun x hx ↦ dite_eq_right hx
  have hpush_mem_K : ∀ x : T.carrier, pushMap x ∈ K_sub := by
    intro x hmem
    obtain ⟨⟨b, t⟩, ⟨_, ht⟩, hct⟩ := hmem
    by_cases hx : x ∈ range c
    · obtain ⟨⟨b₀, t₀⟩, rfl⟩ := hx
      rw [hpush_on_c] at hct
      have heq := hc.isOpenEmbedding.injective hct
      have ht_eq : t.1 = max t₀.1 sHalf := congrArg (fun p ↦ p.2.1) heq
      have ht_lt : t.1 < sHalf := ht
      linarith [le_max_right t₀.1 sHalf]
    · rw [hpush_out x hx] at hct
      exact hx ⟨(b, t), hct⟩
  -- Homotopy `H : I × T.carrier → T.carrier` interpolating `t` to `max t (τ * sHalf)`.
  let H_fun : unitInterval × T.carrier → T.carrier := fun p ↦
    if hx : p.2 ∈ range c then
      let q := hx.choose
      c (q.1, ⟨max q.2.1 (p.1.1 * sHalf),
        le_trans q.2.2.1 (le_max_left _ _),
        max_lt q.2.2.2 (lt_of_le_of_lt (mul_le_of_le_one_left (by norm_num [sHalf]) p.1.2.2) (by norm_num [sHalf]))⟩)
    else p.2
  have hH_on_c : ∀ (τ : unitInterval) (b : (𝓡∂ 2).boundary T.carrier) (t : Ico (0 : ℝ) 1),
      H_fun (τ, c (b, t)) = c (b, ⟨max t.1 (τ.1 * sHalf),
        le_trans t.2.1 (le_max_left _ _),
        max_lt t.2.2 (lt_of_le_of_lt (mul_le_of_le_one_left (by norm_num [sHalf]) τ.2.2) (by norm_num [sHalf]))⟩) := by
    intro τ b t
    have hmem : c (b, t) ∈ range c := ⟨(b, t), rfl⟩
    have heq : hmem.choose = (b, t) := hc.isOpenEmbedding.injective hmem.choose_spec
    simp only [H_fun, dite_eq_left hmem, heq]
  have hH_out : ∀ (τ : unitInterval) (x : T.carrier), x ∉ range c → H_fun (τ, x) = x :=
    fun τ x hx ↦ dite_eq_right hx
  have hH_cont : Continuous H_fun := by
    -- Closed cover of `T.carrier` by `c '' (univ × [0, 3/4])` and `(c '' (univ × [0, 3/4)))ᶜ`
    let s34 : ℝ := 3 / 4
    have hs34_lt : s34 < 1 := by norm_num [s34]
    have hbdry_comp : CompactSpace ((𝓡∂ 2).boundary T.carrier) :=
      isCompact_iff_compactSpace.mp (T.isCompact_boundary hn)
    let C_in : Set T.carrier := c '' (univ ×ˢ {t : Ico (0 : ℝ) 1 | t.1 ≤ s34})
    let C_out : Set T.carrier := (c '' (univ ×ˢ {t : Ico (0 : ℝ) 1 | t.1 < s34}))ᶜ
    have hC_in_closed : IsClosed C_in :=
      ((isCompact_univ.prod (by
        have : {t : Ico (0 : ℝ) 1 | t.1 ≤ s34} = Subtype.val ⁻¹' Icc 0 s34 := by
          ext t; simp [t.2.1]
        rw [this]
        have hcomp_img : IsCompact (Subtype.val '' (Subtype.val ⁻¹' Icc (0 : ℝ) s34 : Set (Ico (0 : ℝ) 1))) := by
          have heq : Subtype.val '' (Subtype.val ⁻¹' Icc (0 : ℝ) s34 : Set (Ico (0 : ℝ) 1)) = Icc 0 s34 := by
            ext x; simp only [mem_image, mem_preimage, mem_Icc]
            exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ht, fun hx ↦ ⟨⟨x, hx.1, lt_of_le_of_lt hx.2 hs34_lt⟩, hx, rfl⟩⟩
          rw [heq]; exact isCompact_Icc
        exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp_img)).image
        hc.isOpenEmbedding.continuous).isClosed
    have hC_out_closed : IsClosed C_out :=
      (hc.isOpenEmbedding.isOpenMap _
        (isOpen_univ.prod (isOpen_lt continuous_subtype_val continuous_const))).isClosed_compl
    have hcov : (univ : Set (unitInterval × T.carrier)) ⊆ (univ ×ˢ C_in) ∪ (univ ×ˢ C_out) := by
      rintro ⟨τ, x⟩ _
      by_cases h : x ∈ c '' (univ ×ˢ {t : Ico (0 : ℝ) 1 | t.1 < s34})
      · obtain ⟨⟨b, t⟩, ⟨_, ht⟩, rfl⟩ := h
        exact Or.inl ⟨mem_univ _, (b, t), ⟨mem_univ _, mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp ht))⟩, rfl⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    have hcont_in : ContinuousOn H_fun (univ ×ˢ C_in) := by
      have hsub_rc : (univ : Set unitInterval) ×ˢ C_in ⊆ (univ : Set unitInterval) ×ˢ range c := by
        rintro ⟨τ, x⟩ ⟨_, p, _, rfl⟩; exact ⟨mem_univ _, p, rfl⟩
      refine ContinuousOn.mono ?_ hsub_rc
      intro ⟨τ, x⟩ ⟨_, hx⟩
      obtain ⟨⟨b, t⟩, rfl⟩ := hx
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt]
      intro s hs
      have hemb := hc.isOpenEmbedding
      have hcont_map : Continuous (fun q : unitInterval × ((𝓡∂ 2).boundary T.carrier × Ico (0 : ℝ) 1) ↦
          c (q.2.1, ⟨max q.2.2.1 (q.1.1 * sHalf),
            le_trans q.2.2.2.1 (le_max_left _ _),
            max_lt q.2.2.2.2 (lt_of_le_of_lt (mul_le_of_le_one_left (by norm_num [sHalf]) q.1.2.2) (by norm_num [sHalf]))⟩)) := by
        refine hemb.continuous.comp (Continuous.prodMk (continuous_fst.comp continuous_snd) ?_)
        exact Continuous.subtype_mk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).max
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _
      have hpre := (hcont_map.continuousAt (x := (τ, (b, t)))).preimage_mem_nhds
        (by simpa [hH_on_c] using hs)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨Uτ, hUτ, UV, hUV, hUτV⟩ := hpre
      have hcUV : c '' UV ∈ 𝓝 (c (b, t)) := by
        obtain ⟨W, hW_sub, hW_open, hbt_W⟩ := mem_nhds_iff.mp hUV
        exact Filter.mem_of_superset ((hemb.isOpenMap W hW_open).mem_nhds ⟨(b, t), hbt_W, rfl⟩)
          (image_mono hW_sub)
      rw [Filter.mem_map, nhds_prod_eq]
      refine Filter.mem_of_superset (Filter.prod_mem_prod hUτ hcUV) ?_
      rintro ⟨τ', x'⟩ ⟨hτ', ⟨⟨b', t'⟩, hbt', rfl⟩⟩
      change H_fun (τ', c (b', t')) ∈ s
      rw [hH_on_c]
      exact hUτV (show (τ', (b', t')) ∈ Uτ ×ˢ UV from ⟨hτ', hbt'⟩)
    have hcont_out : ContinuousOn H_fun (univ ×ˢ C_out) := by
      refine continuousOn_snd.congr ?_
      rintro ⟨τ, x⟩ ⟨_, hx⟩
      by_cases hrc : x ∈ range c
      · obtain ⟨⟨b, t⟩, rfl⟩ := hrc
        have hge : s34 ≤ t.1 := by
          by_contra hlt; push Not at hlt
          exact hx ⟨(b, t), ⟨mem_univ _, hlt⟩, rfl⟩
        rw [hH_on_c]
        have hle : τ.1 * sHalf ≤ t.1 := by
          have : τ.1 * sHalf ≤ 1 * sHalf := mul_le_mul_of_nonneg_right τ.2.2 (by norm_num [sHalf])
          dsimp only [s34, sHalf] at *
          linarith
        congr 2; ext; exact max_eq_left hle
      · exact hH_out τ x hrc
    exact continuousOn_univ.mp
      ((hcont_in.union_of_isClosed hcont_out (isClosed_univ.prod hC_in_closed)
        (isClosed_univ.prod hC_out_closed)).mono hcov)
  let K : Set X := Subtype.val '' K_sub
  let r : T.carrier → K := fun x ↦ ⟨(pushMap x).val, pushMap x, hpush_mem_K x, rfl⟩
  let r' : C(T.carrier, T.carrier) := ⟨pushMap, by
    have : (fun x ↦ H_fun (1, x)) = pushMap := by
      ext x; by_cases hx : x ∈ range c
      · obtain ⟨⟨b, t⟩, rfl⟩ := hx; simp [hH_on_c, hpush_on_c]
      · exact congrArg Subtype.val ((hH_out 1 x hx).trans (hpush_out x hx).symm)
    rw [← this]
    exact hH_cont.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨K, r, hK_sub_compact.image continuous_subtype_val, ?_, ?_, fun x ↦ (pushMap x).2,
    r', fun _ ↦ rfl, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x.2, hK_sub_int x hx⟩
  · exact Continuous.subtype_mk (continuous_subtype_val.comp r'.continuous) _
  · exact ⟨{
      toFun := fun p ↦ H_fun (unitInterval.symm p.1, p.2)
      continuous_toFun :=
        hH_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x ↦ by
        by_cases hx : x ∈ range c
        · obtain ⟨⟨b, t⟩, rfl⟩ := hx
          change H_fun (unitInterval.symm 0, c (b, t)) = pushMap (c (b, t))
          simp [hH_on_c, hpush_on_c]
        · change H_fun (unitInterval.symm 0, x) = pushMap x
          exact (hH_out _ x hx).trans (hpush_out x hx).symm
      map_one_left := fun x ↦ by
        by_cases hx : x ∈ range c
        · obtain ⟨⟨b, t⟩, rfl⟩ := hx
          change H_fun (unitInterval.symm 1, c (b, t)) = c (b, t)
          rw [unitInterval.symm_one, hH_on_c]
          congr 2; ext; simp [max_eq_left t.2.1]
        · change H_fun (unitInterval.symm 1, x) = x
          exact hH_out _ x hx }⟩

/-- The identity on a compact subsurface factors up to homotopy through
its intrinsic interior. -/
public theorem exists_homotopy_retract_boundary_compl
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] {n : ℕ∞ω}
    (S : CompactSmoothSubsurface M n) (hn : n ≠ 0) :
    ∃ (i : C(S.carrier, ↥(S.boundaryᶜ))) (r : C(↥(S.boundaryᶜ), S.carrier)),
      (r.comp i).Homotopic (ContinuousMap.id S.carrier) := by
  obtain ⟨K, g, _, hK, _, _, f, hf, h⟩ := S.exists_compact_retract_interior hn
  have hi (x : S.carrier) : f x ∈ S.boundaryᶜ := by
    intro hx
    exact (hK (g x).property).2 ⟨f x, hx, hf x⟩
  exact ⟨⟨fun x ↦ ⟨f x, hi x⟩, f.continuous.subtype_mk _⟩, ⟨_, continuous_subtype_val⟩, h⟩

end LeanGeometry.Ilmanen1995
