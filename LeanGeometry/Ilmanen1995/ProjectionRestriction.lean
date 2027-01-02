module

public import LeanGeometry.Ilmanen1995.ProjectedMaterialCut
public import LeanGeometry.Ilmanen1995.FilledMaterialDisks
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # Restricting the endpoint of the projection homotopies

The inclusion of the regular atlas into the filled surface is fixed here.
We identify the material interior using the actual endpoint, so that the
identification extends across the boundary by the same local formula.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {E M T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace Plane M] [TopologicalSpace T] [ChartedSpace Plane T]

/-- The material identification on the interior is the included endpoint of
two deformations on the closed cut. The first fixes its boundary, the second
matches it to the atlas boundary through a diffeomorphism of neighbourhoods. -/
@[expose] public def IsProjectedRestriction (A : EmbeddedShrinkerChartAtlas E) (X : M → E)
    (C O : Set E) (i : A.manifold → T) (Y : Opens M) (l : Y → T) : Prop :=
  let B := X ⁻¹' C
  ∃ (V : Opens A.manifold) (U : Opens M) (g d : Diffeomorph IP IP U V ∞)
      (hB : B ⊆ U) (hY : Y ≤ U) (H K : unitInterval × B → A.manifold),
    A.immersion ⁻¹' C ⊆ V ∧ Continuous H ∧ Continuous K ∧
    (∀ x : B, H (1, x) = (g ⟨x.val, hB x.property⟩).val) ∧
    (∀ x : B, X x.val ∉ O → ∀ t, H (t, x) = H (1, x)) ∧
    (∀ x, K (0, x) = H (1, x)) ∧ (∀ t x, K (t, x) ∈ V) ∧
    (∀ x : B, K (1, x) = (d ⟨x.val, hB x.property⟩).val) ∧
    (∀ x : U, (X x.val ∈ C ↔ A.immersion (d x).val ∈ C) ∧
      (X x.val ∈ O ↔ A.immersion (d x).val ∈ O)) ∧
    (∀ x : B, IsLocalMin (fun z ↦ dist (X x.val) (A.immersion z)) (H (0, x))) ∧
    ∀ x : Y, l x = i (d ⟨x.val, hY x.property⟩).val

private theorem restrict_endpoint
    {A : EmbeddedShrinkerChartAtlas E} {X : M → E} {O : Set E}
    {f : T → E} {W : Opens T} (i : Diffeomorph IP IP A.manifold W ∞)
    (hi : ∀ z, f (i z).val = A.immersion z)
    {Y : Opens M} {Z : Opens T} (hy : (Y : Set M) = X ⁻¹' O) (hz : (Z : Set T) = f ⁻¹' O)
    (hzw : Z ≤ W) {V : Opens A.manifold} {U : Opens M}
    (d : Diffeomorph IP IP U V ∞) (hY : Y ≤ U) (hV : A.immersion ⁻¹' O ⊆ V)
    (hcut : ∀ x : U, X x.val ∈ O ↔ A.immersion (d x).val ∈ O) :
    ∃ e : Diffeomorph IP IP Y Z ∞, ∀ x : Y, (e x).val = (i (d ⟨x.val, hY x.property⟩).val).val := by
  let k : Y → U := fun x ↦ ⟨x.val, hY x.property⟩
  let a : Y → T := fun x ↦ (i (d (k x)).val).val
  have ha : IsLocalDiffeomorph IP IP ∞ a := by
    have hk : IsLocalDiffeomorph IP IP ∞ k := fun x ↦
      IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : U → M))
        (TauCeti.isLocalDiffeomorph_subtype_val (I := IP) (n := ∞) x)
        (TauCeti.isLocalDiffeomorph_subtype_val (I := IP) (n := ∞) (k x))
        (continuous_subtype_val.subtype_mk _).continuousAt
    intro x
    exact ((((hk x).comp (hg := d.isLocalDiffeomorph _)).comp
      (hg := TauCeti.isLocalDiffeomorph_subtype_val (I := IP) (n := ∞) (d (k x)))).comp
      (hg := i.isLocalDiffeomorph _)).comp
      (hg := TauCeti.isLocalDiffeomorph_subtype_val (I := IP) (n := ∞) (i (d (k x)).val))
  have hmem (x : Y) : a x ∈ Z := by
    rw [← SetLike.mem_coe, hz, mem_preimage, show a x = (i (d (k x)).val).val from rfl, hi]
    exact (hcut (k x)).mp (show x.val ∈ X ⁻¹' O by rw [← hy]; exact x.property)
  let b : Y → Z := fun x ↦ ⟨a x, hmem x⟩
  have hb : IsLocalDiffeomorph IP IP ∞ b := fun x ↦
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : Z → T)) (ha x)
      (TauCeti.isLocalDiffeomorph_subtype_val (I := IP) (n := ∞) (b x))
      (ha.isLocalHomeomorph.continuous.subtype_mk _).continuousAt
  have hbij : Bijective b := by
    constructor
    · intro x y hxy
      have h₁ : i (d (k x)).val = i (d (k y)).val :=
        Subtype.ext (congrArg (Subtype.val : Z → T) hxy)
      exact Subtype.ext (congrArg (Subtype.val : U → M)
        (d.injective (Subtype.ext (i.injective h₁))))
    · intro z
      let w : W := ⟨z.val, hzw z.property⟩
      have hz' : A.immersion (i.symm w) ∈ O := by
        rw [← hi, i.apply_symm_apply]
        exact show z.val ∈ f ⁻¹' O by rw [← hz]; exact z.property
      let v : V := ⟨i.symm w, hV hz'⟩
      have hx : (d.symm v).val ∈ Y := by
        rw [← SetLike.mem_coe, hy, mem_preimage, hcut, d.apply_symm_apply]
        exact hz'
      refine ⟨⟨(d.symm v).val, hx⟩, Subtype.ext ?_⟩
      change (i (d (d.symm v)).val).val = z.val
      rw [d.apply_symm_apply]
      exact congrArg Subtype.val (i.apply_symm_apply w)
  refine ⟨hb.diffeomorphOfBijective hbij, fun x ↦ ?_⟩
  rw [hb.coe_diffeomorphOfBijective]

/-- Restrict the adjusted diffeomorphism and compose it with a prescribed
inclusion of the regular atlas. The two open sets are the full preimages. -/
public theorem HasProjectedCut.exists_restriction
    {A : EmbeddedShrinkerChartAtlas E} {X : M → E} {C O : Set E}
    (h : HasProjectedCut A X C O) {f : T → E} {W : Opens T}
    (i : Diffeomorph IP IP A.manifold W ∞) (hi : ∀ z, f (i z).val = A.immersion z)
    {Y : Opens M} {Z : Opens T} (hy : (Y : Set M) = X ⁻¹' O) (hz : (Z : Set T) = f ⁻¹' O)
    (hzw : Z ≤ W) :
    ∃ e : Diffeomorph IP IP Y Z ∞,
      IsProjectedRestriction A X C O (fun z ↦ (i z).val) Y (fun x ↦ (e x).val) := by
  obtain ⟨V, U, g, d, hB, H, K, hV, hc, hc', h1, hrel, h0, hm, hend, hcut, hmin⟩ :=
    h.exists_homotopies
  have hY : Y ≤ U := by
    change (Y : Set M) ⊆ U
    rw [hy]
    exact (preimage_mono h.2.1).trans hB
  obtain ⟨e, he⟩ := restrict_endpoint i hi hy hz hzw d hY
    ((preimage_mono h.2.1).trans hV) (fun x ↦ (hcut x).2)
  refine ⟨e, V, U, g, d, hB, hY, H, K,
    hV, hc, hc', h1, hrel, h0, hm, hend, hcut, ?_, he⟩
  · intro x
    obtain ⟨S, _, ho, _, _, hw⟩ := hmin x
    obtain ⟨_, hs, _, hstrict⟩ := hw.self_of_nhds
    filter_upwards [ho.mem_nhds hs] with z hz'
    by_cases he : z = H (0, x)
    · subst z
      exact le_rfl
    exact (hstrict z hz' he).le

/-- Record a prescribed condition on the actual first slide, before
the second homotopy matches the cut boundaries. -/
@[expose] public def IsProjectedRestrictionWith (A : EmbeddedShrinkerChartAtlas E) (X : M → E)
    (C O : Set E) (i : A.manifold → T) (Y : Opens M) (l : Y → T) (κ : ℝ)
    (R : ∀ (V : Opens A.manifold) (U : Opens M), Diffeomorph IP IP V U ∞ →
      X ⁻¹' C ⊆ U → (unitInterval × (X ⁻¹' C) → A.manifold) → Prop) : Prop :=
  let B := X ⁻¹' C
  ∃ (V : Opens A.manifold) (U : Opens M) (g d : Diffeomorph IP IP U V ∞)
      (hB : B ⊆ U) (hY : Y ≤ U) (H K : unitInterval × B → A.manifold),
    A.immersion ⁻¹' C ⊆ V ∧ Continuous H ∧ Continuous K ∧
    (∀ x : B, H (1, x) = (g ⟨x.val, hB x.property⟩).val) ∧
    (∀ x : B, X x.val ∉ O → ∀ t, H (t, x) = H (1, x)) ∧
    (∀ x, K (0, x) = H (1, x)) ∧ (∀ t x, K (t, x) ∈ V) ∧
    (∀ x : B, K (1, x) = (d ⟨x.val, hB x.property⟩).val) ∧
    (∀ x : U, (X x.val ∈ C ↔ A.immersion (d x).val ∈ C) ∧
      (X x.val ∈ O ↔ A.immersion (d x).val ∈ O)) ∧
    (∀ x : Y, l x = i (d ⟨x.val, hY x.property⟩).val) ∧
    (∀ x : B, dist (X x.val) (A.immersion (H (1, x))) < κ) ∧
    (∀ u x, dist (A.immersion (H (u, x))) (A.immersion (H (1, x))) ≤
      2 * (1 - (u : ℝ)) * dist (X x.val) (A.immersion (H (1, x)))) ∧
    (∀ s t x, dist (A.immersion (K (s, x))) (A.immersion (K (t, x))) < κ) ∧
    R V U g.symm hB H ∧
    (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ) (D : ι → Opens A.manifold),
      Pairwise (Disjoint on fun j ↦ (D j : Set A.manifold)) ∧
      (∀ j, D j ≤ V ∧ Nonempty (Diffeomorph IP IP (D j) CollaredRegion.modelDisk ∞)) ∧
      (∀ j, ∀ y : V, y.val ∈ D j → j ∈ t ∧ X (g.symm y).val ∈ ball (c j) (s j)) ∧
      (∀ z ∈ C \ O, ∀ j ∈ t, z ∉ closedBall (c j) (s j)) ∧
      ∀ x, (∀ j, H (1, x) ∉ D j) → ∀ u, H (u, x) = H (1, x)) ∧
    ∀ x : B, ∃ (W : Set A.manifold) (p : E → A.manifold),
      IsOpen W ∧ H (1, x) ∈ W ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p (X x.val) ∧
      ∀ᶠ y in 𝓝 x, H (0, y) = p (X y.val) ∧ H (0, y) ∈ W ∧
        X y.val - A.immersion (H (0, y)) ∈ TauCeti.normalSubspace IP A.immersion (H (0, y)) ∧
        ∀ w ∈ W, w ≠ H (0, y) →
          dist (X y.val) (A.immersion (H (0, y))) < dist (X y.val) (A.immersion w)

/-- The maps identifying the material interiors extend over the boundary.
Use the very same projection on the same disks in both the nearest-point
formula and the restriction. The position error at the common endpoint and
the diameter of each second track are strictly less than `κ`. The time-zero
projection covers exactly the same disks as the first endpoint, with total
material and immersed diameters less than `κ`. -/
@[expose] public def IsSmallProjectedRestriction (A : EmbeddedShrinkerChartAtlas E) (X : M → E)
    (C O : Set E) (i : A.manifold → T) (Y : Opens M) (l : Y → T) (κ : ℝ) : Prop :=
  IsProjectedRestrictionWith A X C O i Y l κ fun _ _ g hB H ↦
    ∃ (K₃ : Set A.manifold) (S : A.ProjectionStarCover K₃),
      HasWholeProjectionOn S X C O g hB H κ

/-- Both the small chart disks and their assigned whole replacements
are retained for the very endpoint used on the material interior. -/
@[expose] public def IsLabeledProjectedRestriction {A : EmbeddedShrinkerChartAtlas E}
    {K : Set A.manifold} (S : A.ProjectionStarCover K) (X : M → E)
    (C O : Set E) (i : A.manifold → T) (Y : Opens M) (l : Y → T)
    (κ ξ : ℝ) {J : Type} (W : J → Set A.manifold) (L : J → Set M) : Prop :=
  IsProjectedRestrictionWith A X C O i Y l κ fun V _ g hB H ↦
    HasLabeledWholeProjectionOn S X C O g hB H ξ W L ∧
      ∀ z : V, dist (X (g z).val) (A.immersion z.val) < ξ

/-- Prescribed material sets and their assigned whole replacements
are retained for the very endpoint used on the material interior. -/
@[expose] public def IsPrescribedProjectedRestriction {A : EmbeddedShrinkerChartAtlas E}
    {K : Set A.manifold} (S : A.ProjectionStarCover K) (X : M → E)
    (C O : Set E) (i : A.manifold → T) (Y : Opens M) (l : Y → T)
    (κ ξ : ℝ) {J : Type} (W : J → Set A.manifold) (L : J → Set M)
    {γ : Type} (B : γ → Set M) : Prop :=
  IsProjectedRestrictionWith A X C O i Y l κ fun V _ g hB H ↦
    HasPrescribedWholeProjectionOn S X C O g hB H ξ W L B ∧
      ∀ z : V, dist (X (g z).val) (A.immersion z.val) < ξ

omit [TopologicalSpace T] [ChartedSpace Plane T] in
public theorem IsPrescribedProjectedRestriction.labeled {A : EmbeddedShrinkerChartAtlas E}
    {K : Set A.manifold} {S : A.ProjectionStarCover K} {X : M → E}
    {C O : Set E} {i : A.manifold → T} {Y : Opens M} {l : Y → T}
    {κ ξ : ℝ} {J γ : Type} {W : J → Set A.manifold} {L : J → Set M} {B : γ → Set M}
    (h : IsPrescribedProjectedRestriction S X C O i Y l κ ξ W L B) :
    IsLabeledProjectedRestriction S X C O i Y l κ ξ W L := by
  obtain ⟨V, U, g, d, hB, hY, H, K', hV, hc, hc', h1, hrel, h0, hm, hend, hcut,
    he, hx, ht, hd, ⟨hp, hcl⟩, hrest⟩ := h
  exact ⟨V, U, g, d, hB, hY, H, K', hV, hc, hc', h1, hrel, h0, hm, hend, hcut,
    he, hx, ht, hd, ⟨hp.labeled, hcl⟩, hrest⟩

omit [TopologicalSpace T] [ChartedSpace Plane T] in
public theorem IsLabeledProjectedRestriction.small {A : EmbeddedShrinkerChartAtlas E}
    {K : Set A.manifold} {S : A.ProjectionStarCover K} {X : M → E}
    {C O : Set E} {i : A.manifold → T} {Y : Opens M} {l : Y → T}
    {κ ξ : ℝ} {J : Type} {W : J → Set A.manifold} {L : J → Set M}
    (h : IsLabeledProjectedRestriction S X C O i Y l κ ξ W L) (hle : ξ ≤ κ) :
    IsSmallProjectedRestriction A X C O i Y l κ := by
  obtain ⟨V, U, g, d, hB, hY, H, K', hV, hc, hc', h1, hrel, h0, hm, hend, hcut,
    he, hx, ht, hd, ⟨hp, _⟩, hrest⟩ := h
  exact ⟨V, U, g, d, hB, hY, H, K', hV, hc, hc', h1, hrel, h0, hm, hend, hcut,
    he, hx, ht, hd, ⟨K, S, hp.whole.mono hle⟩, hrest⟩

omit [TopologicalSpace T] [ChartedSpace Plane T] in
public theorem IsSmallProjectedRestriction.restriction
    {A : EmbeddedShrinkerChartAtlas E} {X : M → E} {C O : Set E}
    {i : A.manifold → T} {Y : Opens M} {l : Y → T} {κ : ℝ}
    (h : IsSmallProjectedRestriction A X C O i Y l κ) :
    IsProjectedRestriction A X C O i Y l := by
  obtain ⟨V, U, g, d, hB, hY, H, K, hV, hc, hc', h1, hrel, h0, hm, hend, hcut,
    he, _, _, _, _, _, hmin⟩ := h
  refine ⟨V, U, g, d, hB, hY, H, K, hV, hc, hc', h1, hrel, h0, hm, hend, hcut, ?_, he⟩
  intro x
  obtain ⟨S, _, ho, _, _, hw⟩ := hmin x
  obtain ⟨_, hs, _, hstrict⟩ := hw.self_of_nhds
  filter_upwards [ho.mem_nhds hs] with z hz'
  by_cases he : z = H (0, x)
  · subst z
    exact le_rfl
  exact (hstrict z hz' he).le

private theorem exists_restriction_with
    {A : EmbeddedShrinkerChartAtlas E} {X : M → E} {C O : Set E} {κ : ℝ}
    (R : ∀ (V : Opens A.manifold) (U : Opens M), Diffeomorph IP IP V U ∞ →
      X ⁻¹' C ⊆ U → (unitInterval × (X ⁻¹' C) → A.manifold) → Prop)
    (hOC : O ⊆ C) {V : Opens A.manifold} {U : Opens M} (g : Diffeomorph IP IP V U ∞)
    (hB : X ⁻¹' C ⊆ U) (hV : A.immersion ⁻¹' C ⊆ V)
    {K₃ : Set A.manifold} {S : A.ProjectionStarCover K₃}
    (H : unitInterval × (X ⁻¹' C) → A.manifold)
    (hwhole : HasWholeProjectionOn S X C O g hB H κ) (hR : R V U g hB H)
    (F : A.manifold → E) (e : Diffeomorph IP IP A.manifold A.manifold ∞)
    (he : ∀ y : V, F y.val = X (g y).val)
    (hfix : ∀ y ∉ V, e y = y ∧ e.symm y = y)
    (hclose : ∀ y : V, dist (F y.val) (A.immersion y.val) < κ)
    (hhom : HasSmallSupportedHomotopy e V A.immersion κ)
    (hclosed : ∀ y ∈ V, F (e y) ∈ C ↔ A.immersion y ∈ C)
    (hopen : ∀ y ∈ V, F (e y) ∈ O ↔ A.immersion y ∈ O)
    {f : T → E} {W : Opens T}
    (i : Diffeomorph IP IP A.manifold W ∞) (hi : ∀ z, f (i z).val = A.immersion z)
    {Y : Opens M} {Z : Opens T} (hy : (Y : Set M) = X ⁻¹' O) (hz : (Z : Set T) = f ⁻¹' O)
    (hzw : Z ≤ W) :
    ∃ e : Diffeomorph IP IP Y Z ∞,
      IsProjectedRestrictionWith A X C O (fun z ↦ (i z).val) Y (fun x ↦ (e x).val) κ R := by
  let B := X ⁻¹' C
  obtain ⟨ι, t, c, s, D, ha, hdis, hD, hball, hc, h1, hoff, hdist, hmin⟩ := hwhole.1
  obtain ⟨L, hL, h0, hend, _, hm, hdiam⟩ := hhom.symm
  have hiff (z : A.manifold) : z ∈ V ↔ e.symm z ∈ V := by
    constructor
    · intro hz
      rw [← hend]
      exact hm _ _ hz
    · intro hz
      by_contra hn
      exact hn ((hfix _ hn).2 ▸ hz)
  let d := g.symm.trans (e.symm.subtype hiff)
  let K (p : unitInterval × B) := L (p.1, H (1, p.2))
  have hcut (x : U) : (X x.val ∈ C ↔ A.immersion (d x).val ∈ C) ∧
      (X x.val ∈ O ↔ A.immersion (d x).val ∈ O) := by
    have hF : F (e (d x).val) = X x.val := by
      simp only [d, Diffeomorph.coe_trans, comp_apply, e.symm.subtype_apply_coe,
        e.apply_symm_apply, he, g.apply_symm_apply]
    rw [← hF]
    exact ⟨hclosed _ (d x).property, hopen _ (d x).property⟩
  have hY : Y ≤ U := by
    change (Y : Set M) ⊆ U
    rw [hy]
    exact (preimage_mono hOC).trans hB
  obtain ⟨l, hl⟩ := restrict_endpoint i hi hy hz hzw d hY
    ((preimage_mono hOC).trans hV) (fun x ↦ (hcut x).2)
  refine ⟨l, V, U, g.symm, d, hB, hY, H, K, hV, hc,
    hL.comp (continuous_fst.prodMk (hc.comp (continuous_const.prodMk continuous_snd))),
    h1, ?_, fun x ↦ h0 _, ?_, ?_, hcut, hl, ?_, ?_, fun a b x ↦ hdiam a b _,
    hR, ⟨ι, t, c, s, D, hdis, hD, hball, ha, ?_⟩, ?_⟩
  · intro x hx u
    rw [h1]
    apply hoff
    intro j hj
    obtain ⟨ht, hb⟩ := hball j (g.symm ⟨x.val, hB x.property⟩) hj
    rw [g.apply_symm_apply] at hb
    exact ha _ ⟨x.property, hx⟩ j ht (ball_subset_closedBall hb)
  · intro u x
    apply hm
    rw [h1]
    exact Subtype.property _
  · intro x
    change L (1, H (1, x)) = (e.symm.subtype hiff (g.symm ⟨x.val, hB x.property⟩)).val
    rw [hend, h1, e.symm.subtype_apply_coe]
  · intro x
    have hh := hclose (g.symm ⟨x.val, hB x.property⟩)
    rw [he, g.apply_symm_apply] at hh
    rw [h1]
    exact hh
  · intro u x
    rw [h1]
    exact hdist u x
  · intro x hx u
    rw [h1] at hx ⊢
    exact hoff x hx u
  · intro x
    rw [h1]
    exact hmin x

/-- The interior correspondence induced by the small adjustment retains
the local projection data on the entire closed cut. -/
public theorem HasSmallProjectedCut.exists_restriction
    {A : EmbeddedShrinkerChartAtlas E} {X : M → E} {C O : Set E} {κ : ℝ}
    (h : HasSmallProjectedCut A X C O κ) {f : T → E} {W : Opens T}
    (i : Diffeomorph IP IP A.manifold W ∞) (hi : ∀ z, f (i z).val = A.immersion z)
    {Y : Opens M} {Z : Opens T} (hy : (Y : Set M) = X ⁻¹' O) (hz : (Z : Set T) = f ⁻¹' O)
    (hzw : Z ≤ W) :
    ∃ e : Diffeomorph IP IP Y Z ∞,
      IsSmallProjectedRestriction A X C O (fun z ↦ (i z).val) Y (fun x ↦ (e x).val) κ := by
  obtain ⟨_, hOC, V, U, g, hB, hV, ⟨K₃, S, H, hwhole⟩,
    F, e, he, hfix, hclose, hhom, hclosed, hopen⟩ := h
  exact exists_restriction_with (fun _ _ g hB H ↦
    ∃ (K : Set A.manifold) (P : A.ProjectionStarCover K), HasWholeProjectionOn P X C O g hB H κ)
    hOC g hB hV H hwhole ⟨K₃, S, hwhole⟩ F e he hfix hclose hhom hclosed hopen i hi hy hz hzw

/-- The two-stage identification retains the original labels and the same
fixed star formulas, at the finer tolerance of the first slide. -/
public theorem HasLabeledProjectedCut.exists_restriction
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} {S : A.ProjectionStarCover K}
    {X : M → E} {C O : Set E} {κ ξ : ℝ} {J : Type}
    {W₀ : J → Set A.manifold} {L : J → Set M}
    (h : HasLabeledProjectedCut S X C O κ ξ W₀ L) (hle : ξ ≤ κ)
    {f : T → E} {W : Opens T}
    (i : Diffeomorph IP IP A.manifold W ∞) (hi : ∀ z, f (i z).val = A.immersion z)
    {Y : Opens M} {Z : Opens T} (hy : (Y : Set M) = X ⁻¹' O) (hz : (Z : Set T) = f ⁻¹' O)
    (hzw : Z ≤ W) :
    ∃ e : Diffeomorph IP IP Y Z ∞,
      IsLabeledProjectedRestriction S X C O (fun z ↦ (i z).val) Y (fun x ↦ (e x).val) κ ξ W₀ L := by
  obtain ⟨_, hOC, V, U, g, hB, hV, ⟨H, hp⟩,
    F, e, he, hfix, hclose, hhom, hclosed, hopen⟩ := h
  exact exists_restriction_with (fun V _ g hB H ↦ HasLabeledWholeProjectionOn S X C O g hB H ξ W₀ L ∧
      ∀ z : V, dist (X (g z).val) (A.immersion z.val) < ξ)
    hOC g hB hV H (hp.whole.mono hle) ⟨hp, fun z ↦ by rw [← he]; exact hclose z⟩
    F e he hfix (fun y ↦ (hclose y).trans_le hle) hhom hclosed hopen i hi hy hz hzw

/-- Restrict the very same adjusted map while retaining every assigned
material exception on the first slide. -/
public theorem HasPrescribedProjectedCut.exists_restriction
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} {S : A.ProjectionStarCover K}
    {X : M → E} {C O : Set E} {κ ξ : ℝ} {J γ : Type} {B : γ → Set M}
    {W₀ : J → Set A.manifold} {L : J → Set M}
    (h : HasPrescribedProjectedCut S X C O κ ξ W₀ L B) (hle : ξ ≤ κ)
    {f : T → E} {W : Opens T}
    (i : Diffeomorph IP IP A.manifold W ∞) (hi : ∀ z, f (i z).val = A.immersion z)
    {Y : Opens M} {Z : Opens T} (hy : (Y : Set M) = X ⁻¹' O) (hz : (Z : Set T) = f ⁻¹' O)
    (hzw : Z ≤ W) :
    ∃ e : Diffeomorph IP IP Y Z ∞,
      IsPrescribedProjectedRestriction S X C O (fun z ↦ (i z).val) Y (fun x ↦ (e x).val) κ ξ W₀ L B := by
  obtain ⟨_, hOC, V, U, g, hB, hV, ⟨H, hp⟩,
    F, e, he, hfix, hclose, hhom, hclosed, hopen⟩ := h
  exact exists_restriction_with (fun V _ g hB H ↦ HasPrescribedWholeProjectionOn S X C O g hB H ξ W₀ L B ∧
      ∀ z : V, dist (X (g z).val) (A.immersion z.val) < ξ)
    hOC g hB hV H (hp.labeled.whole.mono hle) ⟨hp, fun z ↦ by rw [← he]; exact hclose z⟩
    F e he hfix (fun y ↦ (hclose y).trans_le hle) hhom hclosed hopen i hi hy hz hzw

omit [TopologicalSpace T] [ChartedSpace Plane T] in
/-- The chosen interior immersion in the filling stays within twice
the tolerance of the material position, without choosing a new map. -/
public theorem IsSmallProjectedRestriction.dist_lt
    {A : EmbeddedShrinkerChartAtlas E} {X : M → E} {C O : Set E}
    {i : A.manifold → T} {f : T → E} {Y : Opens M} {l : Y → T} {κ : ℝ}
    (h : IsSmallProjectedRestriction A X C O i Y l κ) (hi : ∀ z, f (i z) = A.immersion z)
    (hy : (Y : Set M) ⊆ X ⁻¹' C) (x : Y) :
    dist (X x.val) (f (l x)) < 2 * κ := by
  obtain ⟨V, U, g, d, hB, hY, H, K, _, _, _, _, _, h0, _, hend, _, he, hclose, _, hd, _⟩ := h
  let z : X ⁻¹' C := ⟨x.val, hy x.property⟩
  have hK : f (l x) = A.immersion (K (1, z)) := by
    rw [he, hi, hend]
  rw [hK, two_mul]
  refine (dist_triangle _ (A.immersion (H (1, z))) _).trans_lt (add_lt_add (hclose z) ?_)
  rw [← h0]
  exact hd _ _ _

end LeanGeometry.Ilmanen1995
