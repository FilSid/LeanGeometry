module

public import LeanGeometry.Ilmanen1995.WholeProjectionComparison
public import LeanGeometry.Ilmanen1995.MaterialProjection
public import LeanGeometry.Ilmanen1995.ExcisedSliceTransversality
public import LeanGeometry.Ilmanen1995.Theorem1LimitCuts
public import LeanGeometry.Ilmanen1995.SupportedHomotopy
public import LeanGeometry.Ilmanen1995.SmallVerticalHomotopy
import LeanGeometry.Ilmanen1995.CompactComparisonWindows
import LeanGeometry.Ilmanen1995.ExcisedComparisonDomain
import LeanGeometry.Ilmanen1995.ExcisedSliceAdjustments
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Tactic.Linarith

/-! # Projection on the compact excised slice, including the replacement disks

Ilmanen (1995), pp. 24–25. Use the original parameter manifold. Choose the
projection tolerance before the slice index, then choose regular levels avoiding
the material images of all enlarged disks. The first homotopy is relative to the
boundary. The same neighbourhood diffeomorphism is used for level adjustment.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped Classical ContDiff Manifold
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section Cut

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace Plane M]

/-- A comparison defined across the boundary. The first deformation is relative to
the material boundary `X ⁻¹' (C \ O)`. The adjustment `e` acts on the atlas, preserving
its open neighbourhood during the deformation and matching both cuts at the end. -/
@[expose] public def HasProjectedCut (A : EmbeddedShrinkerChartAtlas E) (X : M → E)
    (C O : Set E) : Prop :=
  IsOpen O ∧ O ⊆ C ∧
  ∃ (V : Opens A.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞)
      (hU : X ⁻¹' C ⊆ U), A.immersion ⁻¹' C ⊆ V ∧
    (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
      (∀ z ∈ C \ O, ∀ i ∈ t, z ∉ closedBall (c i) (s i)) ∧
      HasMaterialProjection A X g (X ⁻¹' C) hU t c s) ∧
    ∃ (F : A.manifold → E) (e : Diffeomorph IP IP A.manifold A.manifold ∞),
      (∀ y : V, F y.val = X (g y).val) ∧
      (∀ y ∉ V, e y = y ∧ e.symm y = y) ∧
      HasSupportedHomotopy e V ∧
      (∀ y ∈ V, F (e y) ∈ C ↔ A.immersion y ∈ C) ∧
      ∀ y ∈ V, F (e y) ∈ O ↔ A.immersion y ∈ O

/-- The two errors controlled before selecting the levels are the distance
between corresponding positions and the diameter of each track of the
second deformation, measured by the atlas immersion. The same tolerance
bounds the total diameters of the enlarged disks on each side. -/
@[expose] public def HasSmallProjectedCut (A : EmbeddedShrinkerChartAtlas E) (X : M → E)
    (C O : Set E) (κ : ℝ) : Prop :=
  IsOpen O ∧ O ⊆ C ∧
  ∃ (V : Opens A.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞)
      (hU : X ⁻¹' C ⊆ U), A.immersion ⁻¹' C ⊆ V ∧
    (∃ (K : Set A.manifold) (S : A.ProjectionStarCover K)
        (H : unitInterval × (X ⁻¹' C) → A.manifold), HasWholeProjectionOn S X C O g hU H κ) ∧
    ∃ (F : A.manifold → E) (e : Diffeomorph IP IP A.manifold A.manifold ∞),
      (∀ y : V, F y.val = X (g y).val) ∧
      (∀ y ∉ V, e y = y ∧ e.symm y = y) ∧
      (∀ y : V, dist (F y.val) (A.immersion y.val) < κ) ∧
      HasSmallSupportedHomotopy e V A.immersion κ ∧
      (∀ y ∈ V, F (e y) ∈ C ↔ A.immersion y ∈ C) ∧
      ∀ y ∈ V, F (e y) ∈ O ↔ A.immersion y ∈ O

/-- The same two-stage comparison with retained chart labels on the
original material surface and a fixed star cover. The first-slide tolerance can be chosen after the labels. -/
@[expose] public def HasLabeledProjectedCut {A : EmbeddedShrinkerChartAtlas E}
    {K : Set A.manifold} (S : A.ProjectionStarCover K) (X : M → E)
    (C O : Set E) (κ ξ : ℝ) {J : Type} (W : J → Set A.manifold) (L : J → Set M) : Prop :=
  IsOpen O ∧ O ⊆ C ∧
  ∃ (V : Opens A.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞)
      (hU : X ⁻¹' C ⊆ U), A.immersion ⁻¹' C ⊆ V ∧
    (∃ H, HasLabeledWholeProjectionOn S X C O g hU H ξ W L) ∧
    ∃ (F : A.manifold → E) (e : Diffeomorph IP IP A.manifold A.manifold ∞),
      (∀ y : V, F y.val = X (g y).val) ∧
      (∀ y ∉ V, e y = y ∧ e.symm y = y) ∧
      (∀ y : V, dist (F y.val) (A.immersion y.val) < ξ) ∧
      HasSmallSupportedHomotopy e V A.immersion κ ∧
      (∀ y ∈ V, F (e y) ∈ C ↔ A.immersion y ∈ C) ∧
      ∀ y ∈ V, F (e y) ∈ O ↔ A.immersion y ∈ O

/-- Choose the cut only after incorporating any given finite family of
material exceptions. The slide and the second adjustment are unchanged. -/
@[expose] public def HasPrescribedProjectedCut {A : EmbeddedShrinkerChartAtlas E}
    {K : Set A.manifold} (S : A.ProjectionStarCover K) (X : M → E)
    (C O : Set E) (κ ξ : ℝ) {J : Type} (W : J → Set A.manifold) (L : J → Set M)
    {γ : Type} (B : γ → Set M) : Prop :=
  IsOpen O ∧ O ⊆ C ∧
  ∃ (V : Opens A.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞)
      (hU : X ⁻¹' C ⊆ U), A.immersion ⁻¹' C ⊆ V ∧
    (∃ H, HasPrescribedWholeProjectionOn S X C O g hU H ξ W L B) ∧
    ∃ (F : A.manifold → E) (e : Diffeomorph IP IP A.manifold A.manifold ∞),
      (∀ y : V, F y.val = X (g y).val) ∧
      (∀ y ∉ V, e y = y ∧ e.symm y = y) ∧
      (∀ y : V, dist (F y.val) (A.immersion y.val) < ξ) ∧
      HasSmallSupportedHomotopy e V A.immersion κ ∧
      (∀ y ∈ V, F (e y) ∈ C ↔ A.immersion y ∈ C) ∧
      ∀ y ∈ V, F (e y) ∈ O ↔ A.immersion y ∈ O

public theorem HasPrescribedProjectedCut.labeled {A : EmbeddedShrinkerChartAtlas E}
    {K : Set A.manifold} {S : A.ProjectionStarCover K} {X : M → E}
    {C O : Set E} {κ ξ : ℝ} {J γ : Type} {W : J → Set A.manifold}
    {L : J → Set M} {B : γ → Set M} (h : HasPrescribedProjectedCut S X C O κ ξ W L B) :
    HasLabeledProjectedCut S X C O κ ξ W L := by
  obtain ⟨ho, hs, V, U, g, hB, hV, ⟨H, hπ⟩, hadj⟩ := h
  exact ⟨ho, hs, V, U, g, hB, hV, ⟨H, hπ.labeled⟩, hadj⟩

public theorem HasLabeledProjectedCut.small {A : EmbeddedShrinkerChartAtlas E}
    {K : Set A.manifold} {S : A.ProjectionStarCover K} {X : M → E}
    {C O : Set E} {κ ξ : ℝ} {J : Type} {W : J → Set A.manifold} {L : J → Set M}
    (h : HasLabeledProjectedCut S X C O κ ξ W L) (hle : ξ ≤ κ) :
    HasSmallProjectedCut A X C O κ := by
  obtain ⟨ho, hs, V, U, g, hB, hV, ⟨H, hπ⟩, F, e, he, hfix, hclose, hadj⟩ := h
  exact ⟨ho, hs, V, U, g, hB, hV, ⟨K, S, H, hπ.whole.mono hle⟩,
    F, e, he, hfix, fun y ↦ (hclose y).trans_le hle, hadj⟩

public theorem HasSmallProjectedCut.projected {A : EmbeddedShrinkerChartAtlas E}
    {X : M → E} {C O : Set E} {κ : ℝ} (h : HasSmallProjectedCut A X C O κ) :
    HasProjectedCut A X C O := by
  obtain ⟨ho, hs, V, U, g, hB, hV, hp, F, e, he, hfix, _, hhom, hrest⟩ := h
  obtain ⟨_, _, H, ⟨ι, t, c, s, D, ha, hon⟩, _⟩ := hp
  exact ⟨ho, hs, V, U, g, hB, hV, ⟨ι, t, c, s, ha, D, H, hon⟩,
    F, e, he, hfix, hhom.supported, hrest⟩

public theorem HasSmallProjectedCut.mono {A : EmbeddedShrinkerChartAtlas E}
    {X : M → E} {C O : Set E} {κ ρ : ℝ} (h : HasSmallProjectedCut A X C O κ) (hle : κ ≤ ρ) :
    HasSmallProjectedCut A X C O ρ := by
  obtain ⟨ho, hs, V, U, g, hB, hV, hp, F, e, he, hfix, hd,
    ⟨H, hc, h0, h1, hout, hin, hd'⟩, hrest⟩ := h
  obtain ⟨A₀, S, π, hπ⟩ := hp
  exact ⟨ho, hs, V, U, g, hB, hV, ⟨A₀, S, π, hπ.mono hle⟩,
    F, e, he, hfix, fun y ↦ (hd y).trans_le hle,
    ⟨H, hc, h0, h1, hout, hin, fun s t x ↦ (hd' s t x).trans_le hle⟩, hrest⟩

/-- Restricting the adjusted comparison gives all of both open preimages. -/
public theorem HasProjectedCut.openPartsDiffeomorphic {A : EmbeddedShrinkerChartAtlas E}
    {X : M → E} {C O : Set E} (h : HasProjectedCut A X C O) (hX : Continuous X) :
    OpenPartsDiffeomorphic (X ⁻¹' O) (A.immersion ⁻¹' O) := by
  obtain ⟨ho, hsub, V, U, g, hU, hV, _, F, e, he, hfix, _, _, hmatch⟩ := h
  exact OpenPartsDiffeomorphic.of_adjustment g e he ((preimage_mono hsub).trans hV)
    ((preimage_mono hsub).trans hU) hfix hmatch hX A.continuous_immersion ho

/-- The two deformations on the closed material cut, in order. First the
local projection is deformed relative to the boundary to a diffeomorphism
of neighbourhoods. Its adjustment stays in the atlas neighbourhood and
matches both entire cuts, so also their boundaries. -/
public theorem HasProjectedCut.exists_homotopies {A : EmbeddedShrinkerChartAtlas E}
    {X : M → E} {C O : Set E} (h : HasProjectedCut A X C O) :
    let B := X ⁻¹' C
    ∃ (V : Opens A.manifold) (U : Opens M) (g d : Diffeomorph IP IP U V ∞)
        (hB : B ⊆ U) (H K : unitInterval × B → A.manifold),
      A.immersion ⁻¹' C ⊆ V ∧ Continuous H ∧ Continuous K ∧
      (∀ x : B, H (1, x) = (g ⟨x.val, hB x.property⟩).val) ∧
      (∀ x : B, X x.val ∉ O → ∀ t, H (t, x) = H (1, x)) ∧
      (∀ x, K (0, x) = H (1, x)) ∧ (∀ t x, K (t, x) ∈ V) ∧
      (∀ x : B, K (1, x) = (d ⟨x.val, hB x.property⟩).val) ∧
      (∀ x : U, (X x.val ∈ C ↔ A.immersion (d x).val ∈ C) ∧
        (X x.val ∈ O ↔ A.immersion (d x).val ∈ O)) ∧
      ∀ x : B, ∃ (W : Set A.manifold) (p : E → A.manifold),
        IsOpen W ∧ H (1, x) ∈ W ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p (X x.val) ∧
        ∀ᶠ y in 𝓝 x, H (0, y) = p (X y.val) ∧ H (0, y) ∈ W ∧
          X y.val - A.immersion (H (0, y)) ∈ TauCeti.normalSubspace IP A.immersion (H (0, y)) ∧
          ∀ w ∈ W, w ≠ H (0, y) →
            dist (X y.val) (A.immersion (H (0, y))) < dist (X y.val) (A.immersion w) := by
  intro B
  obtain ⟨_, _, V, U, g, hB, hV, ⟨_, _, _, _, ha, hp⟩,
    F, e, he, hfix, hhom, hclosed, hopen⟩ := h
  obtain ⟨H, hc, h1, hrel, _, hmin⟩ :=
    hp.exists_relative_homotopy (X ⁻¹' (C \ O)) (fun _ hx ↦ ha _ hx)
  obtain ⟨L, hL, h0, hend, _, hm⟩ := hhom.symm
  have hiff (z : A.manifold) : z ∈ V ↔ e.symm z ∈ V := by
    constructor
    · intro hz
      rw [← hend]
      exact hm _ _ hz
    · intro hz
      by_contra hn
      exact hn ((hfix _ hn).2 ▸ hz)
  let f : Diffeomorph IP IP V V ∞ := e.symm.subtype hiff
  let d := g.symm.trans f
  let K (p : unitInterval × B) := L (p.1, H (1, p.2))
  refine ⟨V, U, g.symm, d, hB, H, K, hV, hc,
    hL.comp (continuous_fst.prodMk (hc.comp (continuous_const.prodMk continuous_snd))),
    h1, fun x hx t ↦ (hrel x ⟨x.property, hx⟩ t).trans (h1 x).symm,
    fun x ↦ h0 _, ?_, ?_, ?_, ?_⟩
  · intro t x
    apply hm
    rw [h1]
    exact Subtype.property _
  · intro x
    change L (1, H (1, x)) = (e.symm.subtype hiff (g.symm ⟨x.val, hB x.property⟩)).val
    rw [hend, h1, e.symm.subtype_apply_coe]
  · intro x
    have hF : F (e (d x).val) = X x.val := by
      simp only [d, f, Diffeomorph.coe_trans, comp_apply, e.symm.subtype_apply_coe,
        e.apply_symm_apply, he, g.apply_symm_apply]
    rw [← hF]
    exact ⟨hclosed _ (d x).property, hopen _ (d x).property⟩
  · intro x
    rw [h1]
    exact hmin x

end Cut

private theorem ExcisedSliceBuffer.avoids_obstacles
    {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace Plane M] [TopologicalSpace N] [ChartedSpace Plane N]
    {Q Z : Set E} {cap r : E → ℝ} {a b δ R : ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ)
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    {X : M → E} {f : N → E} {ι : Type} {t : Finset ι} {c : ι → E} {s : ι → ℝ}
    (ho : IsRegularSeamFreeSphere X f t c s 0 R)
    (hi : ∀ q ∈ Z, IsRegularSeamFreeSphere X f t c s q (r q)) :
    ∀ z ∈ (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) \
      (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)), ∀ i ∈ t, z ∉ closedBall (c i) (s i) := by
  rintro z ⟨⟨hRz, hholes⟩, hn⟩ i hit
  by_cases hz : z ∈ ball (0 : E) R
  · obtain ⟨q, hq, hqz⟩ := mem_iUnion₂.mp (by_contradiction fun h ↦ hn ⟨hz, h⟩)
    have hsmall : closedBall q (r q) ⊆ closedBall q (4 * δ) :=
      closedBall_subset_closedBall (by linarith only [H.width_pos, (hr q hq).2])
    have hqZ : q ∈ Z := by
      by_contra hno
      exact disjoint_left.mp (H.outside q hq hno) (hsmall hqz)
        (closedBall_subset_closedBall hR.2.le hRz)
    apply disjoint_left.mp ((hi q hqZ).disjoint i hit)
    exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hqz) (le_of_not_gt fun h ↦
      hholes (mem_iUnion₂.mpr ⟨q, hq, mem_ball.mpr h⟩)))
  exact disjoint_left.mp (ho.disjoint i hit)
    (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hRz) (not_lt.mp (mt mem_ball.mpr hz))))

namespace UnconditionalShrinkerAtlasData

open ProperImmersedSurfaceSlice

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}
    {m : ℝ → Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {M' N : Type*} [TopologicalSpace M'] [ChartedSpace Plane M'] [LindelofSpace M']
    [IsManifold IP ∞ M'] [TopologicalSpace N] [ChartedSpace Plane N] [LindelofSpace N]
    [IsManifold IP ∞ N] {X : ℕ → M' → E} {f : N → E}

/-- Allow arbitrary prescribed connected material sets of small total
image diameter, even when the sets overlap and their count varies. Only
those meeting a compact neighborhood of the possible cuts enter the merger.
Each one meeting the chosen closed cut lies in a single replacement disk. -/
public theorem eventually_exists_prescribed_projected_cut
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    {Z : Set E} {a b δ : ℝ} {cap : E → ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K₃ : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K₃)
        (n : ℕ) (W₀ : Fin n → Set D.atlas.manifold) (lab : Fin n → D.atlas.ι),
      IsCompact K₃ ∧ (∀ i, IsOpen (W₀ i)) ∧ K₃ ⊆ ⋃ i, W₀ i ∧
      (∀ i, W₀ i ⊆ range (D.atlas.ιMap (lab i))) ∧
    ∀ {ξ : ℝ}, 0 < ξ → ∃ τ₀ > 0, ∀ᶠ j in atTop,
    ∀ {γ : Type} [Fintype γ] (E₀ : γ → Set M'),
      (∀ i, IsPreconnected (E₀ i) ∧ Bornology.IsBounded (X j '' E₀ i)) →
      (∑ i, Metric.diam (X j '' E₀ i)) < τ₀ →
    ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
      (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        IsRegularSeamFreeSphere (X j) f t c s 0 R ∧
        ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) f t c s q (r q)) ∧
      HasPrescribedProjectedCut S₀ (X j) (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))
        (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) κ ξ W₀ (fun i ↦ u '' D.compSet (lab i) j) E₀ := by
  obtain ⟨K, hK, hKQ, ho, hi, hcuts⟩ := H.exists_compact_comparison_set
  obtain ⟨ζ, ρ, η, hζ, hρ, hη, hadj⟩ := H.exists_small_supported_slice_adjustments
    (M := M') (L := N) D.atlas.contMDiff_immersion D.isCompact_preimage hκ
  obtain ⟨w, hw, hsafe⟩ := hK.exists_cthickening_subset_open hQ.2.2.2.1.isOpen_compl hKQ
  have hKw : K ⊆ cthickening w K := self_subset_cthickening _
  obtain ⟨K₃, S₀, hK₃, hh⟩ := D.eventually_exists_prescribed_whole_comparison (M' := M')
    h hsel hQ hd hε hnested hK.cthickening hsafe
  obtain ⟨n, W₀, lab, ho', hc', hl, hcmp⟩ := hh hρ
  refine ⟨K₃, S₀, n, W₀, lab, hK₃, ho', hc', hl, ?_⟩
  intro ξ hξ
  obtain ⟨τ₀, hτ₀, htail⟩ := hcmp (lt_min hζ hξ) (lt_min hη hξ)
  refine ⟨min τ₀ w, lt_min hτ₀ hw, ?_⟩
  filter_upwards [htail] with j hj
  intro γ _ E₀ hE hdiam
  obtain ⟨V, U, g, hVw, hU, F, heq, hsm, hclose, hmer⟩ := hj
  have hV := (preimage_mono (f := D.atlas.immersion) hKw).trans hVw
  let active := fun i ↦ (E₀ i ∩ (X j ⁻¹' K)).Nonempty
  let I := {i // active i}
  let E' (i : I) := u ⁻¹' E₀ i.val
  have hIm (i : I) : (S (D.diag j)).position '' E' i = X j '' E₀ i.val := by
    rw [hu, image_comp, show u '' E' i = E₀ i.val from u.surjective.image_preimage _]
  have hsub (i : I) : E' i ⊆ U := by
    obtain ⟨y, hy, hyK⟩ := i.property
    intro x hx
    apply hU
    rw [mem_preimage, hu, comp_apply]
    apply thickening_subset_cthickening
    refine mem_thickening_iff.mpr ⟨X j y, hyK, ?_⟩
    have hd := (Finset.single_le_sum (f := fun k ↦ Metric.diam (X j '' E₀ k))
      (fun _ _ ↦ Metric.diam_nonneg) (Finset.mem_univ i.val)).trans_lt (lt_min_iff.mp hdiam).2
    exact (Metric.dist_le_diam_of_mem (hE i.val).2 (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy)).trans_lt hd
  have hE' (i : I) : IsConnected (E' i) ∧ E' i ⊆ U ∧
      Bornology.IsBounded ((S (D.diag j)).position '' E' i) := by
    rw [hIm]
    have hc : IsConnected (E₀ i.val) := ⟨i.property.mono inter_subset_left, (hE i.val).1⟩
    exact ⟨hc.preimage_of_isOpenMap u.injective u.toHomeomorph.isOpenMap
      (fun x _ ↦ u.surjective x), hsub i, (hE i.val).2⟩
  have hdiam' : (∑ i, Metric.diam ((S (D.diag j)).position '' E' i)) < τ₀ := by
    simp only [hIm]
    have ht := (lt_min_iff.mp hdiam).1
    rw [← Fintype.sum_subtype_add_sum_subtype active (fun i ↦ Metric.diam (X j '' E₀ i))] at ht
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ Metric.diam_nonneg)).trans_lt ht
  obtain ⟨ι, t, c, s, hs, hsum, hvel, hproj⟩ := hmer E' hE' hdiam'
  obtain ⟨R, hR, r, hr, hout, hin, e, hfix, hhom, hclosed, hmatch⟩ := hadj V
    (fun _ hx ↦ hV (ho hx)) (fun q hq _ hx ↦ hV (hi q hq hx))
    F hsm (fun y hy ↦ (lt_min_iff.mp (hclose y hy)).1) t c s hs
    (lt_min_iff.mp hsum).1 hvel (X j) (hX j) f hf
  let C := closedBall (0 : E) R \ ⋃ q ∈ Q, ball q (r q)
  let O := ball (0 : E) R \ ⋃ q ∈ Q, closedBall q (r q)
  have hO : IsOpen O := by
    unfold O
    rw [H.sdiff_biUnion (ball_subset_closedBall.trans (closedBall_subset_closedBall hR.2.le))
      (fun q hq ↦ closedBall_subset_closedBall (by linarith only [H.width_pos, (hr q hq).2]))]
    exact isOpen_ball.sdiff (H.finite.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
  have hOC : O ⊆ C := sdiff_subset_sdiff ball_subset_closedBall
    (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)
  have hCK : C ⊆ K := (hcuts R hR r (fun q hq ↦ hr q (H.subset hq))).2.2.1
  let U' : Opens M' := ⟨u.symm ⁻¹' (U : Set M), U.isOpen.preimage u.symm.continuous⟩
  have hu' (x) : x ∈ U ↔ u x ∈ U' := by
    change x ∈ U ↔ u.symm (u x) ∈ U
    rw [u.symm_apply_apply]
  let g' := g.trans (u.subtype hu')
  have he (y : V) : F y.val = X j (g' y).val := by
    simp only [heq, hu, g', Diffeomorph.coe_trans, comp_apply, Diffeomorph.subtype_apply_coe]
  have hU' : X j ⁻¹' C ⊆ U' := by
    intro x hx
    apply hU
    rw [mem_preimage, hu, comp_apply, u.apply_symm_apply]
    exact hKw (hCK hx)
  have hC : IsClosed C := isClosed_closedBall.sdiff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hlabel (i) (y : V) (hy : (g y).val ∈ D.compSet (lab i) j) :
      (g' y).val ∈ u '' D.compSet (lab i) j := by
    exact ⟨(g y).val, hy, (Diffeomorph.subtype_apply_coe u hu' (g y)).symm⟩
  have hE₁ (i : I) : E₀ i.val ⊆ U' ∧ ∀ y : V, (g' y).val ∈ E₀ i.val → (g y).val ∈ E' i := by
    constructor
    · intro x hx
      exact hsub i (show u (u.symm x) ∈ E₀ i.val by rwa [u.apply_symm_apply])
    intro y hy
    change u (g y).val ∈ E₀ i.val
    rwa [← Diffeomorph.subtype_apply_coe u hu']
  obtain ⟨π, hπ⟩ := hproj g' he hC hO hOC (hCK.trans hKw) hU' (H.avoids_obstacles hR hr hout hin)
    (fun i ↦ u '' D.compSet (lab i) j) hlabel (fun i : I ↦ E₀ i.val) hE₁
  have hall : HasPrescribedWholeProjectionOn S₀ (X j) C O g' hU' π ξ W₀
      (fun i ↦ u '' D.compSet (lab i) j) E₀ := by
    obtain ⟨α, hα, T', β, hβ, D', P', hc, he₀⟩ := hπ.mono (min_le_right _ _)
    refine ⟨α, hα, T', β, hβ, D', P', hc, ?_⟩
    rintro i ⟨x, hx, hxC⟩
    exact he₀ ⟨i, x, hx, hCK hxC⟩ ⟨x, hx, hxC⟩
  exact ⟨R, hR, r, hr, ⟨ι, t, c, s, hout, hin⟩, hO, hOC, V, U', g', hU',
    (preimage_mono hCK).trans hV, ⟨π, hall⟩,
    F, e, he, hfix, fun y ↦ (lt_min_iff.mp (hclose _ y.property)).2, hhom, hclosed, hmatch⟩

/-- Prescribe the displacement before extracting the slice, uniformly
over all boundary components and including the exceptional disks. -/
public theorem eventually_exists_labeled_projected_cut
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    {Z : Set E} {a b δ : ℝ} {cap : E → ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K₃ : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K₃)
        (n : ℕ) (W₀ : Fin n → Set D.atlas.manifold) (lab : Fin n → D.atlas.ι),
      IsCompact K₃ ∧ (∀ i, IsOpen (W₀ i)) ∧ K₃ ⊆ ⋃ i, W₀ i ∧
      (∀ i, W₀ i ⊆ range (D.atlas.ιMap (lab i))) ∧
    ∀ {ξ : ℝ}, 0 < ξ → ∀ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
      (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        IsRegularSeamFreeSphere (X j) f t c s 0 R ∧
        ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) f t c s q (r q)) ∧
      HasLabeledProjectedCut S₀ (X j) (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))
        (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) κ ξ W₀ (fun i ↦ u '' D.compSet (lab i) j) := by
  obtain ⟨K, S₀, n, W₀, lab, hK, ho, hc, hl, hh⟩ :=
    D.eventually_exists_prescribed_projected_cut h hsel hQ hd hε hnested u hu hX hf H hκ
  refine ⟨K, S₀, n, W₀, lab, hK, ho, hc, hl, ?_⟩
  intro ξ hξ
  obtain ⟨τ₀, hτ₀, htail⟩ := hh hξ
  filter_upwards [htail] with j hj
  obtain ⟨R, hR, r, hr, hreg, hp⟩ :=
    hj (fun _ : Empty ↦ ∅) (fun i ↦ nomatch i) (by simpa using hτ₀)
  exact ⟨R, hR, r, hr, hreg, hp.labeled⟩

/-- Prescribe the displacement before extracting the slice, uniformly
over all boundary components and including the exceptional disks. -/
public theorem eventually_exists_small_projected_cut
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    {Z : Set E} {a b δ : ℝ} {cap : E → ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
      (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        IsRegularSeamFreeSphere (X j) f t c s 0 R ∧
        ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) f t c s q (r q)) ∧
      HasSmallProjectedCut D.atlas (X j) (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))
        (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) κ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hcut⟩ := D.eventually_exists_labeled_projected_cut
    h hsel hQ hd hε hnested u hu hX hf H hκ
  filter_upwards [hcut hκ] with j hj
  obtain ⟨R, hR, r, hr, hreg, hp⟩ := hj
  exact ⟨R, hR, r, hr, hreg, hp.small le_rfl⟩

/-- On every sufficiently late slice, project on the original material cut,
including its boundary and the disks. The regular levels simultaneously apply
to the original surface and to the second map `f`. -/
public theorem eventually_exists_projected_cut
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    {Z : Set E} {a b δ : ℝ} {cap : E → ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ) :
    ∀ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
      (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        IsRegularSeamFreeSphere (X j) f t c s 0 R ∧
        ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) f t c s q (r q)) ∧
      HasProjectedCut D.atlas (X j) (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))
        (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) := by
  filter_upwards [D.eventually_exists_small_projected_cut h hsel hQ hd hε hnested
    u hu hX hf H zero_lt_one] with j hj
  obtain ⟨R, hR, r, hr, hreg, hp⟩ := hj
  exact ⟨R, hR, r, hr, hreg, hp.projected⟩

end UnconditionalShrinkerAtlasData

end LeanGeometry.Ilmanen1995
