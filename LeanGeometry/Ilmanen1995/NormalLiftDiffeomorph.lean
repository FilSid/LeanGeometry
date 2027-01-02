module

public import LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift

/-!
# Smooth inverse of a glued normal lift

Ilmanen (1995), §4, Theorem 1(iii), pp. 23–25. On the seam-free open part of the atlas,
the normal retractions determine a smooth inverse on the open image in the material
surface. Identifying this image with a prescribed material cut is a separate step.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

/-- A smooth injective local homeomorphism with smooth left inverses on an open cover
induces a diffeomorphism onto its open image. Its inverse agrees with each left inverse
on the corresponding patch image. -/
public theorem exists_diffeomorph_image_of_local_left_inverse
    {Y M J : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]
    [TopologicalSpace M] [ChartedSpace Plane M]
    {V : Set Y} (hV : IsOpen V) {Φ : Y → M}
    (hsm : ContMDiffOn IP IP ∞ Φ V) (hinj : InjOn Φ V)
    (hloc : ∀ y ∈ V, ∃ g : OpenPartialHomeomorph Y M,
      y ∈ g.source ∧ g.source ⊆ V ∧ EqOn g Φ g.source)
    (W : J → Set Y) (hW : ∀ j, IsOpen (W j)) (hcov : V ⊆ ⋃ j, W j)
    (R : J → M → Y) (hR : ∀ j, ∀ y ∈ V ∩ W j,
      ContMDiffAt IP IP ∞ (R j) (Φ y) ∧ R j (Φ y) = y) :
    ∃ hI : IsOpen (Φ '' V),
      ∃ e : Diffeomorph IP IP (⟨V, hV⟩ : Opens Y) (⟨Φ '' V, hI⟩ : Opens M) ∞,
        (∀ y, (e y).val = Φ y.val) ∧ (∀ z, Φ (e.symm z).val = z.val) ∧
        ∀ j z, (e.symm z).val ∈ W j → R j z.val = (e.symm z).val := by
  -- Openness on every patch lets us use the inverse formula on a neighborhood.
  have hopen : ∀ U ⊆ V, IsOpen U → IsOpen (Φ '' U) := by
    intro U hU hUo
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, hys, _, heq⟩ := hloc y (hU hy)
    refine ⟨g '' (g.source ∩ U), ?_,
      g.isOpen_image_of_subset_source (g.open_source.inter hUo) inter_subset_left,
      ⟨y, ⟨hys, hy⟩, heq hys⟩⟩
    rintro _ ⟨x, ⟨hx, hxU⟩, rfl⟩
    exact ⟨x, hxU, (heq hx).symm⟩
  have hI := hopen V le_rfl hV
  let X : Opens Y := ⟨V, hV⟩
  let Z : Opens M := ⟨Φ '' V, hI⟩
  let e : X ≃ Z := Set.BijOn.equiv Φ hinj.bijOn_image
  have her (z : Z) : Φ (e.symm z).val = z.val :=
    congrArg Subtype.val (e.apply_symm_apply z)
  have hRinv (j : J) (z : Z) (hj : (e.symm z).val ∈ W j) :
      R j z.val = (e.symm z).val :=
    (congrArg (R j) (her z)).symm.trans (hR j _ ⟨(e.symm z).property, hj⟩).2
  have hf : ContMDiff IP IP ∞ e := by
    apply (ContMDiff.subtypeVal_comp_iff Z e).mp
    intro y
    exact (contMDiffAt_subtype_iff (U := X) (f := Φ) (x := y)).mpr
      (hsm.contMDiffAt (hV.mem_nhds y.property))
  have hi : ContMDiff IP IP ∞ e.symm := by
    apply (ContMDiff.subtypeVal_comp_iff X e.symm).mp
    intro z
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov (e.symm z).property)
    have hmem : (e.symm z).val ∈ V ∩ W j := ⟨(e.symm z).property, hj⟩
    have hs := (hR j _ hmem).1
    rw [her z] at hs
    have ht := (contMDiffAt_subtype_iff (U := Z) (f := R j) (x := z)).mpr hs
    refine ht.congr_of_eventuallyEq ?_
    have ho := hopen (V ∩ W j) inter_subset_left (hV.inter (hW j))
    have hz : z.val ∈ Φ '' (V ∩ W j) := ⟨_, hmem, her z⟩
    filter_upwards [(ho.preimage (show Continuous (Subtype.val : Z → M) from
      continuous_subtype_val)).mem_nhds hz] with w hw
    obtain ⟨u, ⟨hu, huW⟩, huΦ⟩ := hw
    have heq := hinj hu (e.symm w).property (huΦ.trans (her w).symm)
    exact (hRinv j w (heq ▸ huW)).symm
  exact ⟨hI, ⟨e, hf, hi⟩, fun _ ↦ rfl, her, hRinv⟩

variable {M : Type} {E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

/-- On the atlas diagonal, glue patch lifts to a diffeomorphism onto their open material
image. The fixed finite cover of the compact set determines both thresholds. The open
domain, finer patches and error bound may then depend on the slice. The inverse is
given by the retraction in *every* applicable patch of the fixed cover, with the
corresponding component label. -/
public theorem UnconditionalShrinkerAtlasData.exists_normal_lift_diffeomorph
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {K : Set D.atlas.manifold} (hK : IsCompact K) {m : ℕ}
    (A U : Fin m → Set D.atlas.manifold) (hA : ∀ j, IsOpen (A j)) (hcov : K ⊆ ⋃ j, A j)
    (t : Fin m → Set E) (ht : ∀ j, IsOpen (t j))
    (r : Fin m → E → D.atlas.manifold) (hr : ∀ j, ContMDiffOn 𝓘(ℝ, E) IP ∞ (r j) (t j))
    (hleft : ∀ j, ∀ y ∈ U j, r j (D.atlas.immersion y) = y)
    (hnorm : ∀ j, ∀ z ∈ t j, r j z ∈ U j ∧
      z - D.atlas.immersion (r j z) ∈ TauCeti.normalSubspace IP D.atlas.immersion (r j z))
    (himg : ∀ j, D.atlas.immersion '' U j ⊆ t j)
    (i : Fin m → D.atlas.ι)
    (hsub : ∀ j, closure (A j) ⊆ U j ∩ range (D.atlas.ιMap (i j))) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ ∀ k ≥ k₀,
      let X := S (D.diag k)
      ContMDiff IP 𝓘(ℝ, E) ∞ X.position →
      ∀ (V : Set D.atlas.manifold) (hV : IsOpen V), V ⊆ K →
      ∀ (n : ℕ) (B : Fin n → Set D.atlas.manifold) (q : Fin n → Fin m),
        (∀ a, IsOpen (B a)) → V ⊆ ⋃ a, B a → (∀ a, V ∩ B a ⊆ A (q a)) →
      ∀ (L : Fin n → D.atlas.manifold → M) (δ : ℝ), δ ≤ ε →
        (∀ a b, ∀ y ∈ V ∩ B a ∩ B b, L a y = L b y) →
        (∀ a, ∀ y ∈ V ∩ B a, ∃ g : OpenPartialHomeomorph D.atlas.manifold M,
          y ∈ g.source ∧ g.source ⊆ V ∩ B a ∧
          EqOn g (L a) g.source ∧ ContMDiffOn IP IP ∞ g g.source) →
        (∀ a, ∀ y ∈ V ∩ B a, L a y ∈ D.compSet (i (q a)) k ∧
          r (q a) (X.position (L a y)) = y ∧ X.position (L a y) ∈ t (q a) ∧
          dist (X.position (L a y)) (D.atlas.immersion y) < δ) →
      ∃ Φ : D.atlas.manifold → M,
        (∀ a, EqOn Φ (L a) (V ∩ B a)) ∧ ContMDiffOn IP IP ∞ Φ V ∧ InjOn Φ V ∧
        (∀ y ∈ V, ∃ g : OpenPartialHomeomorph D.atlas.manifold M,
          y ∈ g.source ∧ g.source ⊆ V ∧ EqOn g Φ g.source) ∧
        (∀ y ∈ V, dist (X.position (Φ y)) (D.atlas.immersion y) < δ) ∧
        (∀ j, ∀ y ∈ V ∩ A j, Φ y ∈ D.compSet (i j) k ∧ r j (X.position (Φ y)) = y) ∧
        ∃ hI : IsOpen (Φ '' V),
          ∃ e : Diffeomorph IP IP (⟨V, hV⟩ : Opens D.atlas.manifold) (⟨Φ '' V, hI⟩ : Opens M) ∞,
            (∀ y, (e y).val = Φ y.val) ∧ (∀ z, Φ (e.symm z).val = z.val) ∧
            (∀ j z, (e.symm z).val ∈ A j → z.val ∈ D.compSet (i j) k ∧
              r j (X.position z.val) = (e.symm z).val) ∧
            ∀ z, X.position z.val - D.atlas.immersion (e.symm z).val ∈
              TauCeti.normalSubspace IP D.atlas.immersion (e.symm z).val := by
  obtain ⟨ε₁, k₁, hε₁, hov⟩ := exists_overlap_retraction_and_compSet_eq D hK
    A U t ht r hr hleft hnorm himg i hsub
  obtain ⟨ε₂, k₂, hε₂, hinj⟩ := injOn_of_glued_normal_lifts D hK A hA hcov i
    (fun j ↦ subset_closure.trans ((hsub j).trans inter_subset_right)) r
  refine ⟨min ε₁ ε₂, max k₁ k₂, lt_min hε₁ hε₂, ?_⟩
  intro k hk X hX V hV hVK n B q hB hBcov hBA L δ hδ hagree hloc hprops
  -- Propagate the material label and the left inverse from a fine patch to every
  -- overlapping member of the fixed cover, before invoking global injectivity.
  have hcontrol (Φ : D.atlas.manifold → M)
      (heq : ∀ a, ∀ y ∈ V ∩ B a, Φ y = L a y) :
      (∀ y ∈ V, dist (X.position (Φ y)) (D.atlas.immersion y) < δ) ∧
      (∀ j, ∀ y ∈ V ∩ A j, Φ y ∈ D.compSet (i j) k ∧ r j (X.position (Φ y)) = y) := by
    constructor
    · intro y hy
      obtain ⟨a, ha⟩ := mem_iUnion.mp (hBcov hy)
      rw [heq a y ⟨hy, ha⟩]
      exact (hprops a y ⟨hy, ha⟩).2.2.2
    · intro j y hy
      obtain ⟨a, ha⟩ := mem_iUnion.mp (hBcov hy.1)
      have hyB : y ∈ V ∩ B a := ⟨hy.1, ha⟩
      obtain ⟨hC, hR, _, hdist⟩ := hprops a y hyB
      obtain ⟨hret, hcomp⟩ := hov k (le_of_max_le_left hk) (q a) j y
        ⟨⟨hVK hy.1, hBA a hyB⟩, hy.2⟩
      have hclose := hdist.trans_le (le_of_le_min_left hδ)
      rw [heq a y hyB]
      exact ⟨(hcomp _ hclose).mp hC, (hret _ hclose).symm.trans hR⟩
  obtain ⟨Φ, heq, hsm, hinjΦ, hlocΦ⟩ := exists_glued_normal_lift_of_patch_lifts D
    B hB hBcov hV (Subset.rfl) L hagree hloc (fun Φ hΦ ↦ by
      obtain ⟨hdist, hlabel⟩ := hcontrol Φ hΦ
      exact hinj k (le_of_max_le_right hk) V hVK Φ
        (fun y hy ↦ (hdist y hy).trans_le (le_of_le_min_right hδ)) hlabel)
  obtain ⟨hdist, hlabel⟩ := hcontrol Φ heq
  refine ⟨Φ, fun a _ ↦ heq a _, hsm, hinjΦ, hlocΦ, hdist, hlabel, ?_⟩
  obtain ⟨hI, e, he, he', hret⟩ := exists_diffeomorph_image_of_local_left_inverse
    hV hsm hinjΦ hlocΦ B hB hBcov (fun a ↦ r (q a) ∘ X.position) (by
      intro a y hy
      obtain ⟨_, hR, hmem, _⟩ := hprops a y hy
      rw [heq a y hy]
      exact ⟨((hr (q a)).contMDiffAt ((ht (q a)).mem_nhds hmem)).comp _ (hX _), hR⟩)
  refine ⟨hI, e, he, he', ?_, ?_⟩
  · intro j z hj
    have h := hlabel j _ ⟨(e.symm z).property, hj⟩
    rwa [he' z] at h
  · intro z
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hBcov (e.symm z).property)
    have hmem := (hprops a _ ⟨(e.symm z).property, ha⟩).2.2.1
    rw [← heq a _ ⟨(e.symm z).property, ha⟩, he' z] at hmem
    have hrz : r (q a) (X.position z.val) = (e.symm z).val := hret a z ha
    have h := (hnorm (q a) _ hmem).2
    rwa [hrz] at h

end LeanGeometry.Ilmanen1995
