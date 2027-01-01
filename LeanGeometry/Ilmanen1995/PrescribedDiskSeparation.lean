module

public import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
import all LeanGeometry.Ilmanen1995.PrescribedDiskCollar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Separation and two-sided overlap for prescribed material disks

The old material balls containing the disks may overlap. A connected
escape in the exterior rules out its meeting a filled core. Disjoint
annuli meeting the exterior then separate the entire open disks.
The inverse overlap follows from the target annular coordinates and
injectivity of the exterior comparison.
-/

namespace LeanGeometry.Ilmanen1995.CollaredRegion

open Function Metric Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "middle" => sphere (0 : ℂ) (3 / 2)

variable {ι M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]

/-- The core minus its middle circle is open in the original material
manifold. Closedness of the outer half in the disk uses collar properness. -/
public theorem isOpen_sigmaBar_sdiff_middle (C : CollaredRegion M) :
    IsOpen (C.SigmaBar \ C.ψ '' (middle)) := by
  let S := {x : ↥C.U | ∃ w ∈ collarAnnulus, 3 / 2 ≤ ‖w‖ ∧ C.ψ w = x.val}
  have hc : IsClosed S := C.isClosed_outerCollar (by norm_num) (by norm_num)
  have he : C.SigmaBar \ C.ψ '' (middle) = Subtype.val '' Sᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨⟨x, C.hSigma_sub hx⟩, ?_, rfl⟩
      rintro ⟨w, hw, hle, he⟩
      change C.ψ w = x at he
      have hm : x ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := ⟨hx, w, hw, he⟩
      rw [C.hψ_inter] at hm
      obtain ⟨z, hz, hz'⟩ := hm
      have hzw : z = w := by
        rw [← C.hψ_left z ⟨hz.1, by linarith [hz.2]⟩, hz', ← he, C.hψ_left w hw]
      exact hn ⟨w, mem_sphere_zero_iff_norm.mpr (le_antisymm (hzw ▸ hz.2) hle), he⟩
    rintro ⟨y, hy, rfl⟩
    constructor
    · have h := C.hψ_cover.subset y.property
      rcases h with h | ⟨w, hw, he⟩
      · exact h
      have hle : ‖w‖ ≤ 3 / 2 := le_of_not_gt fun hl ↦ hy ⟨w, hw, hl.le, he⟩
      have hm : y.val ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
        rw [C.hψ_inter]
        exact ⟨w, ⟨hw.1, hle⟩, he⟩
      exact hm.1
    rintro ⟨w, hw, he⟩
    exact hy ⟨w, middle_subset_collar hw, (mem_sphere_zero_iff_norm.mp hw).ge, he⟩
  rw [he]
  exact C.hU_open.isOpenEmbedding_subtypeVal.isOpenMap _ hc.isOpen_compl

/-- An escape need only leave a set containing the compact core. -/
private theorem disjoint_core_of_escape (C : CollaredRegion M) {P : Set M}
    (hp : IsPreconnected P) (hd : Disjoint P (C.ψ '' (middle))) (he : ¬ P ⊆ C.SigmaBar) :
    Disjoint P C.SigmaBar := by
  have h := subset_inside_or_outside C.isOpen_sigmaBar_sdiff_middle C.hSigma_compact.isClosed
    sdiff_subset hp (hd.mono_right (by rw [Set.sdiff_sdiff_right_self]; exact inter_subset_right))
  exact disjoint_left.mpr (fun _ hx ↦ (h.resolve_left (fun h ↦ he (h.trans sdiff_subset))) hx)

private theorem preconnected_collar_image (C : CollaredRegion M) :
    IsPreconnected (C.ψ '' collarAnnulus) :=
  (preconnected_annulus zero_le_one).image C.ψ C.hψ_smooth.continuousOn

private theorem preconnected_region (C : CollaredRegion M) : IsPreconnected C.U := by
  rw [C.hψ_cover]
  refine C.hSigma_conn.isPreconnected.union' ?_ C.preconnected_collar_image
  rw [C.hψ_inter]
  exact ⟨_, 3 / 2, by norm_num, rfl⟩

/-- It suffices to separate the open annuli, even when the old sets
`K i` containing the disks are not disjoint. Only points of `A` in the
new disks need an escape in `A` from their respective old sets. -/
public theorem prescribed_disk_separation (C : ι → CollaredRegion M)
    {K : ι → Set M} {A : Set M} (hsub : ∀ i, (C i).U ⊆ K i)
    (hdis : Pairwise (Disjoint on fun i ↦ (C i).ψ '' collarAnnulus))
    (hjoin : ∀ i, (A ∩ (C i).ψ '' collarAnnulus).Nonempty)
    (hmiss : ∀ i, Disjoint A ((C i).ψ '' (middle)))
    (hesc : ∀ i x, x ∈ A → x ∈ (C i).U →
      ∃ P : Set M, IsPreconnected P ∧ x ∈ P ∧ P ⊆ A ∧ ¬ P ⊆ K i) :
    (∀ i, Disjoint A (C i).SigmaBar) ∧
    (∀ i, A ∩ (C i).U = A ∩ (C i).ψ '' collarAnnulus) ∧
    Pairwise (Disjoint on fun i ↦ (C i).U) := by
  have ha (i : ι) : Disjoint A (C i).SigmaBar := by
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨P, hp, hxP, hPA, hn⟩ := hesc i x hx ((C i).hSigma_sub hx')
    have hd := (C i).disjoint_core_of_escape hp ((hmiss i).mono_left hPA)
      (fun h ↦ hn (h.trans ((C i).hSigma_sub.trans (hsub i))))
    exact disjoint_left.mp hd hxP hx'
  have hab (i : ι) : A ∩ (C i).U = A ∩ (C i).ψ '' collarAnnulus := by
    rw [(C i).hψ_cover, inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp (ha i), empty_union]
  have hcb {i j : ι} (hne : i ≠ j) : Disjoint ((C i).ψ '' collarAnnulus) (C j).SigmaBar := by
    apply (C j).disjoint_core_of_escape (C i).preconnected_collar_image
      ((hdis hne).mono_right (image_mono middle_subset_collar))
    obtain ⟨x, hA, hx⟩ := hjoin i
    exact fun h ↦ disjoint_left.mp (ha j) hA (h hx)
  refine ⟨ha, hab, fun i j hne ↦ ?_⟩
  have huc : Disjoint (C i).U ((C j).ψ '' collarAnnulus) := by
    rw [(C i).hψ_cover]
    exact disjoint_union_left.mpr ⟨(hcb hne.symm).symm, hdis hne⟩
  have hub : Disjoint (C i).U (C j).SigmaBar := by
    apply (C j).disjoint_core_of_escape (C i).preconnected_region
      (huc.mono_right (image_mono middle_subset_collar))
    obtain ⟨x, hA, hx⟩ := (hab i).symm ▸ hjoin i
    exact fun h ↦ disjoint_left.mp (ha j) hA (h hx)
  change Disjoint (C i).U (C j).U
  rw [(C j).hψ_cover]
  exact disjoint_union_right.mpr ⟨hub, huc⟩

variable {N E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- Compute the three source and overlap inputs to
`exists_diffeomorph_of_exterior` from annular data. The exterior comparison
is specified in the forward direction on the actual overlap `W i`, which
may be an arbitrarily thin part of the outer collar. Every target overlap
has coordinates in that set, so its inverse is forced by injectivity. -/
public theorem prescribed_disk_overlap {A : Opens M} {B : Opens N}
    (C : ι → CollaredRegion M) (T : ι → Opens N)
    (g : Diffeomorph IP J A B ∞) (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    {K : ι → Set M} (hsub : ∀ i, (C i).U ⊆ K i)
    (hdis : Pairwise (Disjoint on fun i ↦ (C i).ψ '' collarAnnulus))
    (hesc : ∀ i x, x ∈ A → x ∈ (C i).U →
      ∃ P : Set M, IsPreconnected P ∧ x ∈ P ∧ P ⊆ A ∧ ¬ P ⊆ K i)
    (W : ι → Set ℂ) (hne : ∀ i, (W i).Nonempty)
    (hw : ∀ i, W i ⊆ {w : ℂ | 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4})
    (hA : ∀ i w, w ∈ collarAnnulus → ((C i).ψ w ∈ A ↔ w ∈ W i))
    (hB : ∀ i (y : T i), y.val ∈ B → Complex.equivRealProdCLM.symm (k i y).val ∈ W i)
    (hcoord : ∀ i w, w ∈ W i → ∀ ha : (C i).ψ w ∈ A,
      ∃ ht : (g ⟨(C i).ψ w, ha⟩).val ∈ T i,
        (k i ⟨(g ⟨(C i).ψ w, ha⟩).val, ht⟩).val = Complex.equivRealProdCLM w) :
    Pairwise (Disjoint on fun i ↦ (C i).U) ∧
    ∃ hoverlap : ∀ i (x : A), x.val ∈ (C i).U ↔ (g x).val ∈ T i,
      ∀ i (x : A) (hx : x.val ∈ (C i).U),
        ∃ w : ℂ, (2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4) ∧ (C i).ψ w = x.val ∧
          (k i ⟨(g x).val, (hoverlap i x).mp hx⟩).val = Complex.equivRealProdCLM w := by
  have hW (i : ι) : W i ⊆ collarAnnulus :=
    fun _ hz ↦ ⟨one_lt_two.trans_le (hw i hz).1, (hw i hz).2⟩
  have hjoin (i : ι) : ((A : Set M) ∩ (C i).ψ '' collarAnnulus).Nonempty := by
    obtain ⟨w, hw⟩ := hne i
    exact ⟨_, (hA i w (hW i hw)).mpr hw, w, hW i hw, rfl⟩
  have hmiss (i : ι) : Disjoint (A : Set M) ((C i).ψ '' (middle)) := by
    rw [disjoint_left]
    rintro _ hx ⟨w, hz, rfl⟩
    have h := hw i ((hA i w (middle_subset_collar hz)).mp hx)
    linarith [h.1, mem_sphere_zero_iff_norm.mp hz]
  obtain ⟨_, heq, hC⟩ := prescribed_disk_separation C hsub hdis hjoin hmiss hesc
  have hf (i : ι) (x : A) (hx : x.val ∈ (C i).U) :
      ∃ ht : (g x).val ∈ T i, ∃ w ∈ W i, (C i).ψ w = x.val ∧
        (k i ⟨(g x).val, ht⟩).val = Complex.equivRealProdCLM w := by
    rcases x with ⟨x, ha⟩
    obtain ⟨w, hw, he⟩ := ((heq i).subset ⟨ha, hx⟩).2
    change (C i).ψ w = x at he
    subst x
    have hw' := (hA i w hw).mp ha
    obtain ⟨ht, hk⟩ := hcoord i w hw' ha
    exact ⟨ht, w, hw', rfl, hk⟩
  have hb (i : ι) (x : A) (hx : (g x).val ∈ T i) : x.val ∈ (C i).U := by
    let y : T i := ⟨(g x).val, hx⟩
    let w := Complex.equivRealProdCLM.symm (k i y).val
    have hw' : w ∈ W i := hB i y (g x).property
    have ha := (hA i w (hW i hw')).mpr hw'
    obtain ⟨ht, hk⟩ := hcoord i w hw' ha
    have hy : (⟨(g ⟨(C i).ψ w, ha⟩).val, ht⟩ : T i) = y := by
      apply (k i).injective
      exact Subtype.ext (hk.trans (Complex.equivRealProdCLM.apply_symm_apply _))
    have he : (⟨(C i).ψ w, ha⟩ : A) = x :=
      g.injective (Subtype.ext (congrArg (Subtype.val : T i → N) hy))
    rw [← he]
    exact (C i).hψ_maps (hW i hw')
  refine ⟨hC, fun i x ↦ ⟨fun hx ↦ (hf i x hx).choose, hb i x⟩, ?_⟩
  intro i x hx
  obtain ⟨_, w, hw', he, hk⟩ := hf i x hx
  exact ⟨w, hw i hw', he, hk⟩

/-- Glue a family of prescribed disks to the exterior on the two open
unions. The resulting diffeomorphism preserves the individual disk labels
and agrees with the given exterior map in both directions. -/
public theorem exists_diffeomorph_of_prescribed_annuli {A : Opens M} {B : Opens N}
    (C : ι → CollaredRegion M) [∀ i, FiniteCWType ↥(C i).SigmaBar]
    (hχ : ∀ i, eulerChar ↥(C i).SigmaBar = 1)
    (T : ι → Opens N) (g : Diffeomorph IP J A B ∞)
    (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N)))
    {K : ι → Set M} (hsub : ∀ i, (C i).U ⊆ K i)
    (hdis : Pairwise (Disjoint on fun i ↦ (C i).ψ '' collarAnnulus))
    (hesc : ∀ i x, x ∈ A → x ∈ (C i).U →
      ∃ P : Set M, IsPreconnected P ∧ x ∈ P ∧ P ⊆ A ∧ ¬ P ⊆ K i)
    (W : ι → Set ℂ) (hne : ∀ i, (W i).Nonempty)
    (hw : ∀ i, W i ⊆ {w : ℂ | 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4})
    (hA : ∀ i w, w ∈ collarAnnulus → ((C i).ψ w ∈ A ↔ w ∈ W i))
    (hB : ∀ i (y : T i), y.val ∈ B → Complex.equivRealProdCLM.symm (k i y).val ∈ W i)
    (hcoord : ∀ i w, w ∈ W i → ∀ ha : (C i).ψ w ∈ A,
      ∃ ht : (g ⟨(C i).ψ w, ha⟩).val ∈ T i,
        (k i ⟨(g ⟨(C i).ψ w, ha⟩).val, ht⟩).val = Complex.equivRealProdCLM w) :
    Pairwise (Disjoint on fun i ↦ (C i).U) ∧
    let V := A ⊔ ⨆ i, (C i).uOpen
    let U := B ⊔ ⨆ i, T i
    ∃ F : Diffeomorph IP J V U ∞,
      (∀ (x : V) (hx : x.val ∈ A), (F x).val = (g ⟨x.val, hx⟩).val) ∧
      (∀ (y : U) (hy : y.val ∈ B), (F.symm y).val = (g.symm ⟨y.val, hy⟩).val) ∧
      ∀ i (x : V), x.val ∈ (C i).U ↔ (F x).val ∈ T i := by
  obtain ⟨hpair, hoverlap, hcollar⟩ :=
    prescribed_disk_overlap C T g k hsub hdis hesc W hne hw hA hB hcoord
  refine ⟨hpair, ?_⟩
  intro V U
  have hv : (V : Set M) = (A : Set M) ∪ ⋃ i, (C i).U := by
    unfold V
    rw [Opens.coe_sup, Opens.coe_iSup]
    rfl
  have hu : (U : Set N) = (B : Set N) ∪ ⋃ i, (T i : Set N) := by
    unfold U
    rw [Opens.coe_sup, Opens.coe_iSup]
  obtain ⟨F, hF, hG, hdisks⟩ := exists_diffeomorph_of_exterior V U A B C hχ T g k
    hv hu hpair hT hoverlap hcollar
  refine ⟨F, hF, hG, fun i x ↦ ?_⟩
  obtain ⟨f, hf, hg, _⟩ := hdisks i
  constructor
  · intro hx
    rw [hf x hx]
    exact (f ⟨x.val, hx⟩).property
  intro hx
  have h := hg (F x) hx
  rw [F.symm_apply_apply] at h
  rw [h]
  exact (f.symm ⟨(F x).val, hx⟩).property

end LeanGeometry.Ilmanen1995.CollaredRegion
