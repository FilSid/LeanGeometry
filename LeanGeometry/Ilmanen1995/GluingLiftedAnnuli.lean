module

public import LeanGeometry.Ilmanen1995.DiskExteriorEscape
public import LeanGeometry.Ilmanen1995.PrescribedDiskSeparation
public import LeanGeometry.Ilmanen1995.ThinDiskCollar
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Extending a lift across disks with prescribed annuli

Ilmanen (1995), §4, pp. 23–25. The lift on the larger open region fixes the
parametrization of each full annulus. Restricting it outside the closed model
disks of radius two gives the exterior comparison. Escape on the uncut surface
then separates the material regions and identifies the two sides of each overlap.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {ι M N E H : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- An ambient lift agreeing on an open set with a diffeomorphism between open
subsets is locally a diffeomorphism there, including when the open set is empty. -/
public theorem isLocalDiffeomorphOn_of_diffeomorph_opens
    {W : Opens N} {U : Opens M} {Φ : N → M}
    (d : Diffeomorph J IP W U ∞) (hd : ∀ y : W, (d y).val = Φ y.val) :
    IsLocalDiffeomorphOn J IP ∞ Φ W := by
  intro y
  have heq : (Subtype.val : U → M) ∘ d = Φ ∘ (Subtype.val : W → N) := funext hd
  have h := (d.isLocalDiffeomorph y).comp IP M
    (isLocalDiffeomorph_subtype_val (I := IP) (n := ∞) (U := U) (d y))
  rw [heq] at h
  exact h.of_comp_right (isLocalDiffeomorph_subtype_val (I := J) (n := ∞) (U := W) y)

namespace CollaredRegion

variable [Finite ι] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [T2Space N]

/-- Extend the lift on the exterior of the model cores to the whole of `V`.
The material image is exactly the union of the lifted exterior with the prescribed
regions. The extension matches each disk to its own region, which lies in `L i`.
Only the disk neighborhoods in the domain have to be disjoint. -/
public theorem exists_diffeomorph_of_lifted_annuli (V : Opens N)
    (F : ι → CollaredRegion M) [∀ i, FiniteCWType ↥(F i).SigmaBar]
    (hχ : ∀ i, eulerChar ↥(F i).SigmaBar = 1)
    (T : ι → Opens N) (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    (e : ι → OpenPartialHomeomorph N ℂ)
    (hs : ∀ i, (e i).source = T i) (ht : ∀ i, (e i).target = ball 0 (9 / 4))
    (he : ∀ i (x : T i), e i x.val = Complex.equivRealProdCLM.symm (k i x).val)
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N))) (hTV : ∀ i, T i ≤ V)
    {W : Set N} (Φ : N → M) (hloc : IsLocalDiffeomorphOn J IP ∞ Φ W) (hinj : InjOn Φ W)
    (hBW : (V : Set N) \ ⋃ i, (e i).symm '' closedBall 0 2 ⊆ W)
    (hann : ∀ i, (e i).symm '' collarAnnulus ⊆ W)
    (hψ : ∀ i, EqOn (F i).ψ (Φ ∘ (e i).symm) collarAnnulus)
    {L : ι → Set M} (hsub : ∀ i, (F i).U ⊆ L i)
    {K K' : ι → Set N} (hKK' : ∀ i, K i ⊆ K' i)
    (hmap : ∀ i, ∀ y ∈ W, Φ y ∈ L i → y ∈ K i)
    (hsmall : ∀ i j, (closure (K i) ∩ T j).Nonempty → (T j : Set N) ⊆ K' i)
    (hlarge : ∀ i, ∀ y ∈ V, y ∈ K i → ¬ connectedComponentIn (V : Set N) y ⊆ K' i) :
    let B := (V : Set N) \ ⋃ i, (e i).symm '' closedBall 0 2
    Pairwise (Disjoint on fun i ↦ (F i).U) ∧
    ∃ U : Opens M, (U : Set M) = Φ '' B ∪ ⋃ i, (F i).U ∧
      ∃ G : Diffeomorph J IP V U ∞,
        (∀ y : V, y.val ∈ B → (G y).val = Φ y.val) ∧
        (∀ x : U, x.val ∈ Φ '' B → (G.symm x).val ∈ B ∧ Φ (G.symm x).val = x.val) ∧
        (∀ i (y : V), y.val ∈ T i ↔ (G y).val ∈ (F i).U) ∧
        ∀ i (y : V), y.val ∈ T i → (G y).val ∈ L i := by
  intro exterior
  let D := fun i ↦ (e i).symm '' closedBall 0 2
  obtain ⟨hne, hw, hDT, _, hW, hBcoord, hcoord⟩ := thinDiskCollar_overlap T k e hs ht he hT
  have hpair : Pairwise (Disjoint on D) := fun i j hij ↦
    (hT hij).mono (hDT i).2 (hDT j).2
  have hopen : IsOpen exterior :=
    V.isOpen.sdiff (isClosed_iUnion_of_finite fun i ↦ (hDT i).1.isClosed)
  let B : Opens N := ⟨exterior, hopen⟩
  have hVB : B ⊔ ⨆ i, T i = V := by
    apply Opens.ext
    rw [Opens.coe_sup, Opens.coe_iSup]
    refine Subset.antisymm (union_subset sdiff_subset (iUnion_subset fun i ↦ hTV i)) ?_
    intro y hy
    by_cases h : y ∈ ⋃ i, D i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i, (hDT i).2 hi⟩)
    · exact Or.inl ⟨hy, h⟩
  -- Restrict the lift to the actual exterior, with no nonemptiness assumption.
  have hl : IsLocalDiffeomorph J IP ∞ (Φ ∘ (Subtype.val : B → N)) :=
    fun y ↦ (isLocalDiffeomorph_subtype_val (I := J) (n := ∞) (U := B) y).comp IP M
      (hloc ⟨y.val, hBW y.property⟩)
  have hi : Injective (Φ ∘ (Subtype.val : B → N)) :=
    fun x y h ↦ Subtype.ext (hinj (hBW x.property) (hBW y.property) h)
  let A := hl.image
  have hA : (A : Set M) = Φ '' exterior := by
    change range (Φ ∘ (Subtype.val : B → N)) = _
    rw [range_comp, Subtype.range_val]
    rfl
  let g : Diffeomorph IP J A B ∞ := (hl.diffeomorphOfInjective hi).symm
  have hg (x : A) : Φ (g x).val = x.val :=
    hl.apply_diffeomorphOfInjective_symm hi x
  have hmap' (i) (x : A) (hx : x.val ∈ L i) : (g x).val ∈ K i :=
    hmap i _ (hBW (g x).property) (by rwa [hg])
  have hesc : ∀ i x, x ∈ A → x ∈ (F i).U →
      ∃ Z : Set M, IsPreconnected Z ∧ x ∈ Z ∧ Z ⊆ A ∧ ¬ Z ⊆ L i := by
    intro i x hx hxF
    let a : A := ⟨x, hx⟩
    have hy : (g a).val ∈ (V : Set N) \ ⋃ j, D j := (g a).property
    obtain ⟨Z, hZ, hz, hZB, hne'⟩ := exists_preconnected_disk_exterior_escape e ht
      V.isOpen isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (hKK' i) (hlarge i _ hy.1 (hmap' i a (hsub i hxF))) hpair
      (fun j _ ↦ (hDT j).2.trans (hTV j))
      (fun j _ hhit ↦ (hDT j).2.trans (hsmall i j
        (hhit.mono (inter_subset_inter_right _ (hDT j).2))))
      (x := (g a).val) ⟨mem_connectedComponentIn hy.1, hy.2⟩
    exact exists_preconnected_escape_of_exterior_homeomorph g.toHomeomorph (hmap' i)
      (x := a) hZ hz hZB hne'
  -- Injectivity on the larger lift domain separates the full annuli.
  have hmem (i) {w : ℂ} (hw : w ∈ collarAnnulus) : (e i).symm w ∈ W :=
    hann i (mem_image_of_mem _ hw)
  have hdis : Pairwise (Disjoint on fun i ↦ (F i).ψ '' collarAnnulus) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, heq⟩
    have hy : (e j).symm z = (e i).symm w :=
      hinj (hmem j hz) (hmem i hw) (((hψ j hz).symm.trans heq).trans (hψ i hw))
    exact disjoint_left.mp (hT hij) (hcoord i w hw).choose (hy ▸ (hcoord j z hz).choose)
  have hglue := exists_diffeomorph_of_prescribed_annuli F hχ T g k hT hsub hdis hesc
    (fun _ ↦ {w : ℂ | 2 < ‖w‖ ∧ ‖w‖ < 9 / 4}) (fun _ ↦ hne) (fun _ ↦ hw)
    (fun i w h ↦ by
      change (F i).ψ w ∈ (A : Set M) ↔ _
      rw [hA, hψ i h, comp_apply, hinj.mem_image_iff hBW (hmem i h)]
      exact (and_iff_right (hTV i (hcoord i w h).choose)).trans (hW i w h))
    (fun i y hy ↦ hBcoord i y hy.2)
    (fun i w h ha ↦ by
      have hw' : w ∈ collarAnnulus := ⟨one_lt_two.trans h.1, h.2⟩
      have hmatch : (g ⟨(F i).ψ w, ha⟩).val = (e i).symm w :=
        hinj (hBW (g ⟨_, ha⟩).property) (hmem i hw') ((hg _).trans (hψ i hw'))
      rw [hmatch]
      exact hcoord i w hw')
  rw [hVB] at hglue
  obtain ⟨hsep, G, _, hG, hlabel⟩ := hglue
  let U := A ⊔ ⨆ i, (F i).uOpen
  have hU : (U : Set M) = Φ '' exterior ∪ ⋃ i, (F i).U := by
    unfold U
    rw [Opens.coe_sup, Opens.coe_iSup, hA]
    rfl
  have hforward (y : V) (hy : y.val ∈ exterior) : (G.symm y).val = Φ y.val :=
    (hG y hy).trans (hl.coe_diffeomorphOfInjective_apply hi ⟨y.val, hy⟩)
  have hlabel' (i) (y : V) : y.val ∈ T i ↔ (G.symm y).val ∈ (F i).U := by
    rw [hlabel i, G.apply_symm_apply]
  refine ⟨hsep, U, hU, G.symm, hforward, ?_, hlabel', fun i y hy ↦ hsub i ((hlabel' i y).mp hy)⟩
  rintro x ⟨y, hy, heq⟩
  let v : V := ⟨y, hy.1⟩
  have hx : G.symm v = x := Subtype.ext ((hforward v hy).trans heq)
  rw [← hx, G.symm.symm_apply_apply]
  exact ⟨hy, (hforward v hy).symm⟩

end CollaredRegion

end LeanGeometry.Ilmanen1995
