module

public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
public import Mathlib.Analysis.Complex.Circle
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.NormNum

/-! # A complementary open set for an embedded compact surface -/

namespace LeanGeometry.Ilmanen1995.Planar

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

private theorem circle_retract {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    {K : Set (ι × ℂ)} (hK : IsCompact K) (h : ∀ a : ι, ∃ z : ℂ, (a, z) ∈ K) :
    ∃ (j : C(ι × Circle, ↥Kᶜ)) (s : C(↥Kᶜ, ι × Circle)), s.comp j = ContinuousMap.id _ := by
  choose p hp using h
  have hc : Continuous p := continuous_of_discreteTopology
  let g : ι × ℂ → ℂ := fun x ↦ x.2 - p x.1
  have hg : Continuous g := continuous_snd.sub (hc.comp continuous_fst)
  obtain ⟨L, hL⟩ := (hK.image hg).isBounded.exists_norm_le
  obtain ⟨r, hrL⟩ := exists_gt (max 0 L)
  have hr : 0 < r := (le_max_left _ _).trans_lt hrL
  let f (x : ι × Circle) := (x.1, p x.1 + r • (x.2 : ℂ))
  have hf (x : ι × Circle) : f x ∈ Kᶜ := by
    intro hx
    have hl := hL (g (f x)) ⟨f x, hx, rfl⟩
    simp [g, f, abs_of_pos hr] at hl
    exact ((le_max_right _ _).trans_lt hrL).not_ge hl
  let j : C(ι × Circle, ↥Kᶜ) := ⟨fun x ↦ ⟨f x, hf x⟩, by
    apply Continuous.subtype_mk
    unfold f
    fun_prop⟩
  have hn (x : ↥Kᶜ) : ‖g x.val‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro hx
    apply x.property
    change (x.val.1, x.val.2) ∈ K
    rw [show x.val.2 = p x.val.1 from sub_eq_zero.mp hx]
    exact hp x.val.1
  let u : ↥Kᶜ → Circle := fun x ↦ ⟨‖g x.val‖⁻¹ • g x.val, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hn x)]⟩
  have hu : Continuous u := by
    have hg' := hg.comp (continuous_subtype_val (p := fun x ↦ x ∈ Kᶜ))
    exact ((hg'.norm.inv₀ hn).smul hg').subtype_mk _
  let s : C(↥Kᶜ, ι × Circle) := ⟨fun x ↦ (x.val.1, u x),
    (continuous_fst.comp continuous_subtype_val).prodMk hu⟩
  refine ⟨j, s, ContinuousMap.ext fun x ↦ Prod.ext rfl (Subtype.ext ?_)⟩
  change ‖g (f x)‖⁻¹ • g (f x) = (x.2 : ℂ)
  simp [g, f, abs_of_pos hr, hr.ne']

private theorem collar_core {X : Type} [TopologicalSpace X] [CompactSpace X]
    {B : Set X} (h : IsCollared ((↑) : B → X)) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ Bᶜ ∧
      (∀ a : ConnectedComponents X, ∃ x ∈ K, ConnectedComponents.mk x = a) ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(Bᶜ \ K) B) := by
  obtain ⟨c, hc⟩ := isCollared_iff.mp h
  let m : Ico (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  let D := (univ : Set B) ×ˢ {t : Ico (0 : ℝ) 1 | t.val < m.val}
  let K := (c '' D)ᶜ
  have hD : IsOpen D := isOpen_univ.prod (isOpen_lt continuous_subtype_val continuous_const)
  have hK : IsCompact K := (hc.isOpenEmbedding.isOpenMap _ hD).isClosed_compl.isCompact
  have hsub : K ⊆ Bᶜ := by
    intro x hx hB
    exact hx ⟨(⟨x, hB⟩, ⟨0, by norm_num⟩), ⟨mem_univ _, by norm_num [m]⟩, hc.apply_zero _⟩
  refine ⟨K, hK, hsub, ?_, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    by_cases hx : x ∈ K
    · exact ⟨x, hx, rfl⟩
    obtain ⟨⟨b, t⟩, _, rfl⟩ := not_not.mp hx
    refine ⟨c (b, m), ?_, ?_⟩
    · rintro ⟨z, hz, he⟩
      exact (lt_irrefl m.val) (show (b, m) ∈ D from hc.isOpenEmbedding.injective he ▸ hz).2
    · let _ : PreconnectedSpace (Ico (0 : ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
      have hp := isPreconnected_range (hc.isOpenEmbedding.continuous.comp
        (Continuous.prodMk_right b))
      have hm : c (b, m) ∈ connectedComponent (c (b, t)) :=
        hp.subset_connectedComponent ⟨t, rfl⟩ ⟨m, rfl⟩
      rw [← connectedComponents_preimage_singleton] at hm
      exact hm
  · let T := Ioo (0 : ℝ) m.val
    have hs : T ⊆ Ico (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1.le, ht.2.trans m.property.2⟩
    let q := c ∘ Prod.map (id : B → B) (inclusion hs)
    have hq : IsEmbedding q :=
      hc.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap (.inclusion hs))
    have hr : range q = Bᶜ \ K := by
      ext x
      simp only [K, Set.mem_sdiff, mem_compl_iff, not_not]
      constructor
      · rintro ⟨⟨b, t⟩, rfl⟩
        refine ⟨fun hb ↦ ?_, (b, inclusion hs t), ⟨mem_univ _, t.property.2⟩, rfl⟩
        have he : c (b, inclusion hs t) = c (⟨q (b, t), hb⟩, ⟨0, by norm_num⟩) :=
          (hc.apply_zero ⟨q (b, t), hb⟩).symm
        exact t.property.1.ne' (congrArg (fun p ↦ p.2.val) (hc.isOpenEmbedding.injective he))
      · rintro ⟨hx, ⟨b, t⟩, ht, rfl⟩
        have hpos : 0 < t.val := t.property.1.lt_of_ne fun he ↦ hx (by
          have ht0 : t = ⟨0, by norm_num⟩ := Subtype.ext he.symm
          rw [ht0, hc.apply_zero]
          exact b.property)
        exact ⟨(b, ⟨t.val, hpos, ht.2⟩), rfl⟩
    let _ : ContractibleSpace T := (convex_Ioo _ _).contractibleSpace
      ⟨1 / 4, by constructor <;> norm_num [m]⟩
    obtain ⟨e⟩ := ContractibleSpace.hequiv T (PUnit : Type)
    exact ⟨((hq.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl B).prodCongr e)).trans
      (Homeomorph.prodPUnit B).toHomotopyEquiv⟩

private theorem open_component_image {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {B : Set X}
    (hB : B = (𝓡∂ 2).boundary X) (ho : IsOpen Bᶜ)
    {f : X → ℂ} (hf : Continuous f) (hi : Injective f) :
    IsOpen ((fun x ↦ (ConnectedComponents.mk x, f x)) '' Bᶜ) := by
  let _ := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  let e := extChartAt (𝓡∂ 2) x
  have he : e x ∈ interior e.target := by
    rw [hB] at hx
    exact (ModelWithCorners.isInteriorPoint_iff).mp
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx)
  let W := Bᶜ ∩ connectedComponent x
  let Q := interior e.target ∩ e.symm ⁻¹' W
  have hw : IsOpen W := ho.inter isClopen_connectedComponent.2
  have he' : ContinuousOn e.symm (interior e.target) :=
    (continuousOn_extChartAt_symm x).mono interior_subset
  have hQ : IsOpen Q := he'.isOpen_inter_preimage isOpen_interior hw
  have hsub : Q ⊆ e.target := inter_subset_left.trans interior_subset
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℂ := by
    simp [Complex.finrank_real_complex]
  have himg : IsOpen ((f ∘ e.symm) '' Q) :=
    hQ.image_of_continuousOn_of_injOn (hf.comp_continuousOn (he'.mono inter_subset_left))
      (fun _ ha _ hb hab ↦ e.symm.injOn (hsub ha) (hsub hb) (hi hab)) hdim
  refine ⟨_, ?_, (isOpen_discrete ({ConnectedComponents.mk x} : Set (ConnectedComponents X))).prod
    himg, mem_singleton _, e x, ⟨he, ?_⟩, ?_⟩
  · rintro ⟨a, z⟩ ⟨ha, y, hy, heq⟩
    have hm : e.symm y ∈ connectedComponent x := hy.2.2
    rw [← connectedComponents_preimage_singleton] at hm
    exact ⟨e.symm y, hy.2.1, Prod.ext ((show ConnectedComponents.mk (e.symm y) =
      ConnectedComponents.mk x from hm).trans (mem_singleton_iff.mp ha).symm) heq⟩
  · change e.symm (e x) ∈ W
    rw [e.left_inv (mem_extChartAt_source x)]
    exact ⟨hx, mem_connectedComponent⟩
  · exact congrArg f (e.left_inv (mem_extChartAt_source x))

/-- The planar images of the intrinsic interiors, with separate copies for different
components, and the complement of a narrower compact core form an open cover.
The overlap is a union of open collars. The core meets each copy, so its complement
retracts onto a disjoint family of large circles. -/
public theorem exists_complementary_cover {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {B : Set X}
    (hB : B = (𝓡∂ 2).boundary X) (ho : IsOpen Bᶜ)
    {f : X → ℂ} (hf : Continuous f) (hi : Injective f) :
    ∃ U V : Set (ConnectedComponents X × ℂ), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (↥Bᶜ ≃ₜ U) ∧ Nonempty (ContinuousMap.HomotopyEquiv ↥(U ∩ V) B) ∧
      ∃ (j : C(ConnectedComponents X × Circle, V)) (s : C(V, ConnectedComponents X × Circle)),
        s.comp j = ContinuousMap.id _ := by
  let _ := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X
  have hc : IsCollared ((↑) : B → X) := by
    subst B
    exact isCollared_subtypeVal_boundary_of_compactSpace
  obtain ⟨K, hK, hs, hm, ⟨e⟩⟩ := collar_core hc
  let g : X → ConnectedComponents X × ℂ := fun x ↦ (ConnectedComponents.mk x, f x)
  have hg : IsEmbedding g := ((ConnectedComponents.continuous_coe.prodMk hf).isClosedEmbedding
    (fun _ _ h ↦ hi (congrArg Prod.snd h))).isEmbedding
  have hgK : IsCompact (g '' K) := hK.image hg.continuous
  have hcov : g '' Bᶜ ∪ (g '' K)ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ g '' K
    · exact Or.inl (image_mono hs hz)
    exact Or.inr hz
  refine ⟨g '' Bᶜ, (g '' K)ᶜ, open_component_image hB ho hf hi, hgK.isClosed.isOpen_compl,
    hcov, ⟨hg.homeomorphImage _⟩, ?_, circle_retract hgK ?_⟩
  · have he : g '' (Bᶜ \ K) = g '' Bᶜ ∩ (g '' K)ᶜ := image_sdiff hg.injective _ _
    let t := (hg.homeomorphImage _).trans (Homeomorph.setCongr he)
    exact ⟨t.symm.toHomotopyEquiv.trans e⟩
  · intro a
    obtain ⟨x, hx, rfl⟩ := hm a
    exact ⟨f x, x, hx, rfl⟩

end LeanGeometry.Ilmanen1995.Planar
