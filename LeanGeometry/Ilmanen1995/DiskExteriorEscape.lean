module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.NormNum
import LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift

/-!
# Connected sets outside finite families of coordinate disks

Ilmanen (1995), §4, pp. 23–25. Before filling disks, retain the part of a connected
set outside the closed disks and join it through thin annuli. Only the disks met
by the original set have to lie inside the permitted open region.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set

variable {X ι : Type*} [TopologicalSpace X] {P C : Set X}

/-- Add one open neighborhood and remove its closed core. The annulus lies on
one side of any separation, so adding the core back to that side separates `C`. -/
private theorem preconnected_union_sdiff_of_collar {D T : Set X}
    (hC : IsPreconnected C) (hCD : (C ∩ D).Nonempty) (hD : IsClosed D)
    (hT : IsOpen T) (hDT : D ⊆ T) (hann : IsPreconnected (T \ D)) :
    IsPreconnected ((C ∪ T) \ D) := by
  let S := (C ∪ T) \ D
  have hsub : T \ D ⊆ S := fun _ h ↦ ⟨Or.inr h.1, h.2⟩
  have hfill (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : S ⊆ U ∪ V)
      (hVne : (S ∩ V).Nonempty) (hmiss : ¬ ((T \ D) ∩ V).Nonempty) :
      (S ∩ (U ∩ V)).Nonempty := by
    obtain ⟨y, hy, hyD⟩ := hCD
    obtain ⟨x, ⟨hx, hxD⟩, hxV⟩ := hVne
    have hxC : x ∈ C := hx.resolve_right (fun hxT ↦ hmiss ⟨x, ⟨hxT, hxD⟩, hxV⟩)
    have hcover : C ⊆ (U ∪ T) ∪ (V \ D) := by
      intro z hz
      by_cases hzD : z ∈ D
      · exact Or.inl (Or.inr (hDT hzD))
      exact (hcov ⟨Or.inl hz, hzD⟩).elim (fun h ↦ Or.inl (Or.inl h))
        (fun h ↦ Or.inr ⟨h, hzD⟩)
    obtain ⟨z, hz, hzUT, hzV, hzD⟩ := hC _ _ (hU.union hT) (hV.sdiff hD) hcover
      ⟨y, hy, Or.inr (hDT hyD)⟩ ⟨x, hxC, hxV, hxD⟩
    exact ⟨z, ⟨Or.inl hz, hzD⟩, hzUT.resolve_right (fun hzT ↦ hmiss ⟨z, ⟨hzT, hzD⟩, hzV⟩),
      hzV⟩
  intro U V hU hV hcov hUne hVne
  by_cases hv : ((T \ D) ∩ V).Nonempty
  · by_cases hu : ((T \ D) ∩ U).Nonempty
    · obtain ⟨z, hz, hzUV⟩ := hann U V hU hV (hsub.trans hcov) hu hv
      exact ⟨z, hsub hz, hzUV⟩
    · rw [inter_comm U V]
      exact hfill V U hV hU (by rwa [union_comm]) hUne hu
  · exact hfill U V hU hV hcov hVne hv

/-- Bypass finitely many closed sets inside `P`. Each closed set met by `C` needs
an open neighborhood in `P` avoiding all the other closed sets and having a
preconnected remainder. The output contains *every* surviving point of `C`. -/
public theorem exists_preconnected_exterior_of_collars [Finite ι] (D : ι → Set X)
    (hD : ∀ i, IsClosed (D i)) (hC : IsPreconnected C) (hCP : C ⊆ P)
    (hcollar : ∀ i, (C ∩ D i).Nonempty → ∃ T : Set X, IsOpen T ∧ D i ⊆ T ∧ T ⊆ P ∧
      (∀ j, j ≠ i → Disjoint T (D j)) ∧ IsPreconnected (T \ D i)) :
    ∃ Z : Set X, IsPreconnected Z ∧ C \ ⋃ i, D i ⊆ Z ∧ Z ⊆ P \ ⋃ i, D i := by
  -- A new detour never creates intersections with another core.
  have aux (s : Set ι) (hs : s.Finite) :
      ∃ Z : Set X, IsPreconnected Z ∧ C \ ⋃ i ∈ s, D i ⊆ Z ∧ Z ⊆ P \ ⋃ i ∈ s, D i ∧
        ∀ j, Z ∩ D j ⊆ C := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨C, hC, sdiff_subset, by simpa using hCP, fun _ ↦ inter_subset_left⟩
    | @insert i s hi _ ih =>
      obtain ⟨Z, hZ, hCZ, hZP, hkeep⟩ := ih
      rw [biUnion_insert]
      have hsub : C \ (D i ∪ ⋃ j ∈ s, D j) ⊆ Z \ D i := fun _ h ↦
        ⟨hCZ ⟨h.1, fun hj ↦ h.2 (Or.inr hj)⟩, fun hx ↦ h.2 (Or.inl hx)⟩
      by_cases hhit : (Z ∩ D i).Nonempty
      · obtain ⟨T, hT, hDT, hTP, hdis, hann⟩ := hcollar i (by
          obtain ⟨x, hx⟩ := hhit
          exact ⟨x, hkeep i hx, hx.2⟩)
        refine ⟨(Z ∪ T) \ D i, preconnected_union_sdiff_of_collar hZ hhit (hD i) hT hDT hann,
          hsub.trans (fun _ h ↦ ⟨Or.inl h.1, h.2⟩), ?_, ?_⟩
        · intro x hx
          refine ⟨hx.1.elim (fun hz ↦ (hZP hz).1) (fun ht ↦ hTP ht), ?_⟩
          rintro (hd | hu)
          · exact hx.2 hd
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hu
          exact hx.1.elim (fun hz ↦ (hZP hz).2 hu)
            (fun ht ↦ disjoint_left.mp (hdis j (ne_of_mem_of_not_mem hj hi)) ht hxj)
        · intro j x hx
          rcases hx.1.1 with hz | ht
          · exact hkeep j ⟨hz, hx.2⟩
          by_cases hji : j = i
          · exact (hx.1.2 (hji ▸ hx.2)).elim
          exact (disjoint_left.mp (hdis j hji) ht hx.2).elim
      · refine ⟨Z, hZ, hsub.trans sdiff_subset, ?_, hkeep⟩
        intro x hx
        exact ⟨(hZP hx).1, fun h ↦ h.elim (fun hd ↦ hhit ⟨x, hx, hd⟩) (hZP hx).2⟩
  obtain ⟨Z, hZ, hsub, hZP, _⟩ := aux univ finite_univ
  exact ⟨Z, hZ, by simpa using hsub, by simpa using hZP⟩

variable [Finite ι] [T2Space X]

/-- Retain all exterior points of `C` in one preconnected set inside the same open
region. The coordinate closed disks can be centered in different charts. Shrinking
their collars uses only pairwise disjointness of the closed disks themselves. -/
public theorem exists_preconnected_exterior_of_chart_disks
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) (e : ι → OpenPartialHomeomorph X E)
    (c : ι → E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (ht : ∀ i, closedBall (c i) (r i) ⊆ (e i).target)
    (hP : IsOpen P) (hC : IsPreconnected C) (hCP : C ⊆ P) :
    let D := fun i ↦ (e i).symm '' closedBall (c i) (r i)
    Pairwise (Disjoint on D) → (∀ i, (C ∩ D i).Nonempty → D i ⊆ P) →
      ∃ Z : Set X, IsPreconnected Z ∧ C \ ⋃ i, D i ⊆ Z ∧ Z ⊆ P \ ⋃ i, D i := by
  intro D hdis hmeet
  have hD (i) : IsClosed (D i) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((e i).continuousOn_symm.mono (ht i))).isClosed
  refine exists_preconnected_exterior_of_collars D hD hC hCP ?_
  intro i hi
  let O := P \ ⋃ j ∈ ({i} : Set ι)ᶜ, D j
  have hO : IsOpen O :=
    hP.sdiff ((toFinite _).isClosed_biUnion fun j _ ↦ hD j)
  have hDO : D i ⊆ O := by
    intro x hx
    refine ⟨hmeet i hi hx, ?_⟩
    intro h
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (hdis (Ne.symm hj)) hx hxj
  have hsub : closedBall (c i) (r i) ⊆ (e i).symm.source ∩ (e i).symm ⁻¹' O :=
    fun z hz ↦ ⟨ht i hz, hDO ⟨z, hz, rfl⟩⟩
  obtain ⟨ε, hε, hεsub⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open
    ((e i).symm.isOpen_inter_preimage hO) hsub
  rw [thickening_closedBall hε (hr i)] at hεsub
  let B := ball (c i) (ε + r i)
  have hb : closedBall (c i) (r i) ⊆ B := closedBall_subset_ball (lt_add_of_pos_left _ hε)
  have hBt : B ⊆ (e i).symm.source := hεsub.trans inter_subset_left
  have hBO : (e i).symm '' B ⊆ O := image_subset_iff.mpr (hεsub.trans inter_subset_right)
  refine ⟨(e i).symm '' B, (e i).symm.isOpen_image_of_subset_source isOpen_ball hBt,
    image_mono hb, hBO.trans sdiff_subset, ?_, ?_⟩
  · intro j hji
    exact disjoint_left.mpr fun x hx hxj ↦ (hBO hx).2 (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)
  · have hann : IsPreconnected (B \ closedBall (c i) (r i)) := by
      simpa [B, iUnion_const] using
        isPreconnected_ball_sdiff_disjoint_closedBalls hdim (c i) (add_pos_of_pos_of_nonneg hε (hr i))
          ({()} : Finset Unit) (fun _ ↦ c i) (fun _ ↦ r i) (fun _ _ ↦ hr i)
          (fun _ _ _ _ h ↦ (h (Subsingleton.elim _ _)).elim) (fun _ _ ↦ hb)
    dsimp only [D]
    rw [← ((e i).symm.injOn.mono hBt).image_sdiff_subset hb]
    exact hann.image _ ((e i).symm.continuousOn.mono (sdiff_subset.trans hBt))

omit [T2Space X] in
/-- If an endpoint outside the larger region lies in a removed disk, a connected
escape starting outside all disks must first reach an exterior point outside `K`.
Otherwise that disk and the union of the other disks with `closure K` separate `C`. -/
private theorem exterior_not_subset_of_escape (D : ι → Set X) (hD : ∀ i, IsClosed (D i))
    (hdis : Pairwise (Disjoint on D)) (hC : IsPreconnected C)
    {K K' : Set X} (hKK' : K ⊆ K') (hesc : ¬ C ⊆ K')
    (hsmall : ∀ i, (C ∩ D i).Nonempty → (closure K ∩ D i).Nonempty → D i ⊆ K')
    {x : X} (hx : x ∈ C \ ⋃ i, D i) :
    ¬ C \ ⋃ i, D i ⊆ K := by
  intro h
  obtain ⟨y, hy, hy'⟩ := not_subset.mp hesc
  have hyD : y ∈ ⋃ i, D i := by
    by_contra hyn
    exact hy' (hKK' (h ⟨hy, hyn⟩))
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hyD
  let H := closure K ∪ ⋃ j ∈ ({i} : Set ι)ᶜ, D j
  have hH : IsClosed H :=
    isClosed_closure.union ((toFinite _).isClosed_biUnion fun j _ ↦ hD j)
  have hd : Disjoint H (D i) := by
    refine disjoint_left.mpr ?_
    rintro z (hz | hz) hzi
    · exact hy' (hsmall i ⟨y, hy, hyi⟩ ⟨z, hz, hzi⟩ hyi)
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz
    exact disjoint_left.mp (hdis hj) hzj hzi
  have hcov : C ⊆ (D i)ᶜ ∪ Hᶜ := fun z _ ↦
    or_iff_not_imp_left.mpr fun hz hH' ↦ disjoint_left.mp hd hH' (not_not.mp hz)
  obtain ⟨z, hz, hzi, hzH⟩ := hC _ _ (hD i).isOpen_compl hH.isOpen_compl hcov
    ⟨x, hx.1, fun hxi ↦ hx.2 (mem_iUnion.mpr ⟨i, hxi⟩)⟩
    ⟨y, hy, fun hyH ↦ disjoint_left.mp hd hyH hyi⟩
  apply hzH
  by_cases hzD : z ∈ ⋃ j, D j
  · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzD
    have hji : j ≠ i := fun hji ↦ hzi (hji ▸ hzj)
    exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, hzj⟩)
  · exact Or.inl (subset_closure (h ⟨hz, hzD⟩))

/-- Escape in the exterior used for disk gluing. Excise the entire closed coordinate
disk of radius `2` inside each radius-`9/4` chart. Each disk meeting `C` and
`closure K` must fit in the larger region `K'`, which the given set `C` escapes. -/
public theorem exists_preconnected_disk_exterior_escape (e : ι → OpenPartialHomeomorph X ℂ)
    (ht : ∀ i, (e i).target = ball 0 (9 / 4))
    (hP : IsOpen P) (hC : IsPreconnected C) (hCP : C ⊆ P)
    {K K' : Set X} (hKK' : K ⊆ K') (hesc : ¬ C ⊆ K') {x : X} :
    let D := fun i ↦ (e i).symm '' closedBall (0 : ℂ) 2
    Pairwise (Disjoint on D) → (∀ i, (C ∩ D i).Nonempty → D i ⊆ P) →
      (∀ i, (C ∩ D i).Nonempty → (closure K ∩ D i).Nonempty → D i ⊆ K') →
      x ∈ C \ ⋃ i, D i →
      ∃ Z : Set X, IsPreconnected Z ∧ x ∈ Z ∧ Z ⊆ P \ ⋃ i, D i ∧ ¬ Z ⊆ K := by
  intro D hdis hmeet hsmall hx
  have htarget (i) : closedBall (0 : ℂ) 2 ⊆ (e i).target := by
    rw [ht]
    exact closedBall_subset_ball (by norm_num)
  have hD (i) : IsClosed (D i) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((e i).continuousOn_symm.mono (htarget i))).isClosed
  obtain ⟨Z, hZ, hCZ, hZP⟩ := exists_preconnected_exterior_of_chart_disks
    Complex.finrank_real_complex.ge e (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ by norm_num)
    htarget hP hC hCP hdis hmeet
  exact ⟨Z, hZ, hCZ hx, hZP, fun h ↦
    exterior_not_subset_of_escape D hD hdis hC hKK' hesc hsmall hx (hCZ.trans h)⟩

/-- Transfer an escape back to the material exterior. It suffices that the points
of the material region `L` in the comparison domain map into `K`. -/
public theorem exists_preconnected_escape_of_exterior_homeomorph
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {A L : Set M} {B K Z : Set N} (g : A ≃ₜ B)
    (hmap : ∀ y : A, y.val ∈ L → (g y).val ∈ K)
    {x : A} (hZ : IsPreconnected Z) (hx : (g x).val ∈ Z) (hZB : Z ⊆ B) (hesc : ¬ Z ⊆ K) :
    ∃ R : Set M, IsPreconnected R ∧ x.val ∈ R ∧ R ⊆ A ∧ ¬ R ⊆ L := by
  have hpre : IsPreconnected ((Subtype.val : B → N) ⁻¹' Z) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rwa [image_preimage_eq_inter_range, Subtype.range_val, inter_eq_self_of_subset_left hZB]
  let f : B → M := Subtype.val ∘ g.symm
  have hf : Continuous f := continuous_subtype_val.comp g.symm.continuous
  refine ⟨_, hpre.image f hf.continuousOn, ⟨g x, hx, congrArg Subtype.val (g.symm_apply_apply x)⟩,
    image_subset_iff.mpr (fun y _ ↦ (g.symm y).property), ?_⟩
  intro h
  apply hesc
  intro z hz
  let y : B := ⟨z, hZB hz⟩
  have hy := hmap (g.symm y) (h ⟨y, hz, rfl⟩)
  rwa [g.apply_symm_apply] at hy

end LeanGeometry.Ilmanen1995
