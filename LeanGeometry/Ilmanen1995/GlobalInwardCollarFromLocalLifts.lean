module

public import LeanGeometry.Ilmanen1995.GlobalInwardCollarFromLocalProducts

/-! # Local open lifts of a common physical inward track glue -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

/-- A common physical inward track determines a global embedded collar from
its local product lifts. At positive depth the lifts agree by injectivity of
the projection on the true interior. At zero depth they agree because they
are the prescribed original boundary visits. No global continuous lift is
required as input. -/
public theorem exists_global_inward_collar_of_local_lifts
    {B X Y : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X]
    [T2Space X] (p : X → Y) (V : Set X) (hInj : InjOn p V)
    (phase : B → X) (hPhase : Injective phase) (physical : B × I → Y)
    (hLocal : ∀ b, ∃ W : Set (B × I), IsOpen W ∧ (b,0) ∈ W ∧
      ∃ g : W → X, IsOpenEmbedding g ∧
        (∀ z, p (g z) = physical z.val) ∧
        (∀ z, z.val.2 = 0 → g z = phase z.val.1) ∧
        ∀ z, 0 < z.val.2 → g z ∈ V) :
    ∃ a : I, 0 < a ∧ a < 1 ∧
      ∃ c : B × I → X,
        IsClosedEmbedding c ∧ IsOpen (c '' ((univ : Set B) ×ˢ Iio (1 : I))) ∧
        (∀ b, c (b,0) = phase b) ∧
        (∀ b t, p (c (b,t)) = physical (b,inwardDepth a t)) ∧
        ∀ b t, 0 < t → c (b,t) ∈ V := by
  classical
  choose W hW hWZ g hG hP hGZ hGPos using hLocal
  let U := ⋃ b, W b
  have hU : IsOpen U := isOpen_iUnion hW
  have hUZ (b : B) : (b,0) ∈ U := mem_iUnion.mpr ⟨b,hWZ b⟩
  let lift (z : B × I) : X := if hz : z ∈ U then
    g (mem_iUnion.mp hz).choose ⟨z,(mem_iUnion.mp hz).choose_spec⟩ else phase z.1
  have hEval (b : B) (z : W b) : lift z.val = g b z := by
    have hz : z.val ∈ U := mem_iUnion.mpr ⟨b,z.property⟩
    dsimp only [lift]
    rw [dite_eq_left hz]
    let j := (mem_iUnion.mp hz).choose
    let w : W j := ⟨z.val,(mem_iUnion.mp hz).choose_spec⟩
    change g j w = g b z
    by_cases ht : z.val.2 = 0
    · rw [hGZ j w ht,hGZ b z ht]
    · have ht' : 0 < z.val.2 := lt_of_le_of_ne z.val.2.property.1 (Ne.symm ht)
      apply hInj (hGPos j w ht') (hGPos b z ht')
      rw [hP j w,hP b z]
  have hCLift : ContinuousOn lift U := by
    apply (continuousOn_iUnion_iff_of_isOpen hW).mpr
    intro b
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : W b ↦ lift z.val)
    rw [funext (hEval b)]
    exact (hG b).continuous
  obtain ⟨d,hd,_,hStrip⟩ := exists_uniform_closed_strip_subset hU hUZ
  let clamp (z : B × I) : B × I := (z.1,min z.2 d)
  have hClamp : Continuous clamp :=
    continuous_fst.prodMk (continuous_snd.min continuous_const)
  have hInto (z : B × I) : clamp z ∈ U :=
    hStrip ⟨mem_univ _,min_le_right _ _⟩
  let track := lift ∘ clamp
  have hTrack : Continuous track := hCLift.comp_continuous hClamp hInto
  have hZero (b : B) : track (b,0) = phase b := by
    have hClampZ : clamp (b,0) = (b,0) := Prod.ext rfl (min_eq_left hd.le)
    change lift (clamp (b,0)) = phase b
    rw [hClampZ,hEval b ⟨(b,0),hWZ b⟩,hGZ b _ rfl]
  have hOpenLocal (b : B) : ∃ W' : Set (B × I), IsOpen W' ∧ (b,0) ∈ W' ∧
      IsOpenEmbedding (fun z : W' ↦ track z.val) := by
    let W' := W b ∩ Prod.snd ⁻¹' Iio d
    have hW' : IsOpen W' := (hW b).inter (isOpen_Iio.preimage continuous_snd)
    let j (z : W') : W b := ⟨z.val,z.property.1⟩
    have hJ : IsOpenEmbedding j := IsOpenEmbedding.of_comp j (hW b).isOpenEmbedding_subtypeVal
      hW'.isOpenEmbedding_subtypeVal
    have hEq : (fun z : W' ↦ track z.val) = g b ∘ j := by
      funext z
      have hClampZ : clamp z.val = z.val := Prod.ext rfl (min_eq_left z.property.2.le)
      exact (congrArg lift hClampZ).trans (hEval b (j z))
    exact ⟨W',hW',⟨hWZ b,hd⟩,hEq.symm ▸ (hG b).comp hJ⟩
  obtain ⟨a,ha,ha₁,c,hC,hOpen,hRead⟩ := exists_global_inward_collar_of_local_products track hTrack
    (show Injective (fun b ↦ track (b,0)) by simpa only [hZero] using hPhase) hOpenLocal
  refine ⟨a,ha,ha₁,c,hC,hOpen,?_,?_,?_⟩
  · intro b
    rw [hRead,inwardDepth_zero,hZero]
  · intro b t
    have had : a ≤ d := by
      by_contra hn
      have hda : d < a := lt_of_not_ge hn
      have haR : 0 < a.val := ha
      have hdaR : d.val < a.val := hda
      have hlt : d.val/a.val < 1 := (div_lt_one₀ haR).mpr hdaR
      let u : I := ⟨d.val/a.val, div_nonneg hd.le ha.le, hlt.le⟩
      have hu : u < 1 := hlt
      have hdu : inwardDepth a u = d := Subtype.ext (by
        change a.val*(d.val/a.val) = d.val
        rw [mul_comm, div_mul_cancel₀ _ (show (0 : ℝ) < a.val from ha).ne'])
      have he : c (b,u) = c (b,1) := by
        rw [hRead,hRead,hdu,inwardDepth_one]
        change lift (b,min d d) = lift (b,min a d)
        rw [min_self,min_eq_right hda.le]
      exact hu.ne (congrArg Prod.snd (hC.injective he))
    rw [hRead]
    let z := (b,inwardDepth a t)
    have hz : clamp z = z := Prod.ext rfl (min_eq_left
      ((mul_le_of_le_one_right a.property.1 t.property.2).trans had))
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hz ▸ hInto z)
    change p (lift (clamp z)) = physical z
    rw [hz]
    exact (congrArg p (hEval j ⟨z,hj⟩)).trans (hP j ⟨z,hj⟩)
  · intro b t ht
    rw [hRead]
    let z := clamp (b,inwardDepth a t)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hInto (b,inwardDepth a t))
    change lift z ∈ V
    rw [hEval j ⟨z,hj⟩]
    exact hGPos j ⟨z,hj⟩ (lt_min (mul_pos ha ht) hd)

namespace MaterialCutOpen

/-- In the genuine cut-open space the interior projection is injective.
Thus open local lifts of one material displacement assemble automatically,
while each visit on the zero section retains its original germ. -/
public theorem exists_native_inward_collar_of_local_lifts
    {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    {A : Set M} (hA : IsOpen A) [CompactSpace (MaterialCutOpen A)]
    (physical : ↥(boundary A) × I → M)
    (hLocal : ∀ b, ∃ W : Set (↥(boundary A) × I), IsOpen W ∧ (b,0) ∈ W ∧
      ∃ g : W → MaterialCutOpen A, IsOpenEmbedding g ∧
        (∀ z, (g z).project.val = physical z.val) ∧
        (∀ z, z.val.2 = 0 → g z = z.val.1.val) ∧
        ∀ z, 0 < z.val.2 → (g z).project.val ∈ A) :
    ∃ a : I, 0 < a ∧ a < 1 ∧
      ∃ c : ↥(boundary A) × I → MaterialCutOpen A,
        IsClosedEmbedding c ∧ IsOpen (c '' ((univ : Set ↥(boundary A)) ×ˢ Iio (1 : I))) ∧
        (∀ b, c (b,0) = b.val) ∧
        (∀ b t, (c (b,t)).project.val = physical (b,inwardDepth a t)) ∧
        ∀ b t, 0 < t → (c (b,t)).project.val ∈ A := by
  let : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  let : CompactSpace ↥(boundary A) := isCompact_iff_compactSpace.mp isCompact_boundary
  let p (x : MaterialCutOpen A) := x.project.val
  let V : Set (MaterialCutOpen A) := {x | p x ∈ A}
  have hV : V = range (ofInterior hA) := (range_ofInterior hA).symm
  have hInj : InjOn p V := by
    rw [hV]
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    exact congrArg (ofInterior hA) (Subtype.ext he)
  exact exists_global_inward_collar_of_local_lifts p V hInj Subtype.val Subtype.val_injective
    physical hLocal

end MaterialCutOpen

end LeanGeometry.Ilmanen1995
