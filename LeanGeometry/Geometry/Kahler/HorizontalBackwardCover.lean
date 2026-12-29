module

public import Mathlib.Topology.Homotopy.Lifting

/-! # Continuing locally constant transition data on a simply connected space

For each point, prescribe bijections from its fiber to the nearby fibers.
Local constancy on overlaps equips the total space with the topology of
a covering. Lifting the identity then extends one initial value globally.
The fibers themselves carry no preassigned topology.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X] {B : X → Type*}

private theorem cover_of_open_sheets [TopologicalSpace (Σ x, B x)]
    (U : X → Set X) (ho : ∀ a, IsOpen (U a)) (ha : ∀ a, a ∈ U a)
    (E : ∀ a, ∀ x : U a, B a ≃ B x)
    (hc : Continuous (Sigma.fst : (Σ x, B x) → X))
    (he : ∀ a v, Continuous (fun x : U a ↦ Sigma.mk (β := B) x.val (E a x v)))
    (hs : ∀ a v, IsOpen (range (fun x : U a ↦ Sigma.mk (β := B) x.val (E a x v)))) :
    IsCoveringMap (Sigma.fst : (Σ x, B x) → X) := by
  intro a
  let : TopologicalSpace (B a) := ⊥
  let : DiscreteTopology (B a) := ⟨rfl⟩
  let Y := (Sigma.fst : (Σ x, B x) → X) ⁻¹' U a
  let g : Y → U a := fun y ↦ ⟨y.val.1,y.property⟩
  let i : Y → B a := fun y ↦ (E a (g y)).symm y.val.2
  let j : U a × B a → Y := fun p ↦ ⟨⟨p.1.val, E a p.1 p.2⟩,p.1.property⟩
  have hg : Continuous g := (hc.comp continuous_subtype_val).subtype_mk _
  have hi : Continuous i := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    apply continuousAt_const.congr_of_eventuallyEq (f := fun _ ↦ i y)
    have hr : y.val ∈ range (fun x : U a ↦ Sigma.mk (β := B) x.val (E a x (i y))) := by
      refine ⟨g y, ?_⟩
      simp only [i, Equiv.apply_symm_apply]
      rfl
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((hs a (i y)).eventually_mem hr)] with z hz
    obtain ⟨x,hx⟩ := hz
    rcases z with ⟨z,hz⟩
    change Sigma.mk (β := B) x.val (E a x (i y)) = z at hx
    subst z
    exact Equiv.symm_apply_apply (E a x) (i y)
  have hj : Continuous j := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have h : Continuous (fun t : U a × B a ↦ j (t.1,p.2)) :=
      ((he a p.2).comp continuous_fst).subtype_mk _
    apply h.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      ((isOpen_discrete {p.2}).eventually_mem (mem_singleton p.2))] with t ht
    change t.2 = p.2 at ht
    change j t = j (t.1,p.2)
    rw [← ht]
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := B a)
  let H : Y ≃ₜ U a × B a := {
    toFun := fun y ↦ (g y, i y)
    invFun := j
    left_inv := fun y ↦ by
      apply Subtype.ext
      simp only [j, i, Equiv.apply_symm_apply]
      rfl
    right_inv := fun x ↦ Prod.ext rfl ((E a x.1).symm_apply_apply x.2)
    continuous_toFun := hg.prodMk hi
    continuous_invFun := hj }
  exact ⟨inferInstance, U a, ha a, ho a, (ho a).preimage hc, H, fun _ ↦ rfl⟩

/-- On a simply connected, locally path connected base, a choice of
fiber value extends to a section which is constant in all local labels. -/
theorem exists_section_of_locally_constant_transition
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (U : X → Set X) (ho : ∀ a, IsOpen (U a)) (ha : ∀ a, a ∈ U a)
    (E : ∀ a, ∀ x : U a, B a ≃ B x)
    (he : ∀ a b x (hx : x ∈ U a) (hy : x ∈ U b) (v : B a) (u : B b),
      E a ⟨x,hx⟩ v = E b ⟨x,hy⟩ u →
      ∀ᶠ y in 𝓝 x, ∀ (h : y ∈ U a) (g : y ∈ U b), E a ⟨y,h⟩ v = E b ⟨y,g⟩ u)
    (x₀ : X) (v₀ : B x₀) :
    ∃ s : ∀ x, B x, s x₀ = v₀ ∧
      ∀ a x, x ∈ U a → ∃ v : B a, ∀ᶠ y in 𝓝 x,
        ∀ h : y ∈ U a, s y = E a ⟨y,h⟩ v := by
  let f := fun a v (x : U a) ↦ Sigma.mk (β := B) x.val (E a x v)
  let : TopologicalSpace (Σ x, B x) := ⨆ a, ⨆ v, TopologicalSpace.coinduced (f a v) inferInstance
  have hc : Continuous (Sigma.fst : (Σ x, B x) → X) :=
    continuous_iSup_dom.mpr fun _ ↦ continuous_iSup_dom.mpr fun _ ↦
      continuous_coinduced_dom.mpr continuous_subtype_val
  have hf (a) (v : B a) : Continuous (f a v) :=
    continuous_iSup_rng (continuous_iSup_rng continuous_coinduced_rng)
  have hs (a) (v : B a) : IsOpen (range (f a v)) := by
    refine isOpen_iSup_iff.mpr fun b ↦ isOpen_iSup_iff.mpr fun u ↦ isOpen_coinduced.mpr ?_
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨x,hx⟩ ⟨⟨y,hy⟩,h⟩
    obtain ⟨rfl,hval⟩ := Sigma.mk.inj h
    filter_upwards [continuous_subtype_val.continuousAt.eventually ((ho a).eventually_mem hy),
      continuous_subtype_val.continuousAt.eventually (he a b _ hy hx v u (eq_of_heq hval))]
      with z hz heq
    exact ⟨⟨z.val,hz⟩,congrArg (Sigma.mk (β := B) z.val) (heq hz z.property)⟩
  have hcov := cover_of_open_sheets U ho ha E hc hf hs
  obtain ⟨L,⟨hL₀,hL⟩,_⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    (Sigma.mk (β := B) x₀ v₀) rfl
  have hex (x : X) : ∃ v : B x, L x = ⟨x,v⟩ := by
    have h : (L x).1 = x := congrFun hL x
    generalize L x = t at h ⊢
    cases t with
    | mk a v => cases h; exact ⟨v,rfl⟩
  choose s hse using hex
  refine ⟨s,eq_of_heq (Sigma.mk.inj ((hse x₀).symm.trans hL₀)).2, ?_⟩
  intro a x hx
  let v := (E a ⟨x,hx⟩).symm (s x)
  have hr : L x ∈ range (f a v) := by
    rw [hse]
    exact ⟨⟨x,hx⟩,congrArg (Sigma.mk (β := B) x) ((E a ⟨x,hx⟩).apply_symm_apply (s x))⟩
  refine ⟨v, ?_⟩
  filter_upwards [L.continuous.continuousAt.eventually ((hs a v).eventually_mem hr)] with y hy
  intro h
  rw [hse] at hy
  obtain ⟨⟨z,hz⟩,hval⟩ := hy
  obtain ⟨rfl,hh⟩ := Sigma.mk.inj hval
  exact (eq_of_heq hh).symm

end LeanGeometry.Kahler
