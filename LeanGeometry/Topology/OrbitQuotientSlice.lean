module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Topology.Algebra.ProperAction.Orbit
public import TauCeti.Topology.Algebra.ProperAction.Basic

/-! # Local charts on an orbit space with finite stabilizers

For a proper action, a transverse slice at a point with finite stabilizer
gives a local chart of the orbit space by the quotient of the slice by
that stabilizer. The stabilizer action on the slice need not be faithful.
-/

public section
namespace LeanGeometry

open Set Filter Topology MulAction
open scoped Pointwise

private theorem exists_homeomorph_orbit_range {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] (H : Type*) [Group H] [MulAction H A]
    [ContinuousConstSMul H A] (f : A → Y) (hc : Continuous f) (ho : IsOpenMap f)
    (horb : ∀ x y, f x = f y ↔ x ∈ orbit H y) :
    ∃ e : orbitRel.Quotient H A ≃ₜ range f,
      ∀ x, (e (Quotient.mk (orbitRel H A) x) : Y) = f x := by
  let q := Quotient.mk (orbitRel H A)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  let r : orbitRel.Quotient H A → Y := Quotient.lift f
    (fun x y h ↦ (horb x y).mpr (orbitRel_apply.mp h))
  have hi : Function.Injective r := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound (orbitRel_apply.mpr ((horb x y).mp h))
  have he : IsOpenEmbedding r := .of_continuous_injective_isOpenMap
    (hq.continuous_comp_iff.mp hc) hi (hq.isOpenMap_iff.mpr ho)
  have hr : range r = range f := by
    rw [show f = r ∘ q from rfl, hq.surjective.range_comp]
  exact ⟨he.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr), fun _ ↦ rfl⟩

variable {G X S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ProperSMul G X] [TopologicalSpace S]

omit [ProperSMul G X] [IsTopologicalGroup G] in
private theorem slice_continuousAt {σ : S → X} {e : OpenPartialHomeomorph (G × S) X}
    (he : (fun p : G × S ↦ p.1 • σ p.2) = e) {s : S} (hs : (1, s) ∈ e.source) :
    ContinuousAt σ s := by
  have h := (e.continuousAt hs).comp (f := fun t ↦ ((1 : G), t))
    (continuousAt_const.prodMk continuousAt_id)
  simpa only [← he, Function.comp_def, one_smul] using h

omit [IsTopologicalGroup G] in
private theorem slice_quotient_isOpenMap {σ : S → X} {e : OpenPartialHomeomorph (G × S) X}
    (he : (fun p : G × S ↦ p.1 • σ p.2) = e)
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) {U : Set S} (hU : IsOpen U)
    (hsub : V ×ˢ U ⊆ e.source) :
    IsOpenMap (fun s : U ↦ Quotient.mk (orbitRel G X) (σ s.val)) := by
  let q := Quotient.mk (orbitRel G X)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  intro A hA
  let B := interior V ×ˢ (Subtype.val '' A)
  have hb : IsOpen B := isOpen_interior.prod (hU.isOpenMap_subtype_val A hA)
  have hb' : B ⊆ e.source := by
    rintro ⟨g, s⟩ ⟨hg, t, -, rfl⟩
    exact hsub ⟨interior_subset hg, t.property⟩
  have hi : (fun s : U ↦ q (σ s.val)) '' A = q '' (e '' B) := by
    rw [← he]
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨σ s.val, ⟨(1, s.val), ⟨mem_interior_iff_mem_nhds.mpr hV, s, hs, rfl⟩,
        one_smul G _⟩, rfl⟩
    · rintro ⟨_, ⟨⟨g, s⟩, ⟨-, t, ht, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, ht, orbitRel.Quotient.quotient_smul_eq.symm⟩
  rw [show (fun s : U ↦ Quotient.mk (orbitRel G X) (σ s.val)) '' A = _ from hi]
  exact hq.isOpenMap _ (e.isOpen_image_of_subset_source hb hb')

variable (H : Subgroup G) [Finite H] [MulAction H S] [ContinuousConstSMul H S]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem exists_open_invariant_subset {s₀ : S} (hfix : ∀ h : H, h • s₀ = s₀)
    {B : Set S} (hB : B ∈ 𝓝 s₀) :
    ∃ U : SubMulAction H S, IsOpen (U : Set S) ∧ s₀ ∈ U ∧ (U : Set S) ⊆ B := by
  let U : SubMulAction H S := {
    carrier := ⋂ h : H, (fun s : S ↦ h • s) ⁻¹' interior B
    smul_mem' := fun h s hs ↦ mem_iInter.mpr fun k ↦ by
      change k • h • s ∈ interior B
      rw [← mul_smul]
      exact mem_iInter.mp hs (k * h) }
  refine ⟨U, isOpen_iInter_of_finite fun h ↦ isOpen_interior.preimage
    (continuous_const_smul h), mem_iInter.mpr fun h ↦ ?_, fun s hs ↦ ?_⟩
  · change h • s₀ ∈ interior B
    rw [hfix]
    exact mem_interior_iff_mem_nhds.mpr hB
  · have h : (1 : H) • s ∈ interior B := mem_iInter.mp hs 1
    rw [one_smul] at h
    exact interior_subset h

/-- A transverse slice for a proper action at a point of finite stabilizer
induces a homeomorphism of the quotient of an arbitrarily small invariant
neighborhood onto an open neighborhood in the orbit space. The slice
records all group elements relating two representatives, including each
stabilizer. Only the germ of the slice and its equivariance are needed. -/
theorem exists_orbitQuotientSlice (σ : S → X) (s₀ : S) (hH : H = stabilizer G (σ s₀))
    (hfix : ∀ h : H, h • s₀ = s₀)
    (heq : ∀ᶠ s in 𝓝 s₀, ∀ h : H, σ (h • s) = h.val • σ s)
    (hloc : IsLocalHomeomorphOn (fun p : G × S ↦ p.1 • σ p.2) {(1, s₀)})
    {W : Set S} (hW : W ∈ 𝓝 s₀) :
    ∃ U : SubMulAction H S, IsOpen (U : Set S) ∧ s₀ ∈ U ∧ (U : Set S) ⊆ W ∧
      ContinuousOn σ U ∧
      (∀ s ∈ U, ∀ t ∈ U, ∀ g : G,
        g • σ s = σ t ↔ ∃ h : H, h.val = g ∧ h • s = t) ∧
      (∀ s ∈ U, stabilizer G (σ s) = (stabilizer H s).map H.subtype) ∧
      ∃ V : Set (orbitRel.Quotient G X), IsOpen V ∧ Quotient.mk (orbitRel G X) (σ s₀) ∈ V ∧
        ∃ f : orbitRel.Quotient H U ≃ₜ V,
          ∀ s : U, (f (Quotient.mk (orbitRel H U) s) : orbitRel.Quotient G X) =
            Quotient.mk (orbitRel G X) (σ s.val) := by
  obtain ⟨e, h₀, he⟩ := hloc (1, s₀) rfl
  obtain ⟨V, hV, A, hA, hVA⟩ := mem_nhds_prod_iff.mp (e.open_source.mem_nhds h₀)
  let P := {g : G | ∃ h : H, g * h.val⁻¹ ∈ V}
  have hP : P ∈ 𝓝ˢ (stabilizer G (σ s₀) : Set G) := by
    rw [← hH, mem_nhdsSet_iff_forall]
    intro g hg
    have ht : Tendsto (fun k : G ↦ k * g⁻¹) (𝓝 g) (𝓝 1) := by
      have hc : Continuous (fun k : G ↦ k * g⁻¹) := continuous_id.mul continuous_const
      simpa only [mul_inv_cancel] using hc.tendsto g
    exact mem_of_superset (ht hV) (fun _ ha ↦ ⟨⟨g, hg⟩, ha⟩)
  obtain ⟨B, hB, hBP⟩ := ProperSMul.mem_nhdsSet_stabilizer_iff.mp hP
  have hc := slice_continuousAt he h₀
  obtain ⟨U, hU, hs₀, hsub⟩ := exists_open_invariant_subset H hfix
    (inter_mem hW (inter_mem hA (inter_mem (hc hB) heq)))
  have hsource : V ×ˢ (U : Set S) ⊆ e.source :=
    fun _ h ↦ hVA ⟨h.1, (hsub h.2).2.1⟩
  have h1 := mem_of_mem_nhds hV
  have hσ : ContinuousOn σ U :=
    fun _ hs ↦ (slice_continuousAt he (hsource ⟨h1, hs⟩)).continuousWithinAt
  have hmove (s : S) (hs : s ∈ U) (t : S) (ht : t ∈ U) (g : G) :
      g • σ s = σ t ↔ ∃ h : H, h.val = g ∧ h • s = t := by
    constructor
    · intro h
      have hg : g ∈ P :=
        hBP ⟨σ t, ⟨σ s, (hsub hs).2.2.1, h⟩, (hsub ht).2.2.1⟩
      obtain ⟨a, ha⟩ := hg
      have hpair : (g * a.val⁻¹, a • s) = ((1 : G), t) := by
        apply e.injOn (hsource ⟨ha, U.smul_mem a hs⟩) (hsource ⟨h1, ht⟩)
        rw [← he]
        change (g * a.val⁻¹) • σ (a • s) = (1 : G) • σ t
        rw [(hsub hs).2.2.2 a, mul_smul, inv_smul_smul, one_smul, h]
      obtain ⟨ha', has⟩ := Prod.ext_iff.mp hpair
      exact ⟨a, (mul_inv_eq_one.mp ha').symm, has⟩
    · rintro ⟨a, rfl, rfl⟩
      exact ((hsub hs).2.2.2 a).symm
  refine ⟨U, hU, hs₀, fun _ h ↦ (hsub h).1, hσ, hmove, ?_, ?_⟩
  · intro s hs
    ext g
    rw [mem_stabilizer_iff, hmove s hs s hs, Subgroup.mem_map]
    exact exists_congr fun h ↦ and_comm
  · let q := Quotient.mk (orbitRel G X)
    let f := fun s : U ↦ q (σ s.val)
    have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
    have hfc : Continuous f :=
      hq.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hσ)
    have hfo : IsOpenMap f := slice_quotient_isOpenMap he hV hU hsource
    refine ⟨range f, hfo.isOpen_range, ⟨⟨s₀, hs₀⟩, rfl⟩,
      exists_homeomorph_orbit_range H f hfc hfo ?_⟩
    intro s t
    constructor
    · intro h
      obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact h)
      obtain ⟨a, -, ha⟩ := (hmove t t.property s s.property g).mp hg
      exact ⟨a, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      exact Quotient.sound (orbitRel_apply.mpr
        ⟨a.val, (hmove t t.property _ (U.smul_mem a t.property) _).mpr ⟨a, rfl, rfl⟩⟩)

end LeanGeometry
