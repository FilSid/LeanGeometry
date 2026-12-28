module

public import LeanGeometry.Geometry.Kahler.PrimitiveChartTransfer

/-! # Patching local chart estimates over open submanifolds

Each regular base chart supplies an almost everywhere assertion on
its open inverse image. Only countably many such open sets are needed
inside any one ambient chart. No global chart on the base is chosen.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

/-- A predicate detected almost everywhere in the preferred charts of
an open submanifold also holds in any ambient chart over the same set. -/
theorem ae_potentialDomain_of_open (U : Opens X) {P : X → Prop}
    (h : ∀ x : U, ∀ᵐ y ∂volume.restrict (potentialDomain (achart V x) ⊤),
      P ((euclideanChart (achart V x)).symm y).val)
    (e : Chart n X) :
    ∀ᵐ y ∂volume.restrict (potentialDomain e U), P ((euclideanChart e).symm y) := by
  let D := fun x : U ↦ (potentialDomain e U : Set E) ∩
    (euclideanChart e).symm ⁻¹' (chartAt V x.val).source
  have ho (x : U) : IsOpen (D x) := by
    have h' := (euclideanChart e).isOpen_inter_preimage_symm
      (U.isOpen.inter (chartAt V x.val).open_source)
    simpa only [D,potentialDomain,Opens.coe_mk,preimage_inter,inter_assoc] using h'
  have hs : ⋃ x : U, D x = (potentialDomain e U : Set E) := by
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) ?_
    intro y hy
    exact mem_iUnion.mpr ⟨⟨_,hy.2⟩,hy,mem_chart_source _ _⟩
  obtain ⟨s,hc,he⟩ := isOpen_iUnion_countable D ho
  rw [← hs,← he,ae_restrict_biUnion_iff _ hc]
  intro x _
  let q := achart V x.val
  let W : Opens X := U ⊓ ⟨q.val.source,q.val.open_source⟩
  have hW : (potentialDomain e W : Set E) = D x := by
    ext y
    exact and_assoc.symm
  rw [← hW]
  refine ae_potentialDomain_of_cover W (fun _ : Unit ↦ q) ?_ (fun _ ↦ ?_) e
  · intro z hz
    exact mem_iUnion.mpr ⟨(),hz.2⟩
  filter_upwards [ae_restrict_mem (potentialDomain q W).isOpen.measurableSet,
    ae_restrict_of_ae (ae_imp_of_ae_restrict (h x))] with y hy hy'
  let z := (euclideanModelEquiv n).symm y
  have hz : z ∈ q.val.target := hy.1
  have hU : q.val.symm z ∈ U := hy.2.1
  have hw : z ∈ (achart V x).val.target := by
    have hm := q.val.map_subtype_source (s := U) ⟨x⟩
      (x := ⟨q.val.symm z,hU⟩) (q.val.map_target hz)
    rwa [show q.val (⟨q.val.symm z,hU⟩ : U).val = z from q.val.right_inv hz] at hm
  have hh := hy' ⟨hw,mem_univ _⟩
  change P (((q.val.subtypeRestr (s := U) ⟨x⟩).symm z).val) at hh
  rw [show ((q.val.subtypeRestr (s := U) ⟨x⟩).symm z).val = q.val.symm z from
    q.val.subtypeRestr_symm_apply ⟨x⟩ hw] at hh
  exact hh

/-- An arbitrary family of open sets covering almost every chart point
allows almost everywhere assertions to be glued over the whole atlas. -/
theorem ae_potentialDomain_of_open_cover {ι : Type*} (U : ι → Opens X) {P : X → Prop}
    (hcover : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      ∃ i, (euclideanChart e).symm y ∈ U i)
    (h : ∀ i (x : U i), ∀ᵐ y ∂volume.restrict (potentialDomain (achart V x) ⊤),
      P ((euclideanChart (achart V x)).symm y).val)
    (e : Chart n X) :
    ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤), P ((euclideanChart e).symm y) := by
  let D := fun i ↦ (potentialDomain e (U i) : Set E)
  obtain ⟨s,hc,he⟩ := isOpen_iUnion_countable D (fun i ↦ (potentialDomain e (U i)).isOpen)
  have ha : ∀ᵐ y ∂volume.restrict (⋃ i, D i), P ((euclideanChart e).symm y) := by
    rw [← he,ae_restrict_biUnion_iff _ hc]
    exact fun i _ ↦ ae_potentialDomain_of_open _ (h i) e
  filter_upwards [hcover e,ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet,
    ae_restrict_of_ae (ae_imp_of_ae_restrict ha)] with y hy hyD hy'
  obtain ⟨i,hi⟩ := hy
  exact hy' (mem_iUnion.mpr ⟨i,hyD.1,hi⟩)

end LeanGeometry.Kahler
