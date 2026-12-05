module

public import LeanGeometry.Ilmanen1995.MaterialPhasePolygonAnnulus
public import LeanGeometry.Ilmanen1995.PeriodicCollarSubdivision

/-! # Closed strips of the actual material annulus -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "J" => Icc (0 : ℝ) 1

/-- Restrict the actual annulus to a set of boundary phases, retaining
its full height and the labelled zero-depth visits. -/
@[expose] public def materialAnnulusOver {X : Type*} (A : S¹ × I → X) (K : Set S¹) : Set X :=
  A '' (K ×ˢ (univ : Set I))

/-- Distinct panel strips can meet only over common phases in the actual
embedded annulus, including their distinct labelled zero-depth visits. -/
public theorem materialAnnulusOver_inter {X : Type*} {A : S¹ × I → X} (hA : Injective A)
    (K L : Set S¹) : materialAnnulusOver A K ∩ materialAnnulusOver A L =
      materialAnnulusOver A (K ∩ L) := by
  ext z
  constructor
  · rintro ⟨⟨⟨t,u⟩,ht,rfl⟩,⟨⟨s,v⟩,hs,he⟩⟩
    have heq := hA he
    cases heq
    exact ⟨(t,u),⟨⟨ht.1,hs.1⟩,mem_univ _⟩,rfl⟩
  · rintro ⟨⟨t,u⟩,ht,rfl⟩
    exact ⟨⟨(t,u),⟨ht.1.1,mem_univ _⟩,rfl⟩,⟨(t,u),⟨ht.1.2,mem_univ _⟩,rfl⟩⟩

/-- A subdivision covering the circle covers the whole actual material
annulus, with its zero-depth labelled boundary still present. -/
public theorem iUnion_materialAnnulusOver {X ι : Type*} (A : S¹ × I → X)
    (K : ι → Set S¹) (hK : (⋃ i, K i) = univ) :
    (⋃ i, materialAnnulusOver A (K i)) = range A := by
  apply Subset.antisymm
  · rintro z hz
    obtain ⟨i,⟨u,_,rfl⟩⟩ := mem_iUnion.mp hz
    exact mem_range_self u
  · rintro _ ⟨⟨t,u⟩,rfl⟩
    have ht : t ∈ ⋃ i, K i := hK ▸ mem_univ t
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨i,⟨(t,u),⟨hi,mem_univ _⟩,rfl⟩⟩

/-- In the actual cut-open face, intersecting a restricted panel with the
polygonal core gives exactly the inner edge over the same circle phases. -/
public theorem core_inter_materialAnnulusOver {X : Type*}
    {A : S¹ × I → X} (hA : Injective A) {Core : Set X}
    (hMeet : Core ∩ range A = range (fun t : S¹ ↦ A (t,1))) (K : Set S¹) :
    Core ∩ materialAnnulusOver A K = (fun t : S¹ ↦ A (t,1)) '' K := by
  apply Subset.antisymm
  · rintro _ ⟨hc,⟨⟨t,u⟩,ht,rfl⟩⟩
    have hz : A (t,u) ∈ range (fun t : S¹ ↦ A (t,1)) :=
      hMeet ▸ ⟨hc,mem_range_self (t,u)⟩
    obtain ⟨s,he⟩ := hz
    have h := hA he
    cases h
    exact ⟨t,ht.1,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    have hz : A (t,1) ∈ Core ∩ range A := hMeet.symm ▸ mem_range_self t
    exact ⟨hz.1,⟨(t,1),⟨ht,mem_univ _⟩,rfl⟩⟩

/-- The zero section of a panel is its actual boundary visits, rather
than their possibly noninjective physical projection. -/
public theorem zeroSection_inter_materialAnnulusOver {X : Type*}
    {A : S¹ × I → X} (hA : Injective A) (K : Set S¹) :
    range (fun t : S¹ ↦ A (t,0)) ∩ materialAnnulusOver A K =
      (fun t : S¹ ↦ A (t,0)) '' K := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t,rfl⟩,⟨⟨s,u⟩,hs,he⟩⟩
    have h := hA he
    cases h
    exact ⟨t,hs.1,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨mem_range_self t,⟨(t,0),⟨ht,mem_univ _⟩,rfl⟩⟩

local notation "π" => ((↑) : ℝ → S¹)

/-- Closed phase intervals in traversal order give exact shared material
vertical edges over their common endpoint labels. The statement includes
the usual seam between representatives zero and one. -/
public theorem materialAnnulusOver_orderedArcs_inter {X : Type*} {A : S¹ × I → X}
    (hA : Injective A) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) (hOrder : b ≤ c ∨ d ≤ a) :
    materialAnnulusOver A (π '' Icc a b) ∩ materialAnnulusOver A (π '' Icc c d) =
      materialAnnulusOver A (({(a : S¹),(b : S¹)} : Set S¹) ∩ {(c : S¹),(d : S¹)}) := by
  rw [materialAnnulusOver_inter hA,unitPeriodic_closedArcs_inter_eq_common_endpoints ha hb hc hd hab hcd hOrder]

/-- An actual closed subdivision of one turn covers the material annulus,
including the boundary and its polygon junction. -/
public theorem iUnion_materialAnnulusOver_periodicArcs {X ι : Type*}
    (A : S¹ × I → X) (l r : ι → ℝ) (hCover : J ⊆ ⋃ i, Icc (l i) (r i)) :
    (⋃ i, materialAnnulusOver A (π '' Icc (l i) (r i))) = range A := by
  apply iUnion_materialAnnulusOver
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hπ : π '' J = univ := by
    simpa only [zero_add] using (AddCircle.coe_image_Icc_eq (a := (0 : ℝ)) (p := (1 : ℝ)))
  rw [← image_iUnion]
  exact eq_univ_of_univ_subset (hπ ▸ image_mono hCover)

end LeanGeometry.Ilmanen1995
