module

public import LeanGeometry.Ilmanen1995.RegularBallCoordinateCirclePeriods
public import LeanGeometry.Ilmanen1995.MixedPeriodicFaceWalks
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Component-indexed original graphs of a regular material ball

A sphere component has its own carrier; all such carriers have the same
sphere score. Distinct coordinate disks have distinct scores. Separation
of carriers, rather than injectivity of their score labels, permits the
periodic graph and its marks to retain each actual component.
-/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology

/-- Every value of a real-periodic curve is attained during one half-open
period. The positive real period has a representative in that interval. -/
public theorem periodic_image_Ioc_eq_range {X : Type*} {β : ℝ → X} {T : ℝ}
    (hT : 0 < T) (hβ : Periodic β T) :
    β '' Ioc (0 : ℝ) T = range β := by
  let : Fact (0 < T) := ⟨hT⟩
  refine image_subset_range _ _ |>.antisymm ?_
  rintro _ ⟨t, rfl⟩
  have hSurj : ((↑) : ℝ → AddCircle T) '' Ioc (0 : ℝ) T = univ := by
    simpa only [zero_add] using AddCircle.coe_image_Ioc_eq T (0 : ℝ)
  have ht : (t : AddCircle T) ∈ ((↑) : ℝ → AddCircle T) '' Ioc (0 : ℝ) T :=
    hSurj.symm ▸ mem_univ _
  obtain ⟨s, hs, hEq⟩ := ht
  exact ⟨s, hs, congrArg hβ.lift hEq⟩

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ProperImmersedSurfaceSlice M E}
  {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

/-- Every sphere component has the sphere score, while each coordinate
circle has the score of its original disk. -/
@[expose] public def componentCarrierOwner {κ : Type*} (N : ℕ) : κ ⊕ Fin N → Option (Fin N) :=
  Sum.elim (fun _ ↦ none) some

/-- A score is the union of its carriers. This includes the sphere score,
regardless of the number of material sphere components. -/
public theorem componentCarrierOwner_union_eq_score_zero
    {κ : Type*} (B₀ : κ → Set M) (hr : 0 ≤ r)
    (hCover : (⋃ k, B₀ k) = S.position ⁻¹' Metric.sphere y r) (j : Option (Fin D.n)) :
    let B : κ ⊕ Fin D.n → Set M := Sum.elim B₀ (fun i ↦ {x | D.score (some i) x = 0})
    (⋃ k : {k : κ ⊕ Fin D.n // componentCarrierOwner D.n k = j}, B k.val) =
      {x | D.score j x = 0} := by
  intro B
  have hSphere : ∀ x, D.score none x = 0 ↔ x ∈ S.position ⁻¹' Metric.sphere y r := by
    intro x
    change D.score none x = 0 ↔ S.position x ∈ Metric.sphere y r
    rw [D.boundary_score, sub_eq_zero, Metric.mem_sphere, dist_eq_norm, sq_eq_sq₀ (norm_nonneg _) hr]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨k, hk⟩, hxk⟩ := mem_iUnion.mp hx
    cases k with
    | inl k =>
      have hj : none = j := hk
      subst j
      exact (hSphere x).mpr (hCover ▸ mem_iUnion.mpr ⟨k, hxk⟩)
    | inr i =>
      have hj : some i = j := hk
      exact hj ▸ hxk
  · intro hx
    cases j with
    | none =>
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hCover.symm ▸ (hSphere x).mp hx)
      exact mem_iUnion.mpr ⟨⟨Sum.inl k, rfl⟩, hk⟩
    | some i => exact mem_iUnion.mpr ⟨⟨Sum.inr i, rfl⟩, hx⟩

/-- The actual disjoint spherical periods and the chart-circle periods form
a common periodic graph. Every material intersection of distinct carriers
is marked on both carriers, along with all supplied marks. -/
public theorem exists_componentCarrierPeriodicSubdivision [T2Space M]
    {κ : Type*} [Finite κ] (hr : 0 ≤ r)
    (β : κ → ℝ → M) (T : κ → ℝ) (hT : ∀ k, 0 < T k)
    (hβ : ∀ k, Continuous (β k)) (hPeriod : ∀ k, Periodic (β k) (T k))
    (hInjective : ∀ k, InjOn (β k) (Ioc 0 (T k)))
    (hDisjoint : Pairwise (Disjoint on fun k ↦ β k '' Ioc 0 (T k)))
    (hSphere : (⋃ k, β k '' Ioc 0 (T k)) = S.position ⁻¹' Metric.sphere y r)
    {P : Set M} (hP : P.Finite) :
    let B : κ ⊕ Fin D.n → Set M :=
      Sum.elim (fun k ↦ β k '' Ioc 0 (T k)) (fun i ↦ {x | D.score (some i) x = 0})
    let γ : κ ⊕ Fin D.n → ℝ → M := Sum.elim β D.coordinateCirclePeriod
    let b : κ ⊕ Fin D.n → ℝ := Sum.elim T (fun _ ↦ 1)
    ∃ (n : κ ⊕ Fin D.n → ℕ) (p : ∀ k, Fin (n k + 1) → ℝ),
      MaterialPeriodicSubdivision γ (fun _ ↦ 0) b B n p ∧
      (⋃ k, B k) = D.graph ∧
      (∀ k, P ∩ B k ⊆ range (γ k ∘ p k)) ∧
      ∀ k l, k ≠ l → B k ∩ B l ⊆ range (γ k ∘ p k) := by
  intro B γ b
  let owner : κ ⊕ Fin D.n → Option (Fin D.n) := componentCarrierOwner D.n
  have hUnion (j : Option (Fin D.n)) :
      (⋃ k : {k // owner k = j}, B k.val) = {x | D.score j x = 0} :=
    D.componentCarrierOwner_union_eq_score_zero (fun k ↦ β k '' Ioc 0 (T k)) hr hSphere j
  have hOwn (k : κ ⊕ Fin D.n) : B k ⊆ {x | D.score (owner k) x = 0} := by
    rw [← hUnion (owner k)]
    exact subset_iUnion (fun l : {l // owner l = owner k} ↦ B l.val) ⟨k, rfl⟩
  have hGraph : (⋃ k, B k) = D.graph := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨owner k, hOwn k hk⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp ((hUnion j).symm ▸ hj)
      exact mem_iUnion.mpr ⟨k.val, hk⟩
  have hFin (k l : κ ⊕ Fin D.n) (hkl : k ≠ l) : (B k ∩ B l).Finite := by
    rcases k with a | i <;> rcases l with b | j
    · exact (hDisjoint (fun h ↦ hkl (congrArg Sum.inl h))).inter_eq |> fun h ↦ h.symm ▸ finite_empty
    · exact (D.finite_score_zero_inter none (some j) (by simp)).subset
        (inter_subset_inter (hOwn (Sum.inl a)) (hOwn (Sum.inr j)))
    · exact (D.finite_score_zero_inter (some i) none (by simp)).subset
        (inter_subset_inter (hOwn (Sum.inr i)) (hOwn (Sum.inl b)))
    · exact (D.finite_score_zero_inter (some i) (some j) (fun h ↦ hkl (congrArg Sum.inr (Option.some.inj h)))).subset
        (inter_subset_inter (hOwn (Sum.inr i)) (hOwn (Sum.inr j)))
  have hAll (k : κ ⊕ Fin D.n) :
      0 < b k ∧ Continuous (γ k) ∧ Periodic (γ k) (b k) ∧
        InjOn (γ k) (Ioc 0 (b k)) ∧ B k = γ k '' Ioc 0 (b k) := by
    cases k with
    | inl k => exact ⟨hT k, hβ k, hPeriod k, hInjective k, rfl⟩
    | inr i =>
      obtain ⟨hC, hP, hI, hB⟩ := D.coordinateCirclePeriod_properties i
      exact ⟨zero_lt_one, hC, hP, hI, hB.symm⟩
  let C := ⋃ k : κ ⊕ Fin D.n, ⋃ l : {l // l ≠ k}, B k ∩ B l.val
  have hC : C.Finite := Set.finite_iUnion fun k ↦ Set.finite_iUnion fun l ↦ hFin k l.val l.property.symm
  obtain ⟨n, p, graph, hMark⟩ := exists_materialPeriodicSubdivision γ (fun _ ↦ 0) b
    (fun k ↦ (hAll k).1) (fun k ↦ (hAll k).2.1) (fun k ↦ (hAll k).2.2.2.1)
    (fun k ↦ (hAll k).2.2.1.eq) B (fun k ↦ (hAll k).2.2.2.2) hFin (hP.union hC)
  refine ⟨n, p, graph, hGraph, fun k x hx ↦ hMark k ⟨Or.inl hx.1, hx.2⟩, ?_⟩
  intro k l hkl x hx
  exact hMark k ⟨Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hx⟩⟩), hx.1⟩

/-- The material sphere periods may be supplied by their full component
ranges. The same ranges are used as the carriers of the resulting graph. -/
public theorem exists_componentCarrierPeriodicSubdivision_of_range [T2Space M]
    {κ : Type*} [Finite κ] (hr : 0 ≤ r)
    (β : κ → ℝ → M) (T : κ → ℝ) (hT : ∀ k, 0 < T k)
    (hβ : ∀ k, Continuous (β k)) (hPeriod : ∀ k, Periodic (β k) (T k))
    (hInjective : ∀ k, InjOn (β k) (Ioc 0 (T k)))
    (hDisjoint : Pairwise (Disjoint on fun k ↦ range (β k)))
    (hSphere : (⋃ k, range (β k)) = S.position ⁻¹' Metric.sphere y r)
    {P : Set M} (hP : P.Finite) :
    let B : κ ⊕ Fin D.n → Set M :=
      Sum.elim (fun k ↦ range (β k)) (fun i ↦ {x | D.score (some i) x = 0})
    let γ : κ ⊕ Fin D.n → ℝ → M := Sum.elim β D.coordinateCirclePeriod
    let b : κ ⊕ Fin D.n → ℝ := Sum.elim T (fun _ ↦ 1)
    ∃ (n : κ ⊕ Fin D.n → ℕ) (p : ∀ k, Fin (n k + 1) → ℝ),
      MaterialPeriodicSubdivision γ (fun _ ↦ 0) b B n p ∧
      (⋃ k, B k) = D.graph ∧
      (∀ k, P ∩ B k ⊆ range (γ k ∘ p k)) ∧
      ∀ k l, k ≠ l → B k ∩ B l ⊆ range (γ k ∘ p k) := by
  have hImage (k : κ) := periodic_image_Ioc_eq_range (hT k) (hPeriod k)
  have hD : Pairwise (Disjoint on fun k ↦ β k '' Ioc 0 (T k)) := by
    simpa only [hImage] using hDisjoint
  have hSphere' : (⋃ k, β k '' Ioc 0 (T k)) = S.position ⁻¹' Metric.sphere y r := by
    simpa only [hImage] using hSphere
  simpa only [hImage] using
    D.exists_componentCarrierPeriodicSubdivision hr β T hT hβ hPeriod hInjective hD hSphere' hP

/-- The sole active score on an open graph edge is the score of its
carrier, even when multiple carriers have the same owner score. -/
public theorem active_score_on_componentCarrier_openEdge
    {κ : Type*} {γ : κ → ℝ → M} {a b : κ → ℝ} {B : κ → Set M} {n : κ → ℕ}
    {p : ∀ k, Fin (n k + 1) → ℝ} (graph : MaterialPeriodicSubdivision γ a b B n p)
    (owner : κ → Option (Fin D.n))
    (hScore : ∀ j, (⋃ k : {k // owner k = j}, B k.val) = {x | D.score j x = 0})
    (d : Σ k, Fin (n k)) {x : M} (hx : x ∈ periodicGraphOpenEdge γ p d) :
    D.score (owner d.1) x = 0 ∧ ∀ j, j ≠ owner d.1 → D.score j x ≠ 0 := by
  have hxB : x ∈ B d.1 := graph.cover d.1 ▸
    mem_iUnion.mpr ⟨d.2, image_mono Ioo_subset_Icc_self hx⟩
  constructor
  · change x ∈ {z | D.score (owner d.1) z = 0}
    rw [← hScore]
    exact mem_iUnion.mpr ⟨⟨d.1, rfl⟩, hxB⟩
  · intro j hj hz
    have hs : x ∈ {z | D.score j z = 0} := hz
    rw [← hScore] at hs
    obtain ⟨k, hk⟩ := mem_iUnion.mp hs
    have hk' : k.val ≠ d.1 := fun h ↦ hj (k.property.symm.trans (congrArg owner h))
    exact disjoint_left.mp (materialPeriodicSubdivision_openEdge_owner graph d k.val hk') hx hk

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
