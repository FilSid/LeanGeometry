module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import LeanGeometry.Geometry.Complex.ReflectionInvariant
import Mathlib.Topology.Compactness.Lindelof

/-! # Measurable representatives along a reflecting hyperplane -/

public section
namespace LeanGeometry

open Set MeasureTheory TopologicalSpace Function

/-- Select representatives using open subsets of the target. Each source
sheet need only cover the points of its target patch that occur in the union
of the sheets. No measurable structure on the target is needed. -/
private theorem exists_measurable_pieces_injOn_of_open_cover
    {X Q I : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Q]
    (p : X → Q) (U : I → Set X) (V : I → Set Q)
    (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i))
    (hc : ∀ i, ContinuousOn p (U i)) (hi : ∀ i, InjOn p (U i))
    (hm : ∀ i, MapsTo p (U i) (V i))
    (hs : ∀ i x, x ∈ ⋃ j, U j → p x ∈ V i → ∃ y ∈ U i, p y = p x) :
    ∃ T : ℕ → Set X, (∀ n, MeasurableSet (T n)) ∧ Pairwise (Disjoint on T) ∧
      (∀ n, (T n).Nonempty → ∃ i, ∀ x ∈ T n, x ∈ U i) ∧ InjOn p (⋃ n, T n) ∧
      ∀ x ∈ ⋃ i, U i, ∃ y ∈ ⋃ n, T n, p y = p x := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    refine ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ _ _ ↦ disjoint_empty _, ?_, ?_, ?_⟩
    · simp
    · simpa only [iUnion_empty] using injOn_empty p
    · simp
  | inr h =>
    obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, U i)).indexed_countable_subcover
      U hu Subset.rfl
    let W := fun n ↦ V (a n)
    let T := fun n ↦ U (a n) ∩ p ⁻¹' disjointed W n
    refine ⟨T, ?_, ?_, fun n _ ↦ ⟨a n, fun _ hx ↦ hx.1⟩, ?_, ?_⟩
    · intro n
      unfold T
      have he : disjointed W n = W n \ ⋃ j < n, W j := by
        simp only [disjointed_eq_inter_compl, Set.sdiff_eq, compl_iUnion]
      rw [he, preimage_sdiff, inter_sdiff_distrib_left]
      have ho {t : Set Q} (ht : IsOpen t) := (hc (a n)).isOpen_inter_preimage (hu (a n)) ht
      exact (ho (hv (a n))).measurableSet.diff
        (ho (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hv (a j))).measurableSet
    · exact fun _ _ hne ↦ ((disjoint_disjointed W hne).preimage p).mono
        inter_subset_right inter_subset_right
    · intro x hx y hy he
      obtain ⟨i, hxi, hxw⟩ := mem_iUnion.mp hx
      obtain ⟨j, hyj, hyw⟩ := mem_iUnion.mp hy
      have hij : i = j := by
        by_contra hne
        exact disjoint_left.mp (disjoint_disjointed W hne) hxw (he.symm ▸ hyw)
      subst j
      exact hi (a i) hxi hyj he
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp (ha hx)
      have hw : p x ∈ ⋃ n, disjointed W n := by
        rw [iUnion_disjointed]
        exact mem_iUnion.mpr ⟨j, hm (a j) hj⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      obtain ⟨y, hy, he⟩ := hs (a i) x hx (disjointed_subset W i hi)
      exact ⟨y, mem_iUnion.mpr ⟨i, hy, show p y ∈ disjointed W i from he.symm ▸ hi⟩, he⟩

end LeanGeometry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    (D : Submodule ℂ (Fin (m + 1) → ℂ)) (B : D ≃L[ℂ] (Fin m → ℂ))

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

/-- Select disjoint measurable pieces in tangential coordinates, each in one power
chart. Their union represents every orbit seen in any such chart exactly once
and almost every orbit on the reflecting hyperplane. -/
theorem exists_branch_pieces
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    let π := fun p : V ↦ C.proj (B.symm p : E)
    ∃ T : ℕ → Set V, (∀ i, MeasurableSet (T i)) ∧ Pairwise (Disjoint on T) ∧
      (⋃ i, T i) ⊆ {p | (B.symm p : E) ∈ C.U} ∧ InjOn π (⋃ i, T i) ∧
      (∀ᵐ p : V, (B.symm p : E) ∈ C.U → ∃ y ∈ ⋃ i, T i, π y = π p) ∧
      (∀ (P : C.BranchPowerChart D) (p : V), (B.symm p : E) ∈ P.U →
        ∃ y ∈ ⋃ i, T i, π y = π p) ∧
      ∀ i, (T i).Nonempty → ∃ P : C.BranchPowerChart D, ∀ p ∈ T i, (B.symm p : E) ∈ P.U := by
  let := C.finite
  intro π
  let L := fun p : V ↦ (B.symm p : E)
  let U := fun P : C.BranchPowerChart D ↦ L ⁻¹' P.U
  let W := fun P : C.BranchPowerChart D ↦ C.proj '' P.U
  have hL : Continuous L := continuous_subtype_val.comp B.symm.continuous
  have hc (P : C.BranchPowerChart D) : ContinuousOn π (U P) :=
    C.continuousOn_proj.comp hL.continuousOn (fun _ h ↦ P.subset h)
  have hi (P : C.BranchPowerChart D) : InjOn π (U P) := by
    intro p hp q hq he
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact
      (show C.proj (L p) = C.proj (L q) from he))
    obtain ⟨a, -, ha⟩ := (C.smul_eq_iff (L q) (P.subset hq) (L p) (P.subset hp) g).mp hg
    have hf := P.isolated a (L q) hq (by rw [ha]; exact hp)
    have heq : C.ρ a (L q) = L q := (mem_linearFixingSubgroup C.ρ).mp hf (B.symm q).property
    exact B.symm.injective (Subtype.ext (ha.symm.trans heq))
  have hs (P : C.BranchPowerChart D) (p : V) (hp : p ∈ ⋃ j, U j) (he : π p ∈ W P) :
      ∃ q ∈ U P, π q = π p := by
    obtain ⟨J, hj⟩ := mem_iUnion.mp hp
    obtain ⟨z, hz, heq⟩ := he
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact
      (show C.proj z = C.proj (L p) from heq))
    obtain ⟨a, -, ha⟩ := (C.smul_eq_iff (L p) (J.subset hj) z (P.subset hz) g).mp hg
    have hd : z ∈ D := ha ▸ mapsTo_of_mem_reflectingHyperplanes hD a (B.symm p).property
    refine ⟨B ⟨z, hd⟩, ?_, ?_⟩
    · change (B.symm (B ⟨z, hd⟩) : E) ∈ P.U
      rwa [B.symm_apply_apply]
    · change C.proj (B.symm (B ⟨z, hd⟩) : E) = π p
      rwa [B.symm_apply_apply]
  obtain ⟨T, hm, hd, ht, hinj, hcov⟩ := exists_measurable_pieces_injOn_of_open_cover π U W
    (fun P ↦ P.isOpen_U.preimage hL) (fun P ↦ P.isOpen_image) hc hi
    (fun _ _ h ↦ mem_image_of_mem C.proj h) hs
  refine ⟨T, hm, hd, ?_, hinj, ?_, fun P p hp ↦ hcov p (mem_iUnion.mpr ⟨P, hp⟩), ht⟩
  · refine iUnion_subset fun i p hp ↦ ?_
    obtain ⟨P, hP⟩ := ht i ⟨p, hp⟩
    exact P.subset (hP p hp)
  let μ : Measure D := (MeasureTheory.volume : Measure V).map B.symm
  let : μ.IsAddHaarMeasure := B.symm.isAddHaarMeasure_map MeasureTheory.volume
  have h := ae_of_ae_map B.symm.continuous.measurable.aemeasurable
    (C.ae_exists_branchPowerChart D μ hD)
  filter_upwards [h] with p hp hu
  obtain ⟨P, hP, -⟩ := (hp hu).2.2 univ univ_mem
  exact hcov p (mem_iUnion.mpr ⟨P, hP⟩)

/-- Choose a measurable subset of the tangent coordinates meeting almost
every orbit on the hyperplane exactly once. Every representative lies in
a power chart, including when the hyperplane has dimension zero. -/
theorem exists_measurableSet_injOn_branch_proj
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    let π := fun p : V ↦ C.proj (B.symm p : E)
    ∃ S : Set V, MeasurableSet S ∧ S ⊆ {p | (B.symm p : E) ∈ C.U} ∧ InjOn π S ∧
      (∀ᵐ p : V, (B.symm p : E) ∈ C.U → ∃ y ∈ S, π y = π p) ∧
      ∀ p ∈ S, ∃ P : C.BranchPowerChart D, (B.symm p : E) ∈ P.U := by
  intro π
  obtain ⟨T, hm, -, hs, hi, hc, -, ht⟩ := C.exists_branch_pieces D B hD
  refine ⟨⋃ i, T i, MeasurableSet.iUnion hm, hs, hi, hc, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨P, hP⟩ := ht i ⟨p, hi⟩
  exact ⟨P, hP p hi⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
