module

public import LeanGeometry.Geometry.Kahler.ChartRepresentative

/-! # Almost everywhere statements on Euclidean chart domains

A countable atlas detects all exceptional sets, including those not
known to be measurable. The smooth transition maps send null sets on
the overlaps to null sets in the other charts.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

/-- Pull a predicate through the inverse coordinate map without any
measurability hypothesis on the predicate itself. -/
theorem ae_map_symm_iff_of_mem_target [MeasurableSpace X] [BorelSpace X]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    (a : OpenPartialHomeomorph X Y) (ν : Measure Y)
    (ht : ∀ᵐ z ∂ν, z ∈ a.target) (ha : AEMeasurable a.symm ν) (P : X → Prop) :
    (∀ᵐ x ∂ν.map a.symm, P x) ↔ ∀ᵐ z ∂ν, P (a.symm z) := by
  classical
  refine ⟨ae_of_ae_map ha,fun h ↦ ?_⟩
  let F := a.source.piecewise (a : X → Y) (fun _ ↦ 0)
  have hF : Measurable F :=
    a.continuousOn.measurable_piecewise continuousOn_const a.open_source.measurableSet
  have hs : ∀ᵐ x ∂ν.map a.symm, x ∈ a.source :=
    (ae_map_iff ha a.open_source.measurableSet).mpr (ht.mono fun z hz ↦ a.map_target hz)
  have hm : (ν.map a.symm).map F = ν := by
    rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable ha]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ht] with z hz
    simp only [F,Function.comp_apply,piecewise_eq_of_mem _ _ _ (a.map_target hz),
      a.right_inv hz,id_eq]
  have h' : ∀ᵐ z ∂(ν.map a.symm).map F, P (a.symm z) := hm.symm ▸ h
  filter_upwards [hs,ae_of_ae_map hF.aemeasurable h'] with x hx hx'
  simpa only [F,piecewise_eq_of_mem _ _ _ hx,a.left_inv hx] using hx'

/-- Transfer a.e. assertions on an open set from a countable atlas to
an arbitrary member of the holomorphic atlas. -/
theorem ae_potentialDomain_of_cover [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {ι : Type*} [Countable ι]
    (U : Opens X) (a : ι → Chart n X)
    (hcover : (U : Set X) ⊆ ⋃ i, (a i).val.source)
    {P : X → Prop}
    (h : ∀ i, ∀ᵐ z ∂volume.restrict (potentialDomain (a i) U),
      P ((euclideanChart (a i)).symm z))
    (e : Chart n X) :
    ∀ᵐ z ∂volume.restrict (potentialDomain e U), P ((euclideanChart e).symm z) := by
  let A := euclideanChart e
  have hi (i : ι) : ∀ᵐ z ∂volume.restrict (potentialDomain e U),
      A.symm z ∈ (a i).val.source → P (A.symm z) := by
    let C := euclideanChart (a i)
    let S := {y | y ∈ (potentialDomain (a i) U : Set E) ∧ C.symm y ∈ A.source ∧ ¬ P (C.symm y)}
    have hS : volume S = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp (ae_imp_of_ae_restrict (h i)))
      exact fun _ hy hbad ↦ hy.2.2 (hbad hy.1)
    have hd : DifferentiableOn ℝ (A ∘ C.symm) S := by
      intro y hy
      let q := euclideanModelEquiv n
      have ht := ((chart_change_contDiffAt (a i) e (z := q.symm y) hy.1.1 hy.2.1).restrict_scalars ℝ
        ).differentiableAt (by simp)
      exact (q.differentiableAt.comp y (ht.comp y q.symm.differentiableAt)).differentiableWithinAt
    have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hS
    filter_upwards [ae_restrict_mem (potentialDomain e U).isOpen.measurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hn)] with z hz hnz hx
    by_contra hbad
    have hC : A.symm z ∈ C.source := hx
    apply hnz
    refine ⟨C (A.symm z),?_,?_⟩
    · refine ⟨⟨C.map_source hC,?_⟩,?_,?_⟩
      · change C.symm (C (A.symm z)) ∈ U
        rw [C.left_inv hC]
        exact hz.2
      · rw [C.left_inv hC]
        exact A.map_target hz.1
      · rwa [C.left_inv hC]
    · rw [Function.comp_apply,C.left_inv hC,A.right_inv hz.1]
  filter_upwards [ae_restrict_mem (potentialDomain e U).isOpen.measurableSet,ae_all_iff.mpr hi]
    with z hz hz'
  obtain ⟨i,hi'⟩ := mem_iUnion.mp (hcover hz.2)
  exact hz' i hi'

end LeanGeometry.Kahler
