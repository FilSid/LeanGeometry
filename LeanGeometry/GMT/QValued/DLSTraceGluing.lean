module

public import LeanGeometry.GMT.QValued.DLSBoundaryDirichlet
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Gluing local boundary values in mean

The frontier of a bounded Euclidean domain is compact. Combining local
traces on a finite cover gives a global Lᵖ boundary value. On overlaps
the piecewise choice retains the mean convergence from the selected patch.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set
open scoped Topology ENNReal

/-- Local existence on a neighborhood of each boundary point suffices
for the scalar trace existence required in DLS Theorem 0.8. -/
theorem dls_glue_mean_traces {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens (Source m)}
    (hb : Bornology.IsBounded (Ω : Set (Source m))) (w : W1p volume Ω p)
    (hloc : ∀ y ∈ frontier (Ω : Set (Source m)), ∃ (s : Set (Source m)) (a : Source m → ℝ),
      IsOpen s ∧ y ∈ s ∧ MemLp a p ((dlsBoundaryMeasure Ω).restrict s) ∧
        HasMeanTrace Ω ((dlsBoundaryMeasure Ω).restrict s) (W1p.valueL w) a) :
    ∃ a : Source m → ℝ, MemLp a p (dlsBoundaryMeasure Ω) ∧
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a := by
  classical
  let ν := dlsBoundaryMeasure Ω
  let P (t : Set (Source m)) := ∃ (s : Set (Source m)) (a : Source m → ℝ),
    IsOpen s ∧ t ⊆ s ∧ MemLp a p (ν.restrict s) ∧ HasMeanTrace Ω (ν.restrict s) (W1p.valueL w) a
  have he : P ∅ := by
    refine ⟨∅,0,isOpen_empty,Subset.rfl,MemLp.zero ..,?_⟩
    simp [HasMeanTrace]
  have hm : ∀ ⦃s t⦄, s ⊆ t → P t → P s := by
    rintro s t h ⟨u,a,hu,htu,ha,htra⟩
    exact ⟨u,a,hu,h.trans htu,ha,htra⟩
  have hu : ∀ ⦃s t⦄, P s → P t → P (s ∪ t) := by
    rintro s t ⟨u,a,hu,hs,ha,htra⟩ ⟨v,b,hv,ht,hb',htrb⟩
    refine ⟨u ∪ v,u.piecewise a b,hu.union hv,union_subset_union hs ht,?_,?_⟩
    · apply MemLp.piecewise hu.measurableSet.nullMeasurableSet
      · exact ha.mono_measure (Measure.restrict_mono (Subset.refl u) Measure.restrict_le_self)
      · rw [Measure.restrict_restrict hu.measurableSet.compl]
        exact hb'.mono_measure (Measure.restrict_mono
          (show uᶜ ∩ (u ∪ v) ⊆ v by intro x hx; exact hx.2.resolve_left hx.1) le_rfl)
    · unfold HasMeanTrace at *
      rw [ae_restrict_iff' hu.measurableSet] at htra
      rw [ae_restrict_iff' hv.measurableSet] at htrb
      rw [ae_restrict_iff' (hu.union hv).measurableSet]
      filter_upwards [htra,htrb] with y hay hby hy
      by_cases hyu : y ∈ u
      · simpa only [piecewise_eq_of_mem u a b hyu] using hay hyu
      · simpa only [piecewise_eq_of_notMem u a b hyu] using hby (hy.resolve_left hyu)
  have hn : ∀ y ∈ frontier (Ω : Set (Source m)),
      ∃ t ∈ 𝓝[frontier (Ω : Set (Source m))] y, P t := by
    intro y hy
    obtain ⟨s,a,hs,hys,ha,htra⟩ := hloc y hy
    exact ⟨s,mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hys),s,a,hs,Subset.rfl,ha,htra⟩
  have hk : IsCompact (frontier (Ω : Set (Source m))) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s,a,_,hs,ha,htra⟩ := hk.induction_on (p := P) he hm hu hn
  have hsν : ν.restrict s = ν := Measure.restrict_eq_self_of_ae_mem
    ((dls_ae_frontier Ω).mono fun _ hy => hs hy)
  rw [hsν] at ha htra
  exact ⟨a,ha,htra⟩

end LeanGeometry.QValued
