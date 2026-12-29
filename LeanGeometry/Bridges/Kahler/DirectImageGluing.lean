module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Gluing continuous densities on an open cover

A positive reference measure on open sets determines a continuous
nonnegative density pointwise. Consequently the local densities in
different trivializations of a family agree on overlaps.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set Function TopologicalSpace

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure]

/-- Two continuous nonnegative densities of the same measure agree pointwise
on the overlap of their domains. -/
theorem eqOn_inter_of_density {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {f g : X → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hf0 : ∀ x ∈ U, 0 ≤ f x) (hg0 : ∀ x ∈ V, 0 ≤ g x)
    (hu : ν.restrict U = (μ.restrict U).withDensity (ENNReal.ofReal ∘ f))
    (hv : ν.restrict V = (μ.restrict V).withDensity (ENNReal.ofReal ∘ g)) :
    EqOn f g (U ∩ V) := by
  have hI := hU.inter hV
  have hu' := congrArg (fun m : Measure X ↦ m.restrict (U ∩ V)) hu
  have hv' := congrArg (fun m : Measure X ↦ m.restrict (U ∩ V)) hv
  rw [Measure.restrict_restrict_of_subset inter_subset_left, restrict_withDensity hI.measurableSet,
    Measure.restrict_restrict_of_subset inter_subset_left] at hu'
  rw [Measure.restrict_restrict_of_subset inter_subset_right, restrict_withDensity hI.measurableSet,
    Measure.restrict_restrict_of_subset inter_subset_right] at hv'
  have hcf := (ENNReal.continuous_ofReal.comp_continuousOn hf).mono
    (show U ∩ V ⊆ U from inter_subset_left)
  have hcg := (ENNReal.continuous_ofReal.comp_continuousOn hg).mono
    (show U ∩ V ⊆ V from inter_subset_right)
  have he := (withDensity_eq_iff_of_sigmaFinite (hcf.aemeasurable hI.measurableSet)
    (hcg.aemeasurable hI.measurableSet)).mp (hu'.symm.trans hv')
  intro x hx
  have ht := congrArg ENNReal.toReal (Measure.eqOn_open_of_ae_eq he hI hcf hcg hx)
  simpa only [comp_apply, ENNReal.toReal_ofReal (hf0 x hx.1),
    ENNReal.toReal_ofReal (hg0 x hx.2)] using ht

/-- A family of local continuous densities for the same measure glues
over any open cover. The local equalities hold pointwise on every patch,
even when the index type is uncountable. -/
theorem exists_density_of_open_cover [SecondCountableTopology X]
    (U : ι → Set X) (D : ι → X → ℝ) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i, ContinuousOn (D i) (U i)) (hp : ∀ i, ∀ x ∈ U i, 0 ≤ D i x)
    (hμ : ∀ i, ν.restrict (U i) = (μ.restrict (U i)).withDensity (ENNReal.ofReal ∘ D i)) :
    ∃ m : X → ℝ, (∀ i, EqOn m (D i) (U i)) ∧
      ν.restrict (⋃ i, U i) = (μ.restrict (⋃ i, U i)).withDensity (ENNReal.ofReal ∘ m) := by
  have hex (x : X) : ∃ c : ℝ, ∀ i, x ∈ U i → c = D i x := by
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i,hi⟩ := hx
      exact ⟨D i x, fun j hj ↦ eqOn_inter_of_density (ho i) (ho j) (hd i) (hd j)
        (hp i) (hp j) (hμ i) (hμ j) ⟨hi,hj⟩⟩
    exact ⟨0, fun i hi ↦ (hx ⟨i,hi⟩).elim⟩
  choose m hm using hex
  refine ⟨m, fun i x hx ↦ hm x i hx, ?_⟩
  rw [← restrict_withDensity (isOpen_iUnion ho).measurableSet]
  obtain ⟨s,hs,hcover⟩ := isOpen_iUnion_countable U ho
  rw [← hcover]
  refine (Measure.restrict_biUnion_congr hs).mpr fun i _ ↦ ?_
  rw [hμ i, restrict_withDensity (ho i).measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (ho i).measurableSet] with x hx
  exact congrArg ENNReal.ofReal (hm x i hx).symm

end LeanGeometry.Kahler
