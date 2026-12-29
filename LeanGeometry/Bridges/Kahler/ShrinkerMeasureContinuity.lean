module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Continuity of a family of integrals from compactly supported chart pieces -/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

/-- A continuous finite density supported in a compact set of the product
has a continuous integral along the second coordinate. -/
theorem continuous_lintegral_compact_product {Y Z : Type*}
    [TopologicalSpace Y] [FirstCountableTopology Y] [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasureOnCompacts μ]
    (f : Y × Z → ℝ≥0∞) (hf : Continuous f) (htop : ∀ t, f t ≠ ⊤)
    (hc : HasCompactSupport f) :
    Continuous (fun y ↦ ∫⁻ z, f (y,z) ∂μ) := by
  let K := Prod.snd '' tsupport f
  have hK : IsCompact K := hc.image continuous_snd
  have hreal : Continuous (fun t ↦ (f t).toReal) := by
    exact continuous_iff_continuousAt.mpr fun x ↦
      (ENNReal.continuousAt_toReal (htop x)).comp (hf.continuousAt)
  obtain ⟨C,hC⟩ := IsCompact.bddAbove_image hc hreal.continuousOn
  have hbound (y : Y) (z : Z) :
      f (y,z) ≤ K.indicator (fun _ ↦ ENNReal.ofReal C) z := by
    by_cases ht : (y,z) ∈ tsupport f
    · rw [indicator_of_mem (show z ∈ K from ⟨(y,z),ht,rfl⟩)]
      exact (ENNReal.ofReal_toReal (htop (y,z))).symm.le.trans
        (ENNReal.ofReal_le_ofReal (hC ⟨_,ht,rfl⟩))
    · rw [image_eq_zero_of_notMem_tsupport ht]
      exact zero_le
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  apply tendsto_lintegral_filter_of_dominated_convergence'
    (K.indicator (fun _ ↦ ENNReal.ofReal C))
  · exact Eventually.of_forall fun t ↦
      (hf.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
  · exact Eventually.of_forall fun t ↦ ae_of_all μ (hbound t)
  · rw [lintegral_indicator_const hK.measurableSet]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  · exact ae_of_all μ fun z ↦ (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Compact preimages allow the continuity of weighted fiber integrals
to be checked on single charts. The fibers and their measures may vary. -/
theorem continuousAt_fiber_lintegral_of_local
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TopologicalSpace Y]
    {F : Y → Type*} [∀ y, MeasurableSpace (F y)] (μ : ∀ y, Measure (F y))
    (q : X → Y) (j : ∀ y, F y → X) (hj : ∀ y x, q (j y x) = y)
    (hm : ∀ y, @Measurable (F y) X _ (borel X) (j y))
    (f : X → ℝ≥0∞) (hf : @Measurable X ℝ≥0∞ (borel X) _ f)
    {y : Y} (hproper : ∃ K ∈ 𝓝 y, IsCompact (q ⁻¹' K))
    (hlocal : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ φ : X → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Continuous (fun t ↦ ∫⁻ a, f (j t a) * ENNReal.ofReal (φ (j t a)) ∂μ t)) :
    ContinuousAt (fun t ↦ ∫⁻ a, f (j t a) ∂μ t) y := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨K,hK,hcompact⟩ := hproper
  choose U ho hmU hl using hlocal
  obtain ⟨s,hs⟩ := hcompact.elim_finite_subcover U ho
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hmU x⟩)
  have hcover : q ⁻¹' K ⊆ ⋃ i : s, U i.val := by rwa [iUnion_subtype]
  obtain ⟨ρ,hρ,hc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    hcompact (fun i : s ↦ U i.val) (fun i ↦ ho _) (locallyFinite_of_finite _) hcover
  let G := fun (i : s) (t : Y) (a : F t) ↦ f (j t a) * ENNReal.ofReal (ρ i (j t a))
  have hcont : Continuous (fun t ↦ ∑ i : s, ∫⁻ a, G i t a ∂μ t) :=
    continuous_finsetSum _ fun i _ ↦ hl _ (ρ i) (ρ i).continuous (hc i) (hρ i)
  refine hcont.continuousAt.congr ?_
  filter_upwards [hK] with t ht
  have hmeas (i : s) : Measurable (G i t) :=
    (hf.comp (hm t)).mul (((ρ i).continuous.measurable.comp (hm t)).ennreal_ofReal)
  rw [← lintegral_finsetSum Finset.univ (fun i _ ↦ hmeas i)]
  apply lintegral_congr
  intro a
  have ha : j t a ∈ q ⁻¹' K := by rwa [mem_preimage, hj]
  have hsum := ρ.sum_eq_one ha
  rw [finsum_eq_sum_of_fintype] at hsum
  dsimp only [G]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ρ.nonneg i _),
    hsum, ENNReal.ofReal_one, mul_one]

end LeanGeometry.Kahler
