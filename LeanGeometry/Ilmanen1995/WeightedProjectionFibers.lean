module

public import LeanGeometry.Ilmanen1995.MaterialProjectionAreaBudget
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # From projected counts to weighted material sums -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology

private theorem tsum_fiber_indicator_const {X Y : Type*} (p : X → Y) (K A : Set X) (c : ℝ≥0∞) (y : Y) :
    (∑' x : {x ∈ K | p x = y}, A.indicator (fun _ ↦ c) x.val) =
      (ENat.card ↥{x ∈ A ∩ K | p x = y} : ℝ≥0∞) * c := by
  have h : {x ∈ K | p x = y} ∩ A = {x ∈ A ∩ K | p x = y} := by
    ext
    simp only [mem_ofPred, mem_inter_iff]
    tauto
  rw [tsum_subtype,indicator_indicator,h,← tsum_subtype]
  exact ENNReal.tsum_const c

/-- A bound for unweighted material counts on all measurable subsets
also controls the sum of any nonnegative Borel weights over a fiber.
The estimate includes extended fiber cardinalities. -/
public theorem lintegral_weighted_fiber_le_of_card {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (p : X → Y) {K : Set X} (hK : MeasurableSet K)
    (h : ∀ A : Set X, MeasurableSet A → A ⊆ K →
      AEMeasurable (fun y ↦ (ENat.card ↥{x ∈ A | p x = y} : ℝ≥0∞)) ν ∧
        (∫⁻ y, (ENat.card ↥{x ∈ A | p x = y} : ℝ≥0∞) ∂ν) ≤ μ A)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun y ↦ ∑' x : {x ∈ K | p x = y}, g x.val) ν ∧
      (∫⁻ y, ∑' x : {x ∈ K | p x = y}, g x.val ∂ν) ≤ ∫⁻ x in K, g x ∂μ := by
  refine Measurable.ennreal_induction ?_ ?_ ?_ hg
  · intro c A hA
    obtain ⟨hm,hi⟩ := h (A ∩ K) (hA.inter hK) inter_subset_right
    simp_rw [tsum_fiber_indicator_const]
    refine ⟨hm.mul_const c,?_⟩
    rw [lintegral_mul_const'' c hm,lintegral_indicator_const hA,Measure.restrict_apply hA,mul_comm c]
    exact mul_le_mul_left hi _
  · intro g u _ hg _ ihg ihu
    simp only [Pi.add_apply,tsum_add]
    refine ⟨ihg.1.add ihu.1,?_⟩
    rw [lintegral_add_left' ihg.1,lintegral_add_left hg]
    exact add_le_add ihg.2 ihu.2
  · intro f hf hmono ih
    let F (n : ℕ) (y : Y) := ∑' x : {x ∈ K | p x = y}, f n x.val
    have he (y : Y) : (∑' x : {x ∈ K | p x = y}, ⨆ n, f n x.val) = ⨆ n, F n y := by
      simp only [F,tsum_eq_iSup_sum]
      simp_rw [ENNReal.finsetSum_iSup (f := fun x : {x ∈ K | p x = y} ↦ fun n ↦ f n x.val)
        (fun i j ↦ ⟨max i j, fun x ↦ ⟨hmono (le_max_left i j) _,hmono (le_max_right i j) _⟩⟩)]
      exact iSup_comm
    have hm (n : ℕ) : AEMeasurable (F n) ν := (ih n).1
    have hmn (y : Y) : Monotone (fun n ↦ F n y) :=
      fun _ _ h ↦ tsum_le_tsum fun _ ↦ hmono h _
    simp_rw [he]
    refine ⟨AEMeasurable.iSup hm,?_⟩
    rw [lintegral_iSup' hm (ae_of_all _ hmn),lintegral_iSup hf hmono]
    exact iSup_mono fun n ↦ (ih n).2

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a material set, summing a nonnegative weight over the actual
projected fibers costs at most its integral against Gram area. -/
public theorem lintegral_weighted_projected_fiber_le_area
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {K : Set M} (hK : MeasurableSet K) {g : M → ℝ≥0∞} (hg : Measurable g) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    (∫⁻ y, ∑' x : {x ∈ K | p x = y}, g x.val) ≤ ∫⁻ x in K, g x ∂S.area :=
  (lintegral_weighted_fiber_le_of_card _ hK
    (fun _ hA _ ↦ S.lintegral_projected_fiber_card_le_area P e hA) hg).2

/-- Area bound for an arbitrary measurable subset of a material
projection, including points with infinite fibers. -/
public theorem volume_le_area_of_subset_projection
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {K : Set M} (hK : MeasurableSet K) {B : Set ℂ} (hB : MeasurableSet B)
    (h : B ⊆ (fun x ↦ e (P.orthogonalProjectionOnto (S.position x))) '' K) :
    volume B ≤ S.area K := by
  let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
  rw [← one_mul (volume B), ← lintegral_indicator_const hB]
  refine le_trans (lintegral_mono ?_) (S.lintegral_projected_fiber_card_le_area P e hK).2
  intro y
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
    obtain ⟨x,hx,he⟩ := h hy
    change 1 ≤ (ENat.card ↥{x ∈ K | p x = y} : ℝ≥0∞)
    rw [← ENNReal.tsum_one]
    exact le_tsum (f := fun _ : {x ∈ K | p x = y} ↦ (1:ℝ≥0∞)) ⟨x,hx,he⟩
  · rw [indicator_of_notMem hy]
    exact bot_le

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
