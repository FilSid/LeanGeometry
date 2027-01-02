module

public import LeanGeometry.Ilmanen1995.ImmersedChartAreaFormula
public import LeanGeometry.Ilmanen1995.MaterialFiberCounting
import LeanGeometry.Ilmanen1995.C1TangentGraphMetric

/-! # Counted area of a parametrized material region

For Ilmanen (1995), Lemma 12. The material parametrization may use a
half-open region and the ambient parametrization need not be injective.
-/

namespace LeanGeometry.Ilmanen1995

open Set Function MeasureTheory
open scoped ContDiff ENNReal Matrix

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gram integral counts each material sheet once, even when two or
more sheets agree on a set of positive area in the ambient space. -/
public theorem counted_hausdorff_area_eq_gram_integral
    {F : M → E} {U S : Set Plane} {g : Plane → M} (hU : IsOpen U)
    (hS : MeasurableSet S) (hs : S ⊆ U)
    (hg : BijOn g S univ) (hfin : ∀ y, (F ⁻¹' {y}).Finite)
    (hG : ContDiffOn ℝ 1 (F ∘ g) U) (hi : ∀ p ∈ U, Injective (fderiv ℝ (F ∘ g) p)) :
    (μHE[2].withDensity (fun y ↦ (Nat.card ↥(F ⁻¹' {y}) : ℝ≥0∞))) univ =
      ∫⁻ p in S, coareaAreaDensity (F ∘ g) U p := by
  classical
  let G := F ∘ g
  by_cases h : S = ∅
  · have hem : IsEmpty M := ⟨fun x ↦ by
      obtain ⟨y, hy, _⟩ := hg.2.2 (mem_univ x)
      simp [h] at hy⟩
    simp [h]
  choose B ho hx hu hj _ using fun x : U ↦
    exists_local_sheet_with_unit_euclideanHausdorff_density (by simp [Module.finrank_prod])
      (hG.contDiffAt (hU.mem_nhds x.2)) (hi x x.2) (hU.mem_nhds x.2)
  have hcov : (⋃ x, B x) = U := by
    refine (iUnion_subset hu).antisymm fun x hx' ↦ ?_
    exact mem_iUnion.mpr ⟨⟨x,hx'⟩, hx ⟨x,hx'⟩⟩
  obtain ⟨A, hA, hcov'⟩ := TopologicalSpace.isOpen_iUnion_countable B ho
  rw [hcov] at hcov'
  have hne : A.Nonempty := by
    obtain ⟨x,hx'⟩ := nonempty_iff_ne_empty.mpr h
    have h' : x ∈ ⋃ i ∈ A, B i := hcov'.symm ▸ hs hx'
    obtain ⟨i,hi'⟩ := mem_iUnion.mp h'
    exact ⟨i,(mem_iUnion.mp hi').1⟩
  obtain ⟨e, he⟩ := hA.exists_eq_range hne
  rw [he,biUnion_range] at hcov'
  let D (n : ℕ) := S ∩ B (e n)
  let P := disjointed D
  have hPS (n : ℕ) : P n ⊆ S := (disjointed_subset D n).trans inter_subset_left
  have hPB (n : ℕ) : P n ⊆ B (e n) := (disjointed_subset D n).trans inter_subset_right
  have hp (n : ℕ) : MeasurableSet (P n) :=
    MeasurableSet.disjointed (fun m ↦ hS.inter (ho (e m)).measurableSet) n
  have hP : (⋃ n, P n) = S := by
    rw [show (⋃ n, P n) = ⋃ n, D n from iUnion_disjointed (f := D)]
    simp only [D,← inter_iUnion,hcov', inter_eq_left.mpr hs]
  have hdis : Pairwise (Disjoint on P) := disjoint_disjointed D
  have hin (n : ℕ) : InjOn G (P n) := (hj (e n)).mono (hPB n)
  let Q (n : ℕ) := g '' P n
  have hdis' : Pairwise (Disjoint on Q) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx',rfl⟩ ⟨y,hy',heq⟩
    have heq' := hg.2.1 (hPS j hy') (hPS i hx') heq
    exact disjoint_left.mp (hdis hij) hx' (heq' ▸ hy')
  have hQ : (⋃ n, Q n) = univ := by
    unfold Q
    rw [← image_iUnion, hP, hg.image_eq]
  have hi' (n : ℕ) : InjOn F (Q n) := by
    rintro _ ⟨x,hx',rfl⟩ _ ⟨y,hy',rfl⟩ heq
    exact congrArg g (hin n hx' hy' heq)
  have heq (n : ℕ) : F '' Q n = G '' P n := image_image _ _ _
  have hm (n : ℕ) : MeasurableSet (F '' Q n) := by
    rw [heq]
    exact (hp n).image_of_continuousOn_injOn (hG.continuousOn.mono ((hPS n).trans hs)) (hin n)
  let μ := volume.withDensity (coareaAreaDensity G U)
  have hsum := measure_iUnion (μ := μ) hdis hp
  rw [hP] at hsum
  rw [← sum_hausdorffTwo_restrict_image_eq_withDensity_fiber_card F Q hdis' hQ hi' hfin hm,
    Measure.sum_apply _ MeasurableSet.univ, ← withDensity_apply _ hS, hsum]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.restrict_apply_univ, heq]
  have hli (p : Plane) (hpu : p ∈ B (e n)) :
      LinearIndependent ℝ (fun i ↦ fderiv ℝ G p (frame i)) := by
    have hb : ⇑(Module.Basis.finTwoProd ℝ) = frame := by
      funext i; fin_cases i <;> simp
    rw [← hb]
    exact (Module.Basis.finTwoProd ℝ).linearIndependent.map'
      (fderiv ℝ G p).toLinearMap (LinearMap.ker_eq_bot.mpr (hi p (hu _ hpu)))
  rw [euclideanHausdorffMeasure_image_eq_gramArea (ho (e n)) (hG.mono (hu _)) hli
    (hj _) (hPB n) (hp n), withDensity_apply _ (hp n), withDensity_apply _ (hp n)]
  apply setLIntegral_congr_fun (hp n)
  intro z hz
  rw [coareaAreaDensity, coareaAreaDensity, indicator_of_mem (hPB n hz),
    indicator_of_mem (hs (hPS n hz))]

end LeanGeometry.Ilmanen1995
