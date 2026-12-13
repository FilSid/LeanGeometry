module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Counting material sheets in an ambient area measure -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ENNReal MeasureTheory

variable {M E : Type*}

/-- Each point of a finite material fiber occurs in exactly one partition
piece. Injectivity on every piece identifies that fiber with the indices
whose images contain the ambient point. -/
public theorem tsum_image_indicator_eq_fiber_card
    (F : M → E) (P : ℕ → Set M) (hPair : Pairwise (Disjoint on P))
    (hCover : (⋃ n, P n) = univ) (hInj : ∀ n, InjOn F (P n)) (y : E)
    (hFinite : (F ⁻¹' {y}).Finite) :
    (∑' n, (F '' P n).indicator (1 : E → ℝ≥0∞) y) = ↑(Nat.card (F ⁻¹' {y})) := by
  classical
  let I : Set ℕ := {n | y ∈ F '' P n}
  let A : Set M := F ⁻¹' {y}
  have hExists (n : I) : ∃ x ∈ P n, F x = y := n.property
  choose x hx hxy using hExists
  let g (n : I) : A := ⟨x n, mem_singleton_iff.mpr (hxy n)⟩
  have hgInj : Injective g := by
    intro m n h
    apply Subtype.ext
    by_contra hn
    have hEq : x m = x n := congrArg Subtype.val h
    exact (disjoint_left.mp (hPair hn)) (hx m) (hEq.symm ▸ hx n)
  have hgSurj : Surjective g := by
    intro z
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hCover.symm ▸ mem_univ (z : M))
    have hzy : F z = y := mem_singleton_iff.mp z.property
    let n' : I := ⟨n,⟨z,hn,hzy⟩⟩
    exact ⟨n',Subtype.ext (hInj n (hx n') hn ((hxy n').trans hzy.symm))⟩
  let e := Equiv.ofBijective g ⟨hgInj,hgSurj⟩
  let _ : Finite A := hFinite
  calc
    _ = ∑' n, I.indicator (1 : ℕ → ℝ≥0∞) n := by
      apply tsum_congr
      intro n
      simp only [indicator_apply, I, mem_ofPred_eq, Pi.one_apply]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (tsum_subtype I 1).symm
    _ = _ := by rw [ENNReal.tsum_one, ENat.card_congr e, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]

variable [MeasurableSpace E]

/-- Exact finite material multiplicity is measurable when the partition
images are measurable. -/
public theorem measurable_fiber_card_ennreal_of_partition
    (F : M → E) (P : ℕ → Set M) (hPair : Pairwise (Disjoint on P))
    (hCover : (⋃ n, P n) = univ) (hInj : ∀ n, InjOn F (P n))
    (hFinite : ∀ y, (F ⁻¹' {y}).Finite) (hImage : ∀ n, MeasurableSet (F '' P n)) :
    Measurable (fun y ↦ (Nat.card (F ⁻¹' {y}) : ℝ≥0∞)) := by
  have hEq := funext fun y ↦ tsum_image_indicator_eq_fiber_card F P hPair hCover hInj y (hFinite y)
  rw [← hEq]
  exact Measurable.tsum fun n ↦ measurable_const.indicator (hImage n)

/-- Summing the ambient measure on the image pieces gives its density
weighted by the exact finite material fiber cardinality. Overlapping
image pieces all contribute their material multiplicities. -/
public theorem sum_restrict_image_eq_withDensity_fiber_card
    (ν : Measure E) (F : M → E) (P : ℕ → Set M) (hPair : Pairwise (Disjoint on P))
    (hCover : (⋃ n, P n) = univ) (hInj : ∀ n, InjOn F (P n))
    (hFinite : ∀ y, (F ⁻¹' {y}).Finite) (hImage : ∀ n, MeasurableSet (F '' P n)) :
    Measure.sum (fun n ↦ ν.restrict (F '' P n)) =
      ν.withDensity (fun y ↦ (Nat.card (F ⁻¹' {y}) : ℝ≥0∞)) := by
  let f (n : ℕ) := (F '' P n).indicator (1 : E → ℝ≥0∞)
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hImage n)
  have hEq : (∑' n, f n) = fun y ↦ (Nat.card (F ⁻¹' {y}) : ℝ≥0∞) := by
    funext y
    rw [Pi.tsum_apply (Pi.summable.mpr fun _ ↦ CompleteLattice.summable)]
    exact tsum_image_indicator_eq_fiber_card F P hPair hCover hInj y (hFinite y)
  rw [← hEq, withDensity_tsum hf]
  exact congrArg Measure.sum (funext fun n ↦ (withDensity_indicator_one (hImage n)).symm)

/-- In particular, the sheet sum of the two-dimensional Hausdorff area
is the ambient Hausdorff area with the true material multiplicity. -/
public theorem sum_hausdorffTwo_restrict_image_eq_withDensity_fiber_card [EMetricSpace E] [BorelSpace E]
    (F : M → E) (P : ℕ → Set M) (hPair : Pairwise (Disjoint on P))
    (hCover : (⋃ n, P n) = univ) (hInj : ∀ n, InjOn F (P n))
    (hFinite : ∀ y, (F ⁻¹' {y}).Finite) (hImage : ∀ n, MeasurableSet (F '' P n)) :
    Measure.sum (fun n ↦ μHE[2].restrict (F '' P n)) =
      μHE[2].withDensity (fun y ↦ (Nat.card (F ⁻¹' {y}) : ℝ≥0∞)) :=
  sum_restrict_image_eq_withDensity_fiber_card μHE[2] F P hPair hCover hInj hFinite hImage

end LeanGeometry.Ilmanen1995
