module

import LeanGeometry.Ilmanen1995.MaterialDiskGluing
import Mathlib.Util.AssertNoSorry

/-! # Gluing local comparisons on a material slice -/

namespace LeanGeometryTests.IlmanenMaterialDiskGluing

open Function Set TopologicalSpace LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {ι M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (ℝ × ℝ) M] [ChartedSpace (ℝ × ℝ) N]
  (V : Opens M) (U : Opens N) (S : ι → Opens M) (T : ι → Opens N)
  (f : ∀ i, Diffeomorph IP IP (S i) (T i) ∞)

example (hV : (V : Set M) = ⋃ i, (S i : Set M))
    (hU : (U : Set N) = ⋃ i, (T i : Set N))
    (hf : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j),
      (f i ⟨x, hi⟩).val = (f j ⟨x, hj⟩).val)
    (hg : ∀ i j y (hi : y ∈ T i) (hj : y ∈ T j),
      ((f i).symm ⟨y, hi⟩).val = ((f j).symm ⟨y, hj⟩).val) :
    ∃ F : Diffeomorph IP IP V U ∞,
      (∀ i (x : V) (hx : x.val ∈ S i), (F x).val = (f i ⟨x.val, hx⟩).val) ∧
      (∀ i (y : U) (hy : y.val ∈ T i), (F.symm y).val = ((f i).symm ⟨y.val, hy⟩).val) :=
  exists_diffeomorph_of_openCover V U S T f hV hU hf hg

-- If inverse agreement is available, it supplies the preimage condition.
example (A : Opens M) (B : Opens N) (g : Diffeomorph IP IP A B ∞)
    (hV : (V : Set M) = (A : Set M) ∪ ⋃ i, (S i : Set M))
    (hU : (U : Set N) = (B : Set N) ∪ ⋃ i, (T i : Set N))
    (hS : Pairwise (Disjoint on fun i ↦ (S i : Set M)))
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N)))
    (hf : ∀ i (x : A) (hx : x.val ∈ S i), (g x).val = (f i ⟨x.val, hx⟩).val)
    (hg : ∀ i (y : B) (hy : y.val ∈ T i), (g.symm y).val = ((f i).symm ⟨y.val, hy⟩).val) :
    ∃ F : Diffeomorph IP IP V U ∞,
      (∀ (x : V) (hx : x.val ∈ A), (F x).val = (g ⟨x.val, hx⟩).val) ∧
      (∀ i (x : V) (hx : x.val ∈ S i), (F x).val = (f i ⟨x.val, hx⟩).val) ∧
      (∀ (y : U) (hy : y.val ∈ B), (F.symm y).val = (g.symm ⟨y.val, hy⟩).val) ∧
      (∀ i (y : U) (hy : y.val ∈ T i), (F.symm y).val = ((f i).symm ⟨y.val, hy⟩).val) := by
  apply exists_diffeomorph_of_disjoint_disks V U A B S T g f hV hU hS hT hf
  intro i y hy
  rw [hg i y hy]
  exact ((f i).symm ⟨y.val, hy⟩).property

assert_no_sorry exists_diffeomorph_of_openCover
assert_no_sorry exists_diffeomorph_of_disjoint_disks

end LeanGeometryTests.IlmanenMaterialDiskGluing
