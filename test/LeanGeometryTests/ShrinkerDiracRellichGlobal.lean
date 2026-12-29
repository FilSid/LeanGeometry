module

import LeanGeometry.Analysis.DiracRellichGlobal
import Mathlib.Util.AssertNoSorry

open LeanGeometry

example {α ι H : Type*} [Fintype ι] [PseudoMetricSpace H]
    {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)]
    {s : Set α} {g : α → H} {f : ∀ i, α → F i}
    (hf : ∀ i, TotallyBounded (f i '' s)) {C : ℝ}
    (hbound : ∀ a ∈ s, ∀ b ∈ s, dist (g a) (g b) ≤ C * ∑ i, dist (f i a) (f i b)) :
    TotallyBounded (g '' s) :=
  totallyBounded_image_of_dist_le_sum hf hbound

example {α ι H : Type*} [Fintype ι] [PseudoMetricSpace H]
    {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)]
    {s : Set α} {g : α → H} {f : ∀ i, α → F i}
    (hf : ∀ i, TotallyBounded (f i '' s)) {C : ℝ}
    (hbound : ∀ a ∈ s, ∀ b ∈ s, dist (g a) (g b) ^ 2 ≤ C * ∑ i, dist (f i a) (f i b) ^ 2) :
    TotallyBounded (g '' s) :=
  totallyBounded_image_of_sq_dist_le_sum hf hbound

assert_no_sorry LeanGeometry.totallyBounded_image_of_dist_le_sum
assert_no_sorry LeanGeometry.totallyBounded_image_of_sq_dist_le_sum
