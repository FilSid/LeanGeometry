module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Compact subsets exhausting an open part of a circle reduction -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Set MulAction Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {ι : Type*} {x : ι → hw.circleLevel u hgen t}

local notation "E" => (Fin (n - 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- A countable family of quotient charts suffices to exhaust any open
subset of the orbit space by an increasing sequence of compact sets. -/
theorem exists_compact_exhaustion_of_isOpen [Countable ι]
    (A : ∀ i, hw.CircleQuotientChart u hgen t (x i))
    (hv : ∀ q : Q, ∃ i, q ∈ (A i).V) {W : Set Q} (hW : IsOpen W) :
    ∃ K : ℕ → Set Q, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ W) ∧
      Monotone K ∧ ∀ q ∈ W, ∀ᶠ n in atTop, q ∈ K n := by
  have h (i : ι) : IsSigmaCompact ((A i).V ∩ W) := by
    rw [← (A i).image_proj, ← image_inter_preimage]
    have ho := (A i).continuousOn_proj.isOpen_inter_preimage (A i).isOpen_U hW
    let := ho.locallyCompactSpace
    exact (isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance).image_of_continuousOn
      ((A i).continuousOn_proj.mono inter_subset_left)
  have he : (⋃ i, (A i).V ∩ W) = W := by
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_right) fun q hq ↦ ?_
    obtain ⟨i, hi⟩ := hv q
    exact mem_iUnion.mpr ⟨i, hi, hq⟩
  have hs : IsSigmaCompact W := he ▸ isSigmaCompact_iUnion _ h
  obtain ⟨K, hc, hK⟩ := hs
  refine ⟨accumulate K, isCompact_accumulate hc, fun n ↦ ?_, monotone_accumulate, ?_⟩
  · rw [← hK]
    exact accumulate_subset_iUnion n
  intro q hq
  rw [← hK] at hq
  obtain ⟨n, hn⟩ := mem_iUnion.mp hq
  exact (eventually_ge_atTop n).mono fun _ hle ↦ mem_accumulate.mpr ⟨n, hle, hn⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
