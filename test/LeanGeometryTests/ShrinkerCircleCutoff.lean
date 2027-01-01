module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleCutoff
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example {z : E} (hz : z ∈ C.U) :
    ∃ φ : Q → ℝ, φ (C.proj z) = 1 ∧ ContDiffAt ℝ ∞ (φ ∘ C.proj) z ∧
      ∀ b, b ∉ C.V → φ b = 0 := by
  have hv : C.proj z ∈ C.V := C.image_proj ▸ mem_image_of_mem _ hz
  obtain ⟨φ, _, _, hK, hzero, _, hone, hs⟩ := C.exists_contDiff_cutoff_proj hz C.isOpen_V hv
  exact ⟨φ, hone.self_of_nhds, hs.contDiffAt (C.isOpen_U.mem_nhds hz),
    fun b hb ↦ hzero b fun h ↦ hb (hK h).1⟩

assert_no_sorry exists_contDiff_cutoff_proj

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {ι : Type*} {x : ι → hw.circleLevel u hgen t}
    (C : ∀ i, hw.CircleQuotientChart u hgen t (x i))

local notation "E" => (Fin (n - 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example (hc : IsCompact {b | u b = t}) (hv : ∀ q : Q, ∃ i, q ∈ (C i).V) :
    ∃ (s : Finset Q) (a : ↥s → ι) (φ : ↥s → Q → ℝ),
      (∀ q, 1 ≤ ∑ i : s, φ i q) ∧ (∀ i q, q ∉ (C (a i)).V → φ i q = 0) ∧
      (∀ i, ContDiffOn ℝ ∞ (φ i ∘ (C (a i)).proj) ((C (a i)).U : Set E)) := by
  let : CompactSpace (hw.circleLevel u hgen t) := isCompact_iff_compactSpace.mp hc
  have hq : IsCompact (univ : Set Q) := isCompact_univ
  obtain ⟨s, a, φ, K, -, hsub, hz, hn, hone, hs⟩ := exists_finite_contDiff_cutoff_proj C hq hv
  refine ⟨s, a, φ, ?_, fun i q h ↦ hz i q fun hK ↦ h (hsub i hK), hs⟩
  intro q
  obtain ⟨i, hi⟩ := hone q
  exact hi ▸ Finset.single_le_sum (fun j _ ↦ hn j q) (Finset.mem_univ i)

assert_no_sorry exists_finite_contDiff_cutoff_proj

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
