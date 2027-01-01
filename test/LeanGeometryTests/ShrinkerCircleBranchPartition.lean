module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchPartition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleLiftedTests
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

local notation "V" => (Fin m → ℂ)

open Function

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)

-- With a compactly supported pullback, compare two arbitrary partitions
-- on each branch, then use the first family for the actual pairing.
example (hF : ContDiffOn ℝ ∞ (F ∘ C.proj) (C.liftedOverlap C : Set E))
    (hR : ∀ q ∈ C.V, ContDiffAt ℝ ∞ R (F q))
    {K : Set (orbitRel.Quotient Circle (hw.circleLevel u hgen t))}
    (hK : IsCompact K) (hV : K ⊆ C.V)
    (hzero : ∀ z ∈ C.liftedOverlap C, C.proj z ∉ K →
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z) = 0) :
    letI := C.finite
    let P := (d : (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) →
      C.BranchPartition d.val
    Nonempty P ∧
    ∃ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
      (∀ z ∈ C.liftedOverlap C, θ z =
        (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) ∧
      ∀ S T : P,
      (∀ d, Summable (fun i ↦ ‖∫ p in (S d).piece i, (S d).density F R i p‖)) ∧
      (∀ d, (∑' i, ∫ p in (S d).piece i, (S d).density F R i p) =
        ∑' i, ∫ p in (T d).piece i, (T d).density F R i p) ∧
      C.ramificationPairing θ =
        ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
          ∑' i, ∫ p in (S d).piece i, (S d).density F R i p := by
  let := C.finite
  intro P
  obtain ⟨θ, hθ, -⟩ := C.exists_testForm_comp_proj_of_pullback_eq_zero C F R hF
    (fun q h ↦ hR q h.1) hK (subset_inter hV hV) hzero
  have hd : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z :=
    fun _ h ↦ (hF.contDiffAt ((C.liftedOverlap C).isOpen.mem_nhds h)).differentiableAt (by simp)
  refine ⟨⟨fun d ↦ Classical.choice (C.nonempty_branchPartition d.val d.property)⟩, θ, hθ, ?_⟩
  intro S T
  exact ⟨fun d ↦ ((S d).integral_eq_tsum F R d.property θ hd hθ).2.1,
    fun d ↦ (S d).tsum_eq F R (T d) d.property θ hd hθ,
    C.ramificationPairing_eq_sum_branchPartition F R θ hd hθ S⟩

assert_no_sorry BranchPartition.density
assert_no_sorry nonempty_branchPartition
assert_no_sorry BranchPartition.integral_eq_tsum
assert_no_sorry BranchPartition.tsum_eq
assert_no_sorry ramificationPairing_eq_sum_branchPartition

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
