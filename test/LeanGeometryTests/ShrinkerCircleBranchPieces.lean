module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchPieces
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

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)

-- Start with one ambient representative. The support condition is
-- imposed only after pullback, on the chart under consideration.
example (hF : ContDiffOn ℝ ∞ (F ∘ C.proj) (C.liftedOverlap C : Set E))
    (hR : ∀ q ∈ C.V, ContDiffAt ℝ ∞ R (F q))
    {K : Set (orbitRel.Quotient Circle (hw.circleLevel u hgen t))}
    (hK : IsCompact K) (hV : K ⊆ C.V)
    (hzero : ∀ z ∈ C.liftedOverlap C, C.proj z ∉ K →
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z) = 0) :
    letI := C.finite
    let b := ramificationCoordinates C.ρ C.injective
    ∃ (T : ∀ d : (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes,
         C.BranchPieces d.val (b d).tangentEquiv)
      (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
      (∀ z ∈ C.liftedOverlap C, θ z =
        (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) ∧
      (∀ d, BijOn (fun p ↦ C.proj ((b d).tangentEquiv.symm p : E)) (⋃ i, (T d).piece i)
        (C.branch d.val ∩ ⋃ P : C.BranchPowerChart d.val, P.chart.source)) ∧
      (∀ d, Summable (fun i ↦ ‖∫ p in (T d).piece i, (T d).density F R i p‖)) ∧
      C.ramificationPairing θ =
        ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
          ∑' i, ∫ p in (T d).piece i, (T d).density F R i p := by
  let := C.finite
  intro b
  let T := fun d : (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes ↦
    Classical.choice (C.nonempty_branchPieces d.val (b d).tangentEquiv d.property)
  obtain ⟨θ, hθ, -⟩ := C.exists_testForm_comp_proj_of_pullback_eq_zero C F R hF
    (fun q h ↦ hR q h.1) hK (subset_inter hV hV) hzero
  have hd : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z :=
    fun _ h ↦ (hF.contDiffAt ((C.liftedOverlap C).isOpen.mem_nhds h)).differentiableAt (by simp)
  exact ⟨T, θ, hθ, fun d ↦ (T d).bijOn d.property, (C.ramificationPairing_eq_tsum F R θ hd hθ T).2⟩

assert_no_sorry BranchPieces.density
assert_no_sorry nonempty_branchPieces
assert_no_sorry BranchPieces.density_eq
assert_no_sorry BranchPieces.bijOn
assert_no_sorry BranchPieces.integral_eq_tsum
assert_no_sorry ramificationPairing_eq_tsum

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
