module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCoordinate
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

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)

-- Only the part of the compact set meeting a given branch has to
-- lie in the domain of its ordinary parameter.
example (hF : ContDiffOn ℝ ∞ (F ∘ C.proj) (C.liftedOverlap C : Set E))
    (hR : ∀ q ∈ C.V, ContDiffAt ℝ ∞ R (F q))
    {K : Set Q} (hK : IsCompact K) (hV : K ⊆ C.V)
    (hzero : ∀ z ∈ C.liftedOverlap C, C.proj z ∉ K →
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z) = 0) :
    letI := C.finite
    let I := ↥(ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes
    let b := fun d : I ↦ (ramificationCoordinates C.ρ C.injective d).tangentEquiv
    ∃ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
      (∀ z ∈ C.liftedOverlap C, θ z =
        (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) ∧
      ∀ (U : I → Set Q) (W : I → Set V) (L : I → Q → V) (ι : I → V → Q),
        (∀ d, IsOpen (U d)) → (∀ d, C.branch d.val ∩ K ⊆ U d) →
        (∀ d, BijOn (L d) (C.branch d.val ∩ U d) (W d)) →
        (∀ d, LeftInvOn (ι d) (L d) (C.branch d.val ∩ U d)) →
        (∀ d (p : V), ((b d).symm p : E) ∈ C.U → C.proj ((b d).symm p : E) ∈ U d →
          DifferentiableAt ℂ (fun y ↦ L d (C.proj ((b d).symm y : E))) p) →
        (∀ d, ∀ p ∈ W d, DifferentiableAt ℝ (F ∘ ι d) p) →
        (∀ d, IntegrableOn (branchCoordinateDensity (ι d) F R) (W d)) ∧
          C.ramificationPairing θ =
            ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
              ∫ y in W d, branchCoordinateDensity (ι d) F R y := by
  let := C.finite
  intro I b
  obtain ⟨θ, hθ, -⟩ := C.exists_testForm_comp_proj_of_pullback_eq_zero C F R hF
    (fun q h ↦ hR q h.1) hK (subset_inter hV hV) hzero
  have hd : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z :=
    fun _ h ↦ (hF.contDiffAt ((C.liftedOverlap C).isOpen.mem_nhds h)).differentiableAt (by simp)
  refine ⟨θ, hθ, ?_⟩
  intro U W L ι hu hK' hL hi hl hg
  refine C.ramificationPairing_eq_sum_coordinate F R θ hd hθ U W L ι hu hL hi hl hg ?_
  intro d p hp hn
  have ho : ((b d).symm p : E) ∈ C.liftedOverlap C :=
    ⟨hp, C.image_proj ▸ mem_image_of_mem _ hp⟩
  have hk : C.proj ((b d).symm p : E) ∉ K :=
    fun h ↦ hn (hK' d ⟨⟨_, ⟨hp, ((b d).symm p).property⟩, rfl⟩, h⟩)
  rw [hθ _ ho, hzero _ ho hk]
  rfl

assert_no_sorry tangent_density_in_coordinate
assert_no_sorry branchCoordinateDensity
assert_no_sorry BranchPieces.ae_image_branch_coordinate
assert_no_sorry integral_branch_eq_setIntegral_coordinate
assert_no_sorry ramificationPairing_eq_sum_coordinate

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
