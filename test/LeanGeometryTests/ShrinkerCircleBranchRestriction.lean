module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchRestriction
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPieces

open Set KAWA MulAction MeasureTheory
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "V" => (Fin m → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable {D : Submodule ℂ (Fin (m + 1) → ℂ)} {B : D ≃L[ℂ] (Fin m → ℂ)}
    (S : C.BranchPieces D B)

example (A : ReflectionCoordinates C.ρ D) (T : C.BranchPieces D A.tangentEquiv)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    {U : Set Q} (hu : IsOpen U)
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hθ : ∀ z ∈ C.U, C.proj z ∉ U → θ z = 0) :
    let π := fun p : V ↦ C.proj (A.tangentEquiv.symm p : E)
    let f := fun p : V ↦ θ (A.tangentEquiv.symm p : E)
      (fun i ↦ (A.tangentEquiv.symm (complexFrame m i) : E))
    let W := (⋃ i, T.piece i) ∩ π ⁻¹' U
    MeasurableSet W ∧ BijOn π W ((C.branch D ∩ U) ∩
      {q | Nat.card (orbitStabilizer q) = Nat.card (linearFixingSubgroup C.ρ D)}) ∧
      (∫ p in W, f p) = ∫ p in ⋃ i, T.piece i, f p := by
  intro π f W
  obtain ⟨hm, hb⟩ := T.bijOn_inter hD hu
  refine ⟨hm, hb, T.setIntegral_inter_eq U (f := f) ?_⟩
  intro p hp hn
  dsimp only [f]
  rw [hθ _ hp hn]
  rfl

assert_no_sorry bijOn_inter
assert_no_sorry setIntegral_inter_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPieces
