module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchMeasure
import Mathlib.Util.AssertNoSorry

section
open LeanGeometry LeanGeometry.Kahler MeasureTheory Set MulAction KAWA
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

variable (C : hw.CircleQuotientChart u hgen t x)
    (D : Submodule ℂ (Fin (n - 1) → ℂ)) [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [μ.IsAddHaarMeasure]
local notation "K" => (linearFixingSubgroup C.ρ D)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

example (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    ∀ᵐ z ∂μ, z.val ∈ C.U →
      orbitStabilizer (C.proj z.val) = (K).map (H).subtype ∧
      Nat.card (orbitStabilizer (C.proj z.val)) = Nat.card K ∧
      1 < Nat.card (orbitStabilizer (C.proj z.val)) ∧
      ∀ W ∈ 𝓝 z.val, ∃ P : C.BranchPowerChart D, z.val ∈ P.U ∧ P.U ⊆ W ∧
        IsOpen (C.proj '' P.U) ∧ IsOpen (P.B.powerMap '' P.U) ∧
        (∀ y : P.U, (P.e ⟨C.proj y.val, mem_image_of_mem _ y.property⟩ : ℂ × D) =
          ((P.B.e y.val).1 ^ Nat.card (orbitStabilizer (C.proj z.val)), (P.B.e y.val).2)) ∧
        (∀ q : ↥(C.proj '' P.U), q.val ∈ C.branch D ↔ (P.e q).val.1 = 0) ∧
        ∀ q : ↥(C.proj '' P.U), (P.e q).val.1 ≠ 0 → orbitStabilizer q.val = ⊥ := by
  filter_upwards [C.ae_orbitStabilizer_proj D μ, C.ae_exists_branchPowerChart D μ hD]
    with z he hp hz
  obtain ⟨hc, ht, h⟩ := hp hz
  refine ⟨he hz, hc, ht, fun W hW ↦ ?_⟩
  obtain ⟨P, hm, hs, heq⟩ := h W hW
  exact ⟨P, hm, hs, P.isOpen_image, P.isOpen_target, heq, P.mem_branch_iff hD,
    fun q hq ↦ (P.orbitStabilizer_eq hD q).2 (mt (P.mem_branch_iff hD q).mp hq)⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.ae_orbitStabilizer_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.ae_exists_branchPowerChart

end
