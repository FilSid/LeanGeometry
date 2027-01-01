module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm
import LeanGeometry.Analysis.TestFunctionExtension

/-! # Splitting a compactly supported test by a smooth partition -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    {ι : Type*} [Fintype ι]

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- The original test supplies compact support for all the pieces. Applying
the complex Hessian to each product retains all derivatives of the weights. -/
theorem exists_sum_testDDC_of_partition {k : ℕ}
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin k]→L[ℝ] ℂ)) (φ : ι → Q → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ C.proj) (C.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hs : ∀ q, ∑ i, φ i q = 1) :
    ∃ η : ι → 𝓓(C.liftedOverlap C, E [⋀^Fin k]→L[ℝ] ℂ),
      (∀ i z, η i z = φ i (C.proj z) • θ z) ∧ (∑ i, η i) = θ ∧
      (∑ i, testDDC (C.liftedOverlap C) k (η i)) = testDDC (C.liftedOverlap C) k θ := by
  have h (i : ι) : ∃ ψ : 𝓓(C.liftedOverlap C, E [⋀^Fin k]→L[ℝ] ℂ),
      ∀ z, ψ z = φ i (C.proj z) • θ z := by
    have hφ' : ContDiffOn ℝ ∞ (φ i ∘ C.proj) (C.liftedOverlap C : Set E) :=
      (hφ i).mono (fun _ hz ↦ hz.1)
    have hz₀ (z) (hz : z ∉ tsupport θ) : φ i (C.proj z) • θ z = 0 :=
      image_eq_zero_of_notMem_tsupport (f := (fun y : E ↦ φ i (C.proj y)) • ⇑θ)
        (fun h ↦ hz (tsupport_smul_subset_right (fun y : E ↦ φ i (C.proj y)) ⇑θ h))
    obtain ⟨ψ, he, -⟩ := exists_testFunction_of_contDiffOn (U := C.liftedOverlap C)
      (f := fun z ↦ φ i (C.proj z) • θ z) θ.hasCompactSupport.isCompact θ.tsupport_subset
      (hφ'.smul θ.contDiff.contDiffOn)
      (fun z _ ↦ hz₀ z)
    refine ⟨ψ, fun z ↦ ?_⟩
    by_cases hz : z ∈ C.liftedOverlap C
    · exact he z hz
    exact (ψ.zero_on_compl hz).trans (hz₀ z (fun h ↦ hz (θ.tsupport_subset h))).symm
  choose η he using h
  have hsum : ∑ i, η i = θ := by
    apply TestFunction.ext
    intro z
    simp only [sum_apply, he, ← Finset.sum_smul, hs, one_smul]
  exact ⟨η, he, hsum, by rw [← map_sum, hsum]⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
