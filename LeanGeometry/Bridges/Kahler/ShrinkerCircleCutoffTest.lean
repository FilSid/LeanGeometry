module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm
import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothSupport
import LeanGeometry.Analysis.TestFunctionExtension

/-! # Localizing chart tests by orbit functions -/

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    {k : ℕ}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

/-- Multiplication by a lifted cutoff localizes a test above the compact set
supporting the cutoff, even when this set extends beyond the chart image. -/
public theorem exists_testFunction_smul_comp_proj
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin k]→L[ℝ] ℂ)) (φ : Q → ℝ)
    {L : Set Q} (hL : IsCompact L) (hz : ∀ q ∉ L, φ q = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : U₀)) :
    ∃ θ' : 𝓓(C.liftedOverlap C, E [⋀^Fin k]→L[ℝ] ℂ),
      (∀ z, θ' z = φ (C.proj z) • θ z) ∧ tsupport θ' ⊆ tsupport θ ∩ C.proj ⁻¹' L := by
  let := hw.orbitQuotient_t2Space u hgen t
  have hc : ContinuousOn C.proj (tsupport θ) :=
    C.continuousOn_proj.mono fun _ h ↦ (θ.tsupport_subset h).1
  have hk : IsCompact (tsupport θ ∩ C.proj ⁻¹' L) :=
    θ.hasCompactSupport.isCompact.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (isClosed_tsupport θ) hL.isClosed) inter_subset_left
  have hu : (C.liftedOverlap C : Set E) ⊆ (C.U : U₀) := fun _ h ↦ h.1
  have hzero (z : E) (h : z ∉ tsupport θ ∩ C.proj ⁻¹' L) :
      φ (C.proj z) • θ z = 0 := by
    by_cases ht : z ∈ tsupport θ
    · rw [hz _ (fun hLz ↦ h ⟨ht, hLz⟩)]
      exact _root_.zero_smul ℝ (θ z)
    exact image_eq_zero_of_notMem_tsupport (f := (fun y : E ↦ φ (C.proj y)) • ⇑θ)
      (fun h' ↦ ht (tsupport_smul_subset_right (fun y : E ↦ φ (C.proj y)) ⇑θ h'))
  obtain ⟨θ', he, hs⟩ := exists_testFunction_of_contDiffOn (U := C.liftedOverlap C)
    (f := fun z ↦ φ (C.proj z) • θ z) hk (fun _ h ↦ θ.tsupport_subset h.1)
    ((hφ.mono hu).smul θ.contDiff.contDiffOn) (fun z _ ↦ hzero z)
  refine ⟨θ', fun z ↦ ?_, hs⟩
  by_cases ha : z ∈ C.liftedOverlap C
  · exact he z ha
  exact (θ'.zero_on_compl ha).trans (hzero z (fun h ↦ ha (θ.tsupport_subset h.1))).symm

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
