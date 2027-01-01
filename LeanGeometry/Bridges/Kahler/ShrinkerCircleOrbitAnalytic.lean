module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitGerms
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitEquations
import LeanGeometry.Geometry.Complex.OrbitAnalyticDescent

/-! # The analytic germs on the embedded quotient chart -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology
open KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

local notation "J" => (H ⊕ H → Option (Fin n))
local notation "Y" => (J → ℂ)

/-- On the same embedded quotient chart the ambient analytic germs
are exactly the functions whose lifts are analytic. This applies at
all lifts, with no restriction on the stabilizer. -/
theorem exists_orbitMoments_analyticAt_iff :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ (P : Q → Y) (W : Set Y) (s : Finset (MvPolynomial J ℂ)),
      IsEmbedding (fun q : C.V ↦ P q.val) ∧
      (∀ z ∈ C.U, P (C.proj z) = orbitMoments C.ρ z) ∧
      IsOpen W ∧ P '' C.V = W ∩ {y | ∀ p ∈ s, MvPolynomial.aeval y p = 0} ∧
      (∀ p ∈ s, ContDiff ℂ ω (fun y : Y ↦ MvPolynomial.aeval y p)) ∧
      ∀ z ∈ C.U, ∀ f : Q → ℂ, AnalyticAt ℂ (f ∘ C.proj) z ↔
        ∃ F : Y → ℂ, AnalyticAt ℂ F (P (C.proj z)) ∧
          ∀ᶠ q in 𝓝 (C.proj z), F (P q) = f q := by
  let := C.finite
  let := Fintype.ofFinite H
  obtain ⟨P, W, s, he, hP, ho, hs, ha⟩ := C.exists_orbitMoments_image_eq_zeroLocus
  refine ⟨P, W, s, he, hP, ho, hs, ha, fun z hz f ↦ ?_⟩
  constructor
  · intro h
    obtain ⟨F, hF, hEq⟩ := exists_analyticAt_comp_orbitMoments C.ρ h
      (C.eventually_comp_proj_eq_of_fix f hz)
    exact ⟨F, by rwa [hP z hz], (C.eventually_orbitMoments_eq_iff f hz P hP F).mp hEq⟩
  · rintro ⟨F, hF, hEq⟩
    exact C.analyticAt_comp_proj_of_orbitMoments f hz P hP F hF hEq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
