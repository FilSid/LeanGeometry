module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Analyticity of scalar lifts under changes of quotient chart -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
      (fun y : X ↦ g • y))

local notation "E" => (Fin n → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

include hh

private theorem analyticAt_comp_proj_of_eq (f : Q → ℂ) {z v : E}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v)
    (hf : AnalyticAt ℂ (f ∘ D.proj) v) : AnalyticAt ℂ (f ∘ C.proj) z := by
  obtain ⟨g, A, B, φ, -, ha, -, hA, -, -, -, hl⟩ :=
    C.exists_equivariant_transition D hh hz hv he
  rw [← ha] at hf
  exact (hf.comp hA.contMDiffAt.contDiffAt.analyticAt).congr
    (hl.mono fun _ h ↦ congrArg f h.2.2.2.2.1.symm)

/-- Analyticity of a scalar lift depends only on the quotient point,
including at intersections of branches. -/
theorem analyticAt_comp_proj_iff_of_proj_eq (f : Q → ℂ) {z v : E}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    AnalyticAt ℂ (f ∘ C.proj) z ↔ AnalyticAt ℂ (f ∘ D.proj) v :=
  ⟨D.analyticAt_comp_proj_of_eq C hh f hv hz he.symm,
    C.analyticAt_comp_proj_of_eq D hh f hz hv he⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
