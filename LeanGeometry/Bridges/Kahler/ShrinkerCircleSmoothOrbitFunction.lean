module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smooth orbit functions on either lift of a chart overlap -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y}

local notation "E" => (Fin (m + 1) → ℂ)

include hh

/-- Smoothness of an orbit function on one lifted overlap implies smoothness
on the other, including at points with nontrivial stabilizer. -/
theorem contDiffOn_comp_proj_liftedOverlap
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E)) :
    ContDiffOn ℝ ∞ (P ∘ D.proj) (D.liftedOverlap C : Set E) := by
  intro z hz
  have hq : D.proj z ∈ C.V := hz.2
  rw [← C.image_proj] at hq
  obtain ⟨v, hv, he⟩ := hq
  have hv' : v ∈ C.liftedOverlap D := by
    refine ⟨hv, ?_⟩
    change C.proj v ∈ D.V
    rw [he, ← D.image_proj]
    exact Set.mem_image_of_mem _ hz.1
  obtain ⟨g, A, B, φ, -, ha, -, hA, -, -, -, hl⟩ :=
    D.exists_equivariant_transition C hh hz.1 hv he.symm
  have hd : ContDiffAt ℝ ∞ A z :=
    (hA.contMDiffAt.contDiffAt.restrict_scalars ℝ).of_le (by simp)
  have hc := hP.contDiffAt ((C.liftedOverlap D).isOpen.mem_nhds hv')
  rw [← ha] at hc
  apply ContDiffAt.contDiffWithinAt
  apply (hc.comp z hd).congr_of_eventuallyEq
  exact hl.mono fun _ h ↦ congrArg P h.2.2.2.2.1

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
