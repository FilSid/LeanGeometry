module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleAmbientForm
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

variable {k : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y) (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)

example (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hQ : ContDiffOn ℝ ∞ (P ∘ D.proj) (D.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hR : ∀ b ∈ C.V, ContDiffAt ℝ ∞ R (P b))
    (g : H) {A : E → E} {z : E} (hz : z ∈ C.liftedOverlap D)
    (ha : A z ∈ D.liftedOverlap C) (hd : DifferentiableAt ℝ A z)
    (he : ∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) :
    ContDiffOn ℝ ∞ (C.ambientPullback P R) (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∧
    C.ambientPullback P R z =
      (C.ambientPullback P R (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ) ∧
    C.ambientPullback P R z =
      (D.ambientPullback P R (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
  have hC : ∀ a ∈ C.U, DifferentiableAt ℝ (P ∘ C.proj) a :=
    fun _ h ↦ (hP.contDiffAt (C.isOpen_U.mem_nhds h)).differentiableAt (by simp)
  have hD : ∀ a ∈ D.U, DifferentiableAt ℝ (P ∘ D.proj) a :=
    fun _ h ↦ (hQ.contDiffAt (D.isOpen_U.mem_nhds h)).differentiableAt (by simp)
  exact ⟨C.contDiffOn_ambientPullback P R hP hR, C.ambientPullback_action P R hC g z hz.1,
    C.ambientPullback_transition D P R hD hz ha hd he⟩

assert_no_sorry ambientPullback
assert_no_sorry ambientPullback_transition
assert_no_sorry ambientPullback_action
assert_no_sorry contDiffOn_ambientPullback

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
