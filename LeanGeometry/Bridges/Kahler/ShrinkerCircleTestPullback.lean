module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm

/-! # Compatibility of test forms pulled back from common functions -/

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

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

variable {k : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y) (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
    {θ : 𝓓(C.liftedOverlap D, (Fin (m + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, (Fin (m + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    (hC : ∀ a ∈ C.liftedOverlap D, DifferentiableAt ℝ (P ∘ C.proj) a)
    (hD : ∀ a ∈ D.liftedOverlap C, DifferentiableAt ℝ (P ∘ D.proj) a)
    (hθ : ∀ a ∈ C.liftedOverlap D, θ a =
      (R (P (C.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) a))
    (hη : ∀ a ∈ D.liftedOverlap C, η a =
      (R (P (D.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) a))

private theorem pullback_of_eventuallyEq {p q : E → Y} {A : E → E} {z : E}
    (hq : DifferentiableAt ℝ q (A z)) (hA : DifferentiableAt ℝ A z)
    (he : p =ᶠ[𝓝 z] q ∘ A) :
    (R (p z)).compContinuousLinearMap (fderiv ℝ p z) =
      ((R (q (A z))).compContinuousLinearMap (fderiv ℝ q (A z))).compContinuousLinearMap
        (fderiv ℝ A z) := by
  rw [he.eq_of_nhds, he.fderiv_eq, fderiv_comp z hq hA]
  rfl

include hC hθ in
/-- A form pulled back from the common functions is invariant under the chart stabilizer. -/
theorem testForm_pullback_action (g : H) (z : E) (hz : z ∈ C.liftedOverlap D) :
    θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ) := by
  let : SMul H (Fin (m + 2 - 1) → ℂ) := (linearSliceAction C.ρ).toSMul
  have hp (a : E) (ha : a ∈ C.U) : C.proj a = C.proj (C.ρ g a) :=
    (Quotient.sound (orbitRel_apply.mpr ⟨g.val, (C.σ_equivariant a ha g).symm⟩)).symm
  have hg : C.ρ g z ∈ C.liftedOverlap D := by
    refine ⟨C.U.smul_mem' g hz.1, ?_⟩
    change C.proj (C.ρ g z) ∈ D.V
    rw [← hp z hz.1]
    exact hz.2
  have hd := ((C.ρ g).hasFDerivAt (x := z)).restrictScalars ℝ
  rw [hθ z hz, hθ _ hg, ← hd.fderiv]
  refine pullback_of_eventuallyEq R (p := P ∘ C.proj) (hC _ hg) hd.differentiableAt ?_
  filter_upwards [C.isOpen_U.mem_nhds hz.1] with a ha
  exact congrArg P (hp a ha)

include hD hθ hη in
/-- The two pullbacks agree under any differentiable change of lift which
preserves the projection in a neighborhood of the point. -/
theorem testForm_pullback_transition {A : E → E} {z : E} (hz : z ∈ C.liftedOverlap D)
    (ha : A z ∈ D.liftedOverlap C) (hd : DifferentiableAt ℝ A z)
    (he : ∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) :
    θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
  rw [hθ z hz, hη _ ha]
  exact pullback_of_eventuallyEq R (p := P ∘ C.proj) (hD _ ha) hd (he.mono fun _ h ↦ congrArg P h)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
