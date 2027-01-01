module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLine

/-! # Compatibility of the level derivatives of the reduced forms -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "V" => (Fin m → ℂ)
local notation "K" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℂ, Fin (m + 1) → ℂ)

/-- One holomorphic change of lift preserves the projection and identifies the
level derivatives with the two curvature forms on a common neighborhood. -/
theorem exists_deriv_reducedForm_transition
    (hh : ∀ g : Circle, ContMDiff J J ω (fun b : X ↦ g • b))
    (hC : ∀ p ∈ C.U, HasDerivAt (fun r ↦ C.reducedForm r p)
      ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t, b)) p) t)
    (hD : ∀ p ∈ D.U, HasDerivAt (fun r ↦ D.reducedForm r p)
      ((2 : ℝ) • localDDC (fun b : V ↦ D.y (t, b)) p) t)
    {z v : V} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    ∃ A : V → V, A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧
      ∀ᶠ p in 𝓝 z, p ∈ C.U ∧ A p ∈ D.U ∧ C.proj p = D.proj (A p) ∧
        deriv (fun r ↦ C.reducedForm r p) t = C.orbitLineCurvature p ∧
        deriv (fun r ↦ D.reducedForm r (A p)) t = D.orbitLineCurvature (A p) ∧
        C.orbitLineCurvature p =
          (D.orbitLineCurvature (A p)).compContinuousLinearMap (fderiv ℝ A p) ∧
        deriv (fun r ↦ C.reducedForm r p) t =
          (deriv (fun r ↦ D.reducedForm r (A p)) t).compContinuousLinearMap (fderiv ℝ A p) := by
  obtain ⟨g, A, B, φ, -, ha, hA, -, h⟩ := C.exists_orbitLine_transition D hh hz hv he
  refine ⟨A, ha, hA, ?_⟩
  filter_upwards [h] with p hp
  obtain ⟨hc, hd, hπ, -, -, -, hk, -⟩ := hp
  have h₁ := (hC p hc).deriv.trans (C.orbitLineCurvature_eq p).symm
  have h₂ := (hD (A p) hd).deriv.trans (D.orbitLineCurvature_eq (A p)).symm
  exact ⟨hc, hd, hπ, h₁, h₂, hk, by rw [h₁, h₂, hk]⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
