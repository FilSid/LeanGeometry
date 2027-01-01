module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleCoverIntegral
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

variable {x' : hw.circleLevel u hgen t} (D : hw.CircleQuotientChart u hgen t x')

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

open Filter
open scoped Topology

local notation "G" => (stabilizer Circle x'.val)

example {f g : E → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (hf₀ : ∀ z, z ∉ ((C.U : Set E) ∩ C.proj ⁻¹' D.V) → f z = 0)
    (hg₀ : ∀ z, z ∉ ((D.U : Set E) ∩ D.proj ⁻¹' C.V) → g z = 0)
    (hfρ : ∀ h : H, ∀ z ∈ ((C.U : Set E) ∩ C.proj ⁻¹' D.V),
      f z = |((C.ρ h).restrictScalars ℝ).det| • f (C.ρ h z))
    (hgρ : ∀ h : G, ∀ z ∈ ((D.U : Set E) ∩ D.proj ⁻¹' C.V),
      g z = |((D.ρ h).restrictScalars ℝ).det| • g (D.ρ h z))
    (hchange : ∀ z ∈ C.U, ∀ y ∈ D.U, C.proj z = D.proj y →
      orbitStabilizer (C.proj z) = ⊥ →
      ∃ (A : E → E) (N : Set E), A z = y ∧ ContinuousAt A z ∧ N ∈ 𝓝 z ∧
        (∀ p ∈ N, C.proj p = D.proj (A p)) ∧
        ∀ S ⊆ N, MeasurableSet S → InjOn A S →
          (∫ p in S, f p) = ∫ q in A '' S, g q) :
    (Nat.card H : ℝ)⁻¹ • (∫ z, f z) = (Nat.card G : ℝ)⁻¹ • ∫ y, g y :=
  C.inv_card_smul_integral_eq_of_local_change D hf hg hf₀ hg₀ hfρ hgρ hchange

assert_no_sorry inv_card_smul_integral_eq_of_local_change

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
