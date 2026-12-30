module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
import Mathlib.Util.AssertNoSorry

/-! Point stabilizers at an actual overlap are identified inside the
original circle, and a complex linear isomorphism intertwines their tangent representations. -/

open Filter Set MulAction KAWA LeanGeometry LeanGeometry.Kahler
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "L" => (hw.circleLevel u hgen t)

example {z : E} (hz : z ∈ C.U) :
    ∀ᶠ b : L in 𝓝 (C.σ z), b.val ∈ C.box.target ∧ (C.box.symm b.val).2 ∈ C.U ∧
      C.y (t, (C.box.symm b.val).2) = (C.box.symm b.val).1.im ∧
      Circle.exp (C.box.symm b.val).1.re • C.σ (C.box.symm b.val).2 = b :=
  C.eventually_symm_height hz

variable (D : hw.CircleQuotientChart u hgen t x')

local notation "K" => 𝓘(ℂ, E)
local notation "R" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) E C.ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x'.val) E D.ρ)

example {z z' : E} {g : Circle}
    (hz : z ∈ C.U) (hz' : z' ∈ D.U) (hg : g • C.σ z = D.σ z')
    {A : E → E} {B : E → ℂ}
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) :
    ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧
      D.y (t, A a) = C.y (t, a) + (B a).im ∧
      g • C.σ a = Circle.exp (B a).re • D.σ (A a) ∧
      C.proj a = D.proj (A a) ∧
      stabilizer Circle (C.σ a) = stabilizer Circle (D.σ (A a)) :=
  C.level_of_transition D hz hz' hg htr

example {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U)
    (he : C.proj z = D.proj v) :
    ∃ φ : (R).stabilizer z ≃* (S).stabilizer v, ∀ h, (φ h).val.val = h.val.val :=
  C.exists_stabilizer_equiv D hz hv he

example
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ g • y))
    {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    ∃ (g : Circle) (A : E → E) (B : E → ℂ) (φ : (R).stabilizer z ≃* (S).stabilizer v),
      g • C.σ z = D.σ v ∧ A z = v ∧
      B z = D.y (t, v) • Complex.I - C.y (t, z) • Complex.I ∧
      IsLocalDiffeomorphAt K K ω A z ∧ ContDiffAt ℂ ω B z ∧
      (∀ h, (φ h).val.val = h.val.val) ∧
      (∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z), p ∈ C.box.source ∧
        (p.1 + B p.2, A p.2) ∈ D.box.source ∧
        g • C.F p = D.F (p.1 + B p.2, A p.2) ∧
        D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) ∧
      ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧
        D.y (t, A a) = C.y (t, a) + (B a).im ∧
        g • C.σ a = Circle.exp (B a).re • D.σ (A a) ∧
        C.proj a = D.proj (A a) ∧
        stabilizer Circle (C.σ a) = stabilizer Circle (D.σ (A a)) ∧
        ∀ h : (R).stabilizer z,
          A (C.ρ h.val a) = D.ρ (φ h).val (A a) ∧ B (C.ρ h.val a) = B a :=
  C.exists_equivariant_transition D hh hz hv he

-- Start with a common point of the two open images in the orbit quotient.
example (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ g • y))
    {q : orbitRel.Quotient Circle L} (hc : q ∈ C.V) (hd : q ∈ D.V) :
    ∃ z ∈ C.U, ∃ v ∈ D.U, C.proj z = q ∧ D.proj v = q ∧
      ∃ (φ : (R).stabilizer z ≃* (S).stabilizer v) (T : E ≃L[ℂ] E),
        ∀ h : (R).stabilizer z, (φ h).val.val = h.val.val ∧
          T.toContinuousLinearMap ∘L C.ρ h.val = D.ρ (φ h).val ∘L T.toContinuousLinearMap := by
  rw [← C.image_proj] at hc
  rw [← D.image_proj] at hd
  obtain ⟨z, hz, hcz⟩ := hc
  obtain ⟨v, hv, hdv⟩ := hd
  obtain ⟨g, A, B, φ, -, -, -, ha, -, hφ, -, he⟩ :=
    C.exists_equivariant_transition D hh hz hv (hcz.trans hdv.symm)
  have hi : (fderiv ℂ A z).IsInvertible := by
    have hi' := ha.isInvertible_mfderiv (by simp)
    rw [mfderiv_eq_fderiv] at hi'
    exact hi'
  obtain ⟨T, hT⟩ := hi
  refine ⟨z, hz, v, hv, hcz, hdv, φ, T, fun h ↦ ⟨hφ h, ?_⟩⟩
  have hfix : C.ρ h.val z = z := h.property
  have hA : DifferentiableAt ℂ A z := (ha.mdifferentiableAt (by simp)).differentiableAt
  have hA' : DifferentiableAt ℂ A (C.ρ h.val z) := by rwa [hfix]
  have heq : A ∘ C.ρ h.val =ᶠ[𝓝 z] D.ρ (φ h).val ∘ A :=
    he.mono fun _ hx ↦ (hx.2.2.2.2.2.2 h).1
  have h₁ := hA'.hasFDerivAt.comp z (C.ρ h.val).hasFDerivAt
  have h₂ := (D.ρ (φ h).val).hasFDerivAt.comp z hA.hasFDerivAt
  have hder := (h₁.congr_of_eventuallyEq heq.symm).unique h₂
  rw [hfix] at hder
  rw [hT]
  exact hder

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.eventually_symm_height
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.level_of_transition
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_stabilizer_equiv
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_equivariant_transition
