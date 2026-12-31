module

import LeanGeometry.Bridges.Kahler.RamificationProductTransition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchTransition
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler Filter
open scoped Topology Manifold ContDiff

section

variable {m n : ℕ} {H K : Type*} [Group H] [Finite H] [Group K] [Finite K]
    (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
    (τ : ContRepresentation ℂ K (Fin (n + 1) → ℂ))
local notation "E" => (Fin (m + 1) → ℂ)
local notation "F" => (Fin (n + 1) → ℂ)
local notation "R" => (ContRepresentation.toRepresentation ℂ H E ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ K F τ)

example (B : ∀ D : ↥((R).reflectingHyperplanes), ReflectionCoordinates ρ D.val)
    (B' : ∀ D : ↥((S).reflectingHyperplanes), ReflectionCoordinates τ D.val)
    {z : E} {v : F} {A : E → F}
    (hA : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω A z) (hz : A z = v)
    (e : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P} ≃
      {Q // Q ∈ (S).reflectingHyperplanes ∧ v ∈ Q})
    (hcard : ∀ P, Nat.card (linearFixingSubgroup ρ P.val) =
      Nat.card (linearFixingSubgroup τ (e P).val))
    (hmem : ∀ᶠ a in 𝓝 z, ∀ P, a ∈ P.val ↔ A a ∈ (e P).val) :
    ∃ u : E → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      (fun a ↦ ramificationProduct τ B' (A a)) =ᶠ[𝓝 z] fun a ↦ u a * ramificationProduct ρ B a :=
  exists_analyticAt_unit_mul_ramificationProduct ρ τ B B' hA hz e hcard hmem

end

open KAWA

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)

-- On an actual quotient chart overlap, a single nonvanishing analytic factor
-- compares the two full products, even at lifts with nontrivial isotropy.
example
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    letI := C.finite
    letI := D.finite
    let B := ramificationCoordinates C.ρ C.injective
    let B' := ramificationCoordinates D.ρ D.injective
    ∃ (A : E → E) (h : E → ℂ), A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧
      ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
        AnalyticAt ℂ h a ∧ h a ≠ 0 ∧
        ramificationProduct D.ρ B' (A a) = h a * ramificationProduct C.ρ B a := by
  let := C.finite
  let := D.finite
  intro B B'
  obtain ⟨g, A, _, φ, _, ha, -, hA, -, hφ, -, hl⟩ := C.exists_equivariant_transition D hh hz hv he
  obtain ⟨e, hp, hm⟩ := C.exists_branch_equiv_of_transition D hA φ hφ
    (hl.mono fun _ h k ↦ (h.2.2.2.2.2.2 k).1)
  obtain ⟨h, hh₁, hh₂, hh₃⟩ := exists_analyticAt_unit_mul_ramificationProduct C.ρ D.ρ B B'
    hA ha e (fun P ↦ (hp P).2.2.2) hm
  refine ⟨A, h, ha, hA, ?_⟩
  filter_upwards [hl, hh₁.eventually_analyticAt, hh₁.continuousAt.eventually_ne hh₂, hh₃]
    with a hmem hhol hn heq
  exact ⟨hmem.1, hmem.2.1, hmem.2.2.2.2.1, hhol, hn, heq⟩

assert_no_sorry LeanGeometry.Kahler.exists_analyticAt_unit_mul_ramificationProduct
