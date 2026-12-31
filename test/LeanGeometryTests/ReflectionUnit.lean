module

import LeanGeometry.Geometry.Complex.ReflectionUnit
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchTransition
import Mathlib.Tactic.Choose
import Mathlib.Util.AssertNoSorry

open LeanGeometry Filter
open scoped Topology Manifold ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

example {L : E →L[ℂ] ℂ} (hL : L ≠ 0) (hz : L z = 0) {g : E → ℂ}
    (hg : AnalyticAt ℂ g z) (hzero : ∀ᶠ a in 𝓝 z, L a = 0 → g a = 0)
    (hd : fderiv ℂ g z ≠ 0) :
    ∃ h : E → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧ g =ᶠ[𝓝 z] fun a ↦ h a * L a :=
  exists_analyticAt_unit_mul_of_vanishesOn_ker hL hz hg hzero hd

example {H K F : Type*} [Group H] [Group K] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ρ : ContRepresentation ℂ H E} {τ : ContRepresentation ℂ K F}
    {D : Submodule ℂ E} {D' : Submodule ℂ F} (B : ReflectionCoordinates ρ D)
    (B' : ReflectionCoordinates τ D') {A : E → F} (hz : z ∈ D)
    (hA : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω A z)
    (hmem : ∀ᶠ a in 𝓝 z, a ∈ D → A a ∈ D') :
    ∃ h : E → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
      (fun a ↦ (B'.e (A a)).1) =ᶠ[𝓝 z] fun a ↦ h a * (B.e a).1 :=
  B.exists_analyticAt_unit_mul_fst B' hz hA hmem

end

open MulAction KAWA LeanGeometry.Kahler

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (n - 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)
local notation "R" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) E C.ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x'.val) E D.ρ)

-- One equivariant transition, matching and neighborhood work simultaneously
-- for all branches through the lift, including at intersections.
example
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ g • y))
    {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    letI := C.finite
    letI := D.finite
    ∃ (A : E → E)
        (e : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P} ≃
          {Q // Q ∈ (S).reflectingHyperplanes ∧ v ∈ Q}),
      A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧
      (∀ P, Nat.card (linearFixingSubgroup C.ρ P.val) =
        Nat.card (linearFixingSubgroup D.ρ (e P).val)) ∧
      ∀ (B : ∀ P : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P}, ReflectionCoordinates C.ρ P.val)
        (B' : ∀ Q : {Q // Q ∈ (S).reflectingHyperplanes ∧ v ∈ Q}, ReflectionCoordinates D.ρ Q.val),
      ∃ h : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P} → E → ℂ,
        ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
          ∀ P, AnalyticAt ℂ (h P) a ∧ h P a ≠ 0 ∧
            ((B' (e P)).e (A a)).1 = h P a * ((B P).e a).1 := by
  let := C.finite
  let := D.finite
  obtain ⟨g, A, _, φ, _, ha, -, hA, -, hφ, -, hl⟩ := C.exists_equivariant_transition D hh hz hv he
  obtain ⟨e, hp, hm⟩ := C.exists_branch_equiv_of_transition D hA φ hφ
    (hl.mono fun _ h k ↦ (h.2.2.2.2.2.2 k).1)
  refine ⟨A, e, ha, hA, fun P ↦ (hp P).2.2.2, ?_⟩
  intro B B'
  let I := {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P}
  have : Finite I := Finite.of_injective
    (fun P : I ↦ (⟨P.val, P.property.1⟩ : ↥((R).reflectingHyperplanes)))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun Q : ↥((R).reflectingHyperplanes) ↦ Q.val) h))
  choose h hh₁ hh₂ hh₃ using fun P : I ↦
    (B P).exists_analyticAt_unit_mul_fst (B' (e P)) P.property.2 hA
      (hm.mono fun _ h ↦ (h P).mp)
  have hu : ∀ᶠ a in 𝓝 z, ∀ P : I, AnalyticAt ℂ (h P) a ∧ h P a ≠ 0 ∧
      ((B' (e P)).e (A a)).1 = h P a * ((B P).e a).1 :=
    eventually_all.mpr fun P ↦ (hh₁ P).eventually_analyticAt.and
      (((hh₁ P).continuousAt.eventually_ne (hh₂ P)).and (hh₃ P))
  refine ⟨h, ?_⟩
  filter_upwards [hl, hu] with a hmem hunit
  exact ⟨hmem.1, hmem.2.1, hmem.2.2.2.2.1, hunit⟩

assert_no_sorry LeanGeometry.exists_analyticAt_unit_mul_of_vanishesOn_ker
assert_no_sorry LeanGeometry.ReflectionCoordinates.exists_analyticAt_unit_mul_fst
