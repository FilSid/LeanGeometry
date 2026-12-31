module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchTransition
import Mathlib.Util.AssertNoSorry

open LeanGeometry Filter
open scoped Manifold ContDiff Topology ENat

open Set MulAction KAWA LeanGeometry.Kahler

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

example
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ g • y))
    {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    letI := C.finite
    letI := D.finite
    ∃ (g : Circle) (A : E → E) (B : E → ℂ)
        (e : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P} ≃
          {Q // Q ∈ (S).reflectingHyperplanes ∧ v ∈ Q}),
      g • C.σ z = D.σ v ∧ A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧ ContDiffAt ℂ ω B z ∧
      (∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
        D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) ∧
      (∀ P, P.val.map (fderiv ℂ A z).toLinearMap = (e P).val ∧
        C.branch P.val ∩ D.V = C.V ∩ D.branch (e P).val ∧
        (linearFixingSubgroup C.ρ P.val).map (stabilizer Circle x.val).subtype =
          (linearFixingSubgroup D.ρ (e P).val).map (stabilizer Circle x'.val).subtype ∧
        Nat.card (linearFixingSubgroup C.ρ P.val) = Nat.card (linearFixingSubgroup D.ρ (e P).val)) ∧
      ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
        ∀ P, a ∈ P.val ↔ A a ∈ (e P).val := by
  obtain ⟨g, A, B, φ, hg, ha, -, hA, hB, hφ, ht, hl⟩ :=
    C.exists_equivariant_transition D hh hz hv he
  obtain ⟨e, hp, hm⟩ := C.exists_branch_equiv_of_transition D hA φ hφ
    (hl.mono fun _ h k ↦ (h.2.2.2.2.2.2 k).1)
  refine ⟨g, A, B, e, hg, ha, hA, hB, ht.mono (fun _ h ↦ h.2.2.2), hp, ?_⟩
  filter_upwards [hl, hm] with a h hmem
  exact ⟨h.1, h.2.1, h.2.2.2.2.1, hmem⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_branch_equiv_of_transition
