module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleFreeSheets
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm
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

example {S : Set E} (hS : S ⊆ (C.U : Set E)) :
    (C.U : Set E) ∩ C.proj ⁻¹' (C.proj '' S) = ⋃ g : H, C.ρ g '' S :=
  C.inter_preimage_image_proj hS

example :
    ∀ᵐ z : E, z ∈ C.U →
      Nat.card {y : E // y ∈ C.U ∧ C.proj y = C.proj z} = Nat.card H ∧
      ∃ W : Set E, IsOpen W ∧ z ∈ W ∧ W ⊆ (C.U : Set E) ∧
        Pairwise (fun g h : H ↦ Disjoint (C.ρ g '' W) (C.ρ h '' W)) ∧ InjOn C.proj W ∧
        ∀ S ⊆ W, (C.U : Set E) ∩ C.proj ⁻¹' (C.proj '' S) = ⋃ g : H, C.ρ g '' S := by
  filter_upwards [C.ae_orbitStabilizer_proj_eq_bot] with z hs hz
  refine ⟨?_, C.exists_disjoint_translates_of_orbitStabilizer_eq_bot hz (hs hz)⟩
  simpa [hs hz] using C.card_proj_fiber_mul_card_orbitStabilizer hz

assert_no_sorry ae_orbitStabilizer_proj_eq_bot
assert_no_sorry inter_preimage_image_proj
assert_no_sorry exists_disjoint_translates_of_orbitStabilizer_eq_bot

variable {x' : hw.circleLevel u hgen t} (D : hw.CircleQuotientChart u hgen t x')

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example :
    C.freeOverlap D = C.V ∩ D.V ∩ {q | orbitStabilizer q = ⊥} ∧
    C.freeOverlap D = D.freeOverlap C ∧ IsOpen (C.freeOverlap D) ∧
    IsLindelof (C.freeOverlap D) :=
  ⟨rfl, C.freeOverlap_comm D, C.isOpen_freeOverlap D, C.isLindelof_freeOverlap D⟩

-- The two lifted integrals can be compared over exactly the same free subset.
example {f g : E → ℂ}
    (hf : ∀ z, z ∉ ((C.U : Set E) ∩ C.proj ⁻¹' D.V) → f z = 0)
    (hg : ∀ z, z ∉ ((D.U : Set E) ∩ D.proj ⁻¹' C.V) → g z = 0)
    (he : (∫ z in (C.U : Set E) ∩ C.proj ⁻¹' (C.freeOverlap D), f z) =
      ∫ z in (D.U : Set E) ∩ D.proj ⁻¹' (C.freeOverlap D), g z) :
    (∫ z, f z) = ∫ z, g z := by
  rw [C.setIntegral_freeOverlap_eq D hf, C.freeOverlap_comm D, D.setIntegral_freeOverlap_eq C hg]
    at he
  exact he

assert_no_sorry freeOverlap
assert_no_sorry freeOverlap_comm
assert_no_sorry isOpen_freeOverlap
assert_no_sorry isLindelof_freeOverlap
assert_no_sorry setIntegral_freeOverlap_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Set
open scoped Manifold ContDiff

open Filter
open scoped Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x'.val)

example {k : ℕ} {η : 𝓓(D.liftedOverlap C, E [⋀^Fin k]→L[ℝ] ℂ)}
    (hη : ∀ (g : H) (w : E), w ∈ D.liftedOverlap C →
      η w = (η (D.ρ g w)).compContinuousLinearMap ((D.ρ g).restrictScalars ℝ))
    {A B : E → E} {z : E} (hz : z ∈ C.U) (hs : orbitStabilizer (C.proj z) = ⊥)
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z)
    (he : ∀ᶠ p in 𝓝 z, A p ∈ D.U ∧ B p ∈ D.U ∧
      C.proj p = D.proj (A p) ∧ C.proj p = D.proj (B p)) :
    (∃! g : H, A =ᶠ[𝓝 z] fun p ↦ D.ρ g (B p)) ∧
      (η (A z)).compContinuousLinearMap (fderiv ℝ A z) =
        (η (B z)).compContinuousLinearMap (fderiv ℝ B z) := by
  have hb : B z ∈ D.liftedOverlap C := by
    obtain ⟨-, hu, -, hp⟩ := he.self_of_nhds
    refine ⟨hu, ?_⟩
    change D.proj (B z) ∈ C.V
    rw [← hp, ← C.image_proj]
    exact mem_image_of_mem _ hz
  exact ⟨C.existsUnique_eventuallyEq_transition_action D hs hA.continuousAt hB.continuousAt he,
    C.pullback_eq_of_transition D hs hA.continuousAt hB he (fun g ↦ hη g _ hb)⟩

assert_no_sorry existsUnique_eventuallyEq_transition_action
assert_no_sorry pullback_eq_of_transition

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
