module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedFormTransition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm

open Filter KAWA
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)

variable [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]

example (hw : IsPositiveForm w)
    (u : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (hh : ∀ g : Circle, ContMDiff M M ω fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (e : Chart n X) b, b ∈ e.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) e b v p = w.val e b ![v, p])
    {σ τ : E → X} {θ : E → ℝ} {t : ℝ}
    (e q : Chart n X) (he : σ z ∈ e.val.source) (hq : τ z ∈ q.val.source)
    (hc : ContinuousAt σ z) (hs : DifferentiableAt ℝ (e.val ∘ σ) z)
    (hθ : DifferentiableAt ℝ θ z) (ht : ∀ᶠ a in 𝓝 z, u (τ a) = t)
    (heq : ∀ᶠ a in 𝓝 z, τ a = Circle.exp (θ a) • σ a) (v p : E) :
    w.val e (e.val (σ z)) ![fderiv ℝ (e.val ∘ σ) z v, fderiv ℝ (e.val ∘ σ) z p] =
    w.val q (q.val (τ z)) ![fderiv ℝ (q.val ∘ τ) z v, fderiv ℝ (q.val ∘ τ) z p] :=
  hw.chartPairing_eq_of_circle_rotation u hgen hh hp e q he hq hc hs hθ ht heq v p

assert_no_sorry chartPairing_eq_of_circle_rotation

end LeanGeometry.Kahler.IsPositiveForm

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set KAWA IsManifold MulAction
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
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)

example (z : E) :
    C.sectionPairing z = (w.val C.q (C.q.val (C.σ z).val)).compContinuousLinearMap
      (fderiv ℝ (fun a ↦ C.q.val (C.σ a).val) z) := rfl

example {z : E} (hz : z ∈ C.U) : (C.σ z).val ∈ C.q.val.source :=
  C.σ_mem_source hz

example {z : E} (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (fun a ↦ C.q.val (C.σ a).val) z :=
  C.contDiffAt_section hz

variable [T2Space X] (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart n X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

example {z : E} {A : E → E} {θ : E → ℝ}
    (hz : z ∈ C.U) (ha : A z ∈ D.U) (hA : DifferentiableAt ℝ A z)
    (hθ : DifferentiableAt ℝ θ z)
    (he : ∀ᶠ a in 𝓝 z, D.σ (A a) = Circle.exp (θ a) • C.σ a) :
    C.sectionPairing z = (D.sectionPairing (A z)).compContinuousLinearMap (fderiv ℝ A z) :=
  C.sectionPairing_eq_of_rotation D hh hp hz ha hA hθ he

example {z v : E} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    {A : E → E} {B : E → ℂ} (ha : ContDiffAt ℂ ω A z) (hb : ContDiffAt ℂ ω B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) :
    ∀ᶠ a in 𝓝 z,
      C.sectionPairing a = (D.sectionPairing (A a)).compContinuousLinearMap (fderiv ℝ A a) :=
  C.eventually_sectionPairing_transition D hh hp hz hv hg ha hb htr

example {z v : E} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    {A : E → E} {B : E → ℂ} (ha : ContDiffAt ℂ ω A z) (hb : ContDiffAt ℂ ω B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) (a b : E) :
    C.sectionPairing z ![a, b] =
      D.sectionPairing (A z) ![fderiv ℂ A z a, fderiv ℂ A z b] :=
  C.sectionPairing_transition D hh hp hz hv hg ha hb htr a b

example {z : E} (hz : z ∈ C.U) (h : stabilizer Circle x.val) :
    C.sectionPairing z =
      (C.sectionPairing (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ) :=
  C.sectionPairing_invariant hh hp hz h

assert_no_sorry sectionPairing
assert_no_sorry σ_mem_source
assert_no_sorry contDiffAt_section
assert_no_sorry sectionPairing_eq_of_rotation
assert_no_sorry eventually_sectionPairing_transition
assert_no_sorry sectionPairing_transition
assert_no_sorry sectionPairing_invariant

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set KAWA MulAction
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin m → ℂ)

example {z : E} (hz : z ∈ C.U) :
    C.sectionPairing z = C.reducedForm t z :=
  C.sectionPairing_eq_reducedForm hz

variable [T2Space X] (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

example {z v : E} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    {A : E → E} {B : E → ℂ} (ha : ContDiffAt ℂ ω A z) (hb : ContDiffAt ℂ ω B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) :
    ∀ᶠ a in 𝓝 z,
      C.reducedForm t a = (D.reducedForm t (A a)).compContinuousLinearMap (fderiv ℝ A a) :=
  C.eventually_reducedForm_transition D hh hp hz hv hg ha hb htr

example {z : E} (hz : z ∈ C.U) (h : stabilizer Circle x.val) :
    C.reducedForm t z =
      (C.reducedForm t (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ) :=
  C.reducedForm_invariant hh hp hz h

-- Start at two lifts of the same point of the actual circle quotient.
-- The same holomorphic transition identifies projections and reduced forms
-- near the marked lifts, regardless of the order of their stabilizers.
example {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    ∃ A : E → E, A z = v ∧ IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z ∧
      ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
        C.reducedForm t a = (D.reducedForm t (A a)).compContinuousLinearMap (fderiv ℝ A a) := by
  obtain ⟨g, A, B, _, hg, haz, -, ha, hb, -, ht, hl⟩ :=
    C.exists_equivariant_transition D hh hz hv he
  have hr := C.eventually_reducedForm_transition D hh hp hz hv hg
    (contMDiffAt_iff_contDiffAt.mp ha.contMDiffAt) hb (ht.mono fun _ h ↦ h.2.2.2)
  refine ⟨A, haz, ha, ?_⟩
  filter_upwards [hl, hr] with a h h'
  exact ⟨h.1, h.2.1, h.2.2.2.2.1, h'⟩

assert_no_sorry sectionPairing_eq_reducedForm
assert_no_sorry eventually_reducedForm_transition
assert_no_sorry reducedForm_invariant

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
