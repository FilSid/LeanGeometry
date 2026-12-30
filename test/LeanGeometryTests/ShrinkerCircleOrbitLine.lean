module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLine
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Ring

/-! Check the characters, local metrics, curvature and compatibility
of the derivatives of two reduced form families at one orbit. -/

open KAWA Filter Complex MulAction LeanGeometry.Kahler
open LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
open scoped Topology ContDiff Manifold

example (g : Circle) (b : ℂ) : orbitLineMultiplier g b = (g : ℂ) * exp (-I * b) := rfl

example (g : Circle) (b : ℂ) :
    orbitLineMultiplier g b ≠ 0 :=
  orbitLineMultiplier_ne_zero g b

example (g : Circle) :
    orbitLineMultiplier g 0 = g :=
  orbitLineMultiplier_zero g

example {m : ℕ} (g : Circle)
    {B : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ} (hB : ContDiffAt ℂ ω B z) :
    ContDiffAt ℂ ω (fun a ↦ orbitLineMultiplier g (B a)) z :=
  contDiffAt_orbitLineMultiplier g hB

example (g : Circle) (b : ℂ) (y y' : ℝ)
    (h : y' = y + b.im) (ξ : ℂ) :
    (g : ℂ) * ((Real.exp (-y) : ℂ) * ξ) =
      (Circle.exp b.re : ℂ) * ((Real.exp (-y') : ℂ) * (orbitLineMultiplier g b * ξ)) :=
  orbitLineMultiplier_unit g b y y' h ξ

example (g : Circle) (b : ℂ) :
    ‖orbitLineMultiplier g b‖ = Real.exp b.im :=
  norm_orbitLineMultiplier g b

example {m : ℕ} {B : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hB : ContDiffAt ℂ 2 B z) :
    localDDC (fun a ↦ (B a).im) z = 0 :=
  localDDC_im_eq_zero hB

section Charts

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "K" => 𝓘(ℂ, E)

example (z : E) : C.orbitLineMetric z = Real.exp (-2 * C.y (t, z)) := rfl

example (z : E) : C.orbitLineCurvature z = -localDDC (Real.log ∘ C.orbitLineMetric) z := rfl

example (z : E) : 0 < C.orbitLineMetric z :=
  C.orbitLineMetric_pos z

example {z : E} (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ C.orbitLineMetric z :=
  C.orbitLineMetric_contDiffAt hz

example (z : E) :
    C.orbitLineCurvature z = (2 : ℝ) • localDDC (fun a ↦ C.y (t, a)) z :=
  C.orbitLineCurvature_eq z

example {z : E} (hz : z ∈ C.U) (h : H) :
    C.orbitLineMetric (C.ρ h z) = C.orbitLineMetric z ∧
      (∀ ξ : ℂ, C.orbitLineMetric (C.ρ h z) * ‖(h.val : ℂ) * ξ‖ ^ 2 =
        C.orbitLineMetric z * ‖ξ‖ ^ 2) ∧
      C.orbitLineCurvature z =
        (C.orbitLineCurvature (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ) :=
  C.orbitLine_invariant hz h

variable (D : hw.CircleQuotientChart u hgen t x')

example (g : Circle) (b : ℂ) {z v : E}
    (h : D.y (t, v) = C.y (t, z) + b.im) :
    C.orbitLineMetric z = ‖orbitLineMultiplier g b‖ ^ 2 * D.orbitLineMetric v :=
  C.orbitLineMetric_transition D g b h

example {z : E} {A : E → E} {B : E → ℂ}
    (hz : z ∈ C.U) (hv : A z ∈ D.U) (hA : ContDiffAt ℂ 2 A z) (hB : ContDiffAt ℂ 2 B z)
    (he : ∀ᶠ a in 𝓝 z, D.y (t, A a) = C.y (t, a) + (B a).im) :
    C.orbitLineCurvature z =
      (D.orbitLineCurvature (A z)).compContinuousLinearMap (fderiv ℝ A z) :=
  C.orbitLineCurvature_transition D hz hv hA hB he

example {z v : E} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    {A : E → E} {B : E → ℂ} (ha : ContDiffAt ℂ ω A z) (hb : ContDiffAt ℂ ω B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) :
    ∀ᶠ a in 𝓝 z, g • C.σ a = Circle.exp (B a).re • D.σ (A a) ∧
      (∀ ξ : ℂ, (g : ℂ) * ((Real.exp (-C.y (t, a)) : ℂ) * ξ) =
        (Circle.exp (B a).re : ℂ) *
          ((Real.exp (-D.y (t, A a)) : ℂ) * (orbitLineMultiplier g (B a) * ξ))) ∧
      C.orbitLineMetric a = ‖orbitLineMultiplier g (B a)‖ ^ 2 * D.orbitLineMetric (A a) ∧
      C.orbitLineCurvature a =
        (D.orbitLineCurvature (A a)).compContinuousLinearMap (fderiv ℝ A a) :=
  C.eventually_orbitLine_transition D hz hv hg ha hb htr

local notation "R" => (ContRepresentation.toRepresentation ℂ H E C.ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x'.val) E D.ρ)

example
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ g • y))
    {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    ∃ (g : Circle) (A : E → E) (B : E → ℂ) (φ : (R).stabilizer z ≃* (S).stabilizer v),
      g • C.σ z = D.σ v ∧ A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧
      (∀ h, (φ h).val.val = h.val.val) ∧
      ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
        ContDiffAt ℂ ω (fun b ↦ orbitLineMultiplier g (B b)) a ∧
        orbitLineMultiplier g (B a) ≠ 0 ∧
        C.orbitLineMetric a = ‖orbitLineMultiplier g (B a)‖ ^ 2 * D.orbitLineMetric (A a) ∧
        C.orbitLineCurvature a =
          (D.orbitLineCurvature (A a)).compContinuousLinearMap (fderiv ℝ A a) ∧
        ∀ h : (R).stabilizer z, A (C.ρ h.val a) = D.ρ (φ h).val (A a) ∧
          ∀ ξ : ℂ, orbitLineMultiplier g (B (C.ρ h.val a)) * ((h.val.val : ℂ) * ξ) =
            ((φ h).val.val : ℂ) * (orbitLineMultiplier g (B a) * ξ) :=
  C.exists_orbitLine_transition D hh hz hv he

end Charts
variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "M" => 𝓘(ℂ, W)
local notation "FunR" => C^∞⟮𝓘(ℝ, W), X; ℝ⟯

example [T3Space X] {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0) :
    ∀ᶠ z in 𝓝 (0 : V), HasDerivAt (fun r ↦ C.reducedForm r z) (C.orbitLineCurvature z) t :=
  C.eventually_hasDerivAt_orbitLineCurvature hs hhol hf hm

-- The line metrics and the variations agree on representatives of a
-- common orbit, including charts with nontrivial finite stabilizers.
example [T3Space X] {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)
    {x' : hw.circleLevel u hgen t} (D : hw.CircleQuotientChart u hgen t x')
    {g : Circle} (hg : g • x = x') :
    ∃ (A : V → V) (P : V → ℂ), A 0 = 0 ∧ IsLocalDiffeomorphAt 𝓘(ℂ, V) 𝓘(ℂ, V) ω A 0 ∧
      ∀ᶠ z in 𝓝 (0 : V), C.proj z = D.proj (A z) ∧ ContDiffAt ℂ ω P z ∧ P z ≠ 0 ∧
        (∀ ξ : ℂ, C.orbitLineMetric z * ‖ξ‖ ^ 2 =
          D.orbitLineMetric (A z) * ‖P z * ξ‖ ^ 2) ∧
        deriv (fun r ↦ C.reducedForm r z) t =
          (deriv (fun r ↦ D.reducedForm r (A z)) t).compContinuousLinearMap (fderiv ℝ A z) := by
  have he : C.proj 0 = D.proj 0 := by
    apply Eq.symm
    apply Quotient.sound
    apply orbitRel_apply.mpr
    exact ⟨g, by simpa only [C.σ_zero, D.σ_zero] using hg⟩
  obtain ⟨k, A, B, φ, -, h0, hA, -, htr⟩ :=
    C.exists_orbitLine_transition D hhol C.zero_mem_U D.zero_mem_U he
  have ht : Tendsto A (𝓝 0) (𝓝 0) := by
    simpa only [h0] using hA.contMDiffAt.continuousAt.tendsto
  have hC := C.eventually_hasDerivAt_orbitLineCurvature hs hhol hf hm
  have hD := D.eventually_hasDerivAt_orbitLineCurvature hs hhol hf hm
  refine ⟨A, fun z ↦ orbitLineMultiplier k (B z), h0, hA, ?_⟩
  filter_upwards [htr, hC, ht.eventually hD] with z hz hc hd
  obtain ⟨-, -, hp, hh, hn, hM, hK, -⟩ := hz
  refine ⟨hp, hh, hn, ?_, ?_⟩
  · intro ξ
    rw [hM, norm_mul, mul_pow]
    ring
  · rw [hc.deriv, hd.deriv]
    exact hK

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineMultiplier
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineMultiplier_ne_zero
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineMultiplier_zero
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.contDiffAt_orbitLineMultiplier
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineMultiplier_unit
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.norm_orbitLineMultiplier
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.localDDC_im_eq_zero
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineMetric
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineCurvature
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineMetric_pos
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineMetric_contDiffAt
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineCurvature_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLine_invariant
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineMetric_transition
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineCurvature_transition
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.eventually_orbitLine_transition
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_orbitLine_transition
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.eventually_hasDerivAt_orbitLineCurvature
