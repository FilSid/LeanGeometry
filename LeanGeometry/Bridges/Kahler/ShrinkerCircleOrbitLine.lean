module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLineMetric
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleVariation
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Orbit line data on regular circle quotient charts

The standard character on the fibers makes the stabilizer action isometric.
The holomorphic multipliers intertwine the point stabilizers and identify
the two local metrics and curvature forms. At the chosen level, the real
curvature agrees with the variation of the reduced form near the chart center.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter MulAction KAWA
open scoped ContDiff Topology Manifold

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

/-- The finite action on the slice lifts by the standard character on
the component. It preserves the squared metric and the real curvature. -/
theorem orbitLine_invariant {z : E} (hz : z ∈ C.U) (h : H) :
    C.orbitLineMetric (C.ρ h z) = C.orbitLineMetric z ∧
      (∀ ξ : ℂ, C.orbitLineMetric (C.ρ h z) * ‖(h.val : ℂ) * ξ‖ ^ 2 =
        C.orbitLineMetric z * ‖ξ‖ ^ 2) ∧
      C.orbitLineCurvature z =
        (C.orbitLineCurvature (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ) := by
  have hm : C.orbitLineMetric (C.ρ h z) = C.orbitLineMetric z := by
    rw [orbitLineMetric, C.invariant_height z hz h, orbitLineMetric]
  refine ⟨hm, fun ξ ↦ by rw [hm, norm_mul, Circle.norm_coe, one_mul], ?_⟩
  let : SMul H E := (linearSliceAction C.ρ).toSMul
  have hd := ((C.ρ h).hasFDerivAt (x := z)).restrictScalars ℝ
  rw [← hd.fderiv]
  apply C.orbitLineCurvature_transition C (B := fun _ ↦ 0) hz (C.U.smul_mem' h hz)
    (C.ρ h).contDiff.contDiffAt contDiffAt_const
  filter_upwards [C.isOpen_U.eventually_mem hz] with a ha
  rw [Complex.zero_im, add_zero]
  exact C.invariant_height _ ha h

variable (D : hw.CircleQuotientChart u hgen t x')

/-- The component transformation on an actual overlap is compatible with
the real level representatives. It identifies the Hermitian metrics and
pulls back the second real Chern form to the first. -/
theorem eventually_orbitLine_transition {z v : E} {g : Circle}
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
        (D.orbitLineCurvature (A a)).compContinuousLinearMap (fderiv ℝ A a) := by
  have hl := C.level_of_transition D hz hv hg htr
  filter_upwards [hl.eventually_nhds, ha.eventually (by simp), hb.eventually (by simp)]
    with a he ha' hb'
  obtain ⟨hc, hd, hy, hσ, -⟩ := he.self_of_nhds
  exact ⟨hσ, orbitLineMultiplier_unit g (B a) _ _ hy,
    C.orbitLineMetric_transition D g (B a) hy,
    C.orbitLineCurvature_transition D hc hd (ha'.of_le (by simp)) (hb'.of_le (by simp))
      (he.mono fun _ h ↦ h.2.2.1)⟩

local notation "R" => (ContRepresentation.toRepresentation ℂ H E C.ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x'.val) E D.ρ)

/-- At a common quotient point there is a holomorphic change of transverse
coordinates and a nonvanishing holomorphic multiplier of fiber components.
They intertwine the two point stabilizers and preserve the Hermitian metric
and its curvature on one neighborhood. -/
theorem exists_orbitLine_transition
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
            ((φ h).val.val : ℂ) * (orbitLineMultiplier g (B a) * ξ) := by
  obtain ⟨g, A, B, φ, hg, haz, -, ha, hb, hφ, htr, hl⟩ :=
    C.exists_equivariant_transition D hh hz hv he
  have ha' := contMDiffAt_iff_contDiffAt.mp ha.contMDiffAt
  have hL := C.eventually_orbitLine_transition D hz hv hg ha' hb
    (htr.mono fun _ h ↦ h.2.2.2)
  refine ⟨g, A, B, φ, hg, haz, ha, hφ, ?_⟩
  filter_upwards [hl, hL, hb.eventually (by simp)] with a hl' hL' hb'
  obtain ⟨hc, hd, -, -, hp, -, hρ⟩ := hl'
  refine ⟨hc, hd, hp, contDiffAt_orbitLineMultiplier g hb', orbitLineMultiplier_ne_zero _ _,
    hL'.2.2.1, hL'.2.2.2, fun h ↦ ⟨(hρ h).1, fun ξ ↦ ?_⟩⟩
  rw [(hρ h).2, hφ h, mul_left_comm]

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

/-- The sign of the orbit line is fixed by the variation of the actual
reduced form in the level parameter, in the convention of Sun–Zhang (3.16). -/
theorem eventually_hasDerivAt_orbitLineCurvature [T3Space X] {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0) :
    ∀ᶠ z in 𝓝 (0 : V), HasDerivAt (fun r ↦ C.reducedForm r z) (C.orbitLineCurvature z) t := by
  have ht : Tendsto (fun z : V ↦ (t, z)) (𝓝 0) (𝓝 (t, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (C.eventually_hasDerivAt_reducedForm hs hhol hf hm)] with z hz
  rw [orbitLineCurvature_eq]
  exact hz

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
