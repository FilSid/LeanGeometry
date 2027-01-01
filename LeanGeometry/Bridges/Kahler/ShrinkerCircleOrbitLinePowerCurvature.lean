module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLineBundle
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciRestriction

/-! # Curvature of the descended power of the orbit line -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter
open scoped ContDiff Manifold Topology

section Power

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)

namespace CircleQuotientChart

/-- Pulling the powered squared frame norm back to the slice multiplies
the real Chern form by the exponent. -/
theorem neg_localDDC_log_orbitLinePowerMetric_proj (N : ℕ) {z : E} (hz : z ∈ C.U) :
    -localDDC (Real.log ∘ C.orbitLinePowerMetric N ∘ C.proj) z =
      (N : ℝ) • C.orbitLineCurvature z := by
  have he : Real.log ∘ C.orbitLinePowerMetric N ∘ C.proj =ᶠ[𝓝 z]
      (N : ℝ) • (Real.log ∘ C.orbitLineMetric) := by
    filter_upwards [C.isOpen_U.eventually_mem hz] with b hb
    simp only [Function.comp_apply, C.orbitLinePowerMetric_proj N hb, Real.log_pow,
      Pi.smul_apply, smul_eq_mul]
  rw [localDDC_congr he, orbitLineCurvature, smul_neg]
  exact congrArg Neg.neg (extDeriv_dC_smul _ _ _)

end CircleQuotientChart
end Power

section Variation

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin m → ℂ)

namespace CircleQuotientChart

/-- The height variation on a restricted chart gives the level derivative
in the curvature formula for every power. -/
theorem neg_localDDC_log_orbitLinePowerMetric_proj_eq_smul_deriv (N : ℕ)
    {z : E} (hz : z ∈ C.U) (hd : HasDerivAt (fun r ↦ C.reducedForm r z)
      ((2 : ℝ) • localDDC (fun b : E ↦ C.y (t, b)) z) t) :
    -localDDC (Real.log ∘ C.orbitLinePowerMetric N ∘ C.proj) z =
      (N : ℝ) • deriv (fun r ↦ C.reducedForm r z) t := by
  rw [C.neg_localDDC_log_orbitLinePowerMetric_proj N hz, C.orbitLineCurvature_eq, hd.deriv]
  rfl

end CircleQuotientChart

variable (hw u hgen t)
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      (fun b : X ↦ g • b))
    {N : ℕ} (hN : ∀ (p : hw.circleLevel u hgen t) (g : Circle), g • p = p → g ^ N = 1)
    (hcharts : ∀ x : hw.circleLevel u hgen t, Nonempty (hw.CircleQuotientChart u hgen t x))

local notation "Z" => (hw.orbitLineBundleCore u hgen t hh hN hcharts)

/-- Compute the curvature from the squared norm of the unit coordinate
in the actual trivialization of the descended bundle. -/
theorem neg_localDDC_log_orbitLineNormSq_symm_proj_eq_smul_deriv
    (i : Σ x : hw.circleLevel u hgen t, hw.CircleQuotientChart u hgen t x)
    {z : E} (hz : z ∈ i.2.U) (hd : HasDerivAt (fun r ↦ i.2.reducedForm r z)
      ((2 : ℝ) • localDDC (fun b : E ↦ i.2.y (t, b)) z) t) :
    -localDDC (fun b : E ↦ Real.log (hw.orbitLineNormSq u hgen t hh hN hcharts
      ⟨i.2.proj b, ((Z).localTriv i).symm (i.2.proj b) 1⟩)) z =
        (N : ℝ) • deriv (fun r ↦ i.2.reducedForm r z) t := by
  refine Eq.trans ?_ (i.2.neg_localDDC_log_orbitLinePowerMetric_proj_eq_smul_deriv N hz hd)
  apply congrArg Neg.neg
  apply localDDC_congr
  filter_upwards [i.2.isOpen_U.eventually_mem hz] with b hb
  rw [hw.orbitLineNormSq_symm_proj u hgen t hh hN hcharts i hb, norm_one, one_pow, mul_one,
    Function.comp_apply, Function.comp_apply, i.2.orbitLinePowerMetric_proj N hb]

end Variation

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] (hw : IsPositiveForm w)
    (u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    [T3Space X] [FaithfulSMul Circle X] [PreconnectedSpace X]
    {f : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ) u t)
    (hc : IsCompact {b | u b = t})

local notation "L" => (hw.circleLevel u hgen t)
local notation "V" => (Fin m → ℂ)

include hs hf hm hreg hc in
/-- A single positive exponent kills every stabilizer on the level. At each
orbit one can choose a chart on which the curvature of this same bundle
equals the exponent times the level derivative at every lift. -/
theorem exists_orbitLineNormSq_curvature_eq_smul_deriv :
    ∃ N : ℕ, 0 < N ∧ ∃ (hN : ∀ (p : L) (g : Circle), g • p = p → g ^ N = 1)
      (hcharts : ∀ x : L, Nonempty (hw.CircleQuotientChart u hgen t x)),
      let Z := hw.orbitLineBundleCore u hgen t hh hN hcharts
      let H := hw.orbitLineNormSq u hgen t hh hN hcharts
      ∀ x : L, ∃ C : hw.CircleQuotientChart u hgen t x, ∀ z ∈ C.U,
        -localDDC (fun b : V ↦ Real.log (H
          ⟨C.proj b, (Z.localTriv ⟨x, C⟩).symm (C.proj b) 1⟩)) z =
            (N : ℝ) • deriv (fun r ↦ C.reducedForm r z) t := by
  obtain ⟨N, hp, hN⟩ := hw.exists_pow_eq_one_circleLevel u hgen t hreg hc
  have hcharts := hw.nonempty_circleQuotientChart u hgen hh t hreg
  refine ⟨N, hp, hN, hcharts, ?_⟩
  intro Z H x
  obtain ⟨C, h⟩ := hw.exists_circleQuotientChart_reducedRicci u hgen hs hh hf hm t hreg x
  refine ⟨C, fun z hz ↦ ?_⟩
  exact hw.neg_localDDC_log_orbitLineNormSq_symm_proj_eq_smul_deriv u hgen t hh hN hcharts
    ⟨x, C⟩ hz (h z hz).1

end LeanGeometry.Kahler.IsPositiveForm
