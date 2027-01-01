module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLinePowerCurvature
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA
open scoped ContDiff Manifold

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
example :
    ∃ N : ℕ, 0 < N ∧ ∃ (hN : ∀ (p : L) (g : Circle), g • p = p → g ^ N = 1)
      (hcharts : ∀ x : L, Nonempty (hw.CircleQuotientChart u hgen t x)),
      let Z := hw.orbitLineBundleCore u hgen t hh hN hcharts
      let H := hw.orbitLineNormSq u hgen t hh hN hcharts
      ∀ x : L, ∃ C : hw.CircleQuotientChart u hgen t x, ∀ z ∈ C.U,
        deriv (fun r ↦ C.reducedForm r z) t =
          (N : ℝ)⁻¹ • (-localDDC (fun b : V ↦ Real.log (H
            ⟨C.proj b, (Z.localTriv ⟨x, C⟩).symm (C.proj b) 1⟩)) z) := by
  obtain ⟨N, hp, hN, hcharts, h⟩ :=
    hw.exists_orbitLineNormSq_curvature_eq_smul_deriv u hgen hs hh hf hm t hreg hc
  refine ⟨N, hp, hN, hcharts, ?_⟩
  intro Z H x
  obtain ⟨C, he⟩ := h x
  refine ⟨C, fun z hz ↦ ?_⟩
  rw [he z hz, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hp.ne' : (N : ℝ) ≠ 0)]

assert_no_sorry CircleQuotientChart.neg_localDDC_log_orbitLinePowerMetric_proj
assert_no_sorry CircleQuotientChart.neg_localDDC_log_orbitLinePowerMetric_proj_eq_smul_deriv
assert_no_sorry neg_localDDC_log_orbitLineNormSq_symm_proj_eq_smul_deriv
assert_no_sorry exists_orbitLineNormSq_curvature_eq_smul_deriv

end LeanGeometry.Kahler.IsPositiveForm
