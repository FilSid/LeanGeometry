module

import LeanGeometry.Analysis.DiracRellich
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry MeasureTheory

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {f : E → ℂ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) (v : E) :
    (∫ x, ‖fderiv ℝ f x v‖ ^ 2 ∂μ) +
        (∫ x, ‖fderiv ℝ f x (Complex.I • v)‖ ^ 2 ∂μ) =
      4 * ∫ x, ‖wirtingerBar f x v‖ ^ 2 ∂μ :=
  integral_sq_norm_fderiv_add_rot_eq_four_integral_sq_norm_wirtingerBar hf hs v

example {ι : Type*} {n : ℕ} {μ : Measure (Fin n → ℂ)} [μ.IsAddHaarMeasure]
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) {f : ι → (Fin n → ℂ) → ℂ}
    (hf : ∀ j, ContDiff ℝ 2 (f j)) (hs : ∀ j, tsupport (f j) ⊆ K) {C D : ℝ}
    (hC : ∀ j, (∫ x, ‖f j x‖ ^ 2 ∂μ) ≤ C)
    (hD : ∀ j (i : Fin n), (∫ x, ‖wirtingerBar (f j) x (Pi.single i 1)‖ ^ 2 ∂μ) ≤ D) :
    ∃ hLp : ∀ j, MemLp (f j) 2 μ,
      TotallyBounded (Set.range fun j ↦ (hLp j).toLp (f j)) :=
  totallyBounded_range_toLp_of_wirtingerBar hK hf hs hC hD

example {ι : Type*} {K : Set (Fin 0 → ℂ)} (hK : IsCompact K)
    {f : ι → (Fin 0 → ℂ) → ℂ} (hf : ∀ j, ContDiff ℝ 2 (f j))
    (hs : ∀ j, tsupport (f j) ⊆ K) {C : ℝ}
    (hC : ∀ j, (∫ x, ‖f j x‖ ^ 2) ≤ C) :
    ∃ hLp : ∀ j, MemLp (f j) 2 volume,
      TotallyBounded (Set.range fun j ↦ (hLp j).toLp (f j)) :=
  totallyBounded_range_toLp_of_wirtingerBar hK hf hs hC (D := 0) (fun _ i ↦ Fin.elim0 i)

assert_no_sorry LeanGeometry.integral_sq_norm_fderiv_add_rot_eq_four_integral_sq_norm_wirtingerBar
assert_no_sorry LeanGeometry.totallyBounded_range_toLp_of_wirtingerBar
