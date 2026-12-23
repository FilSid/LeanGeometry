module
import LeanGeometry.Compat.Varifold.Stationary
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Compat LeanGeometry.GMT LeanGeometry.GMT.Varifold
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ} {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}
  {x : E} {r s R : ℝ}

-- No domain predicate or geometric regularity is required for the formal identities.
example : varifoldVolumeRatio m (toPaperLib V) x =
    fun ρ : ℝ ↦ V.map Prod.fst (ball x ρ) /
      (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * ENNReal.ofReal (ρ ^ m)) :=
  toPaperLib_volumeRatio V x

example : varifoldLowerDensity m (toPaperLib V) x =
    liminf (fun ρ : ℝ ↦ V.map Prod.fst (ball x ρ) /
      (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * ENNReal.ofReal (ρ ^ m))) (𝓝[>] 0) :=
  toPaperLib_lowerDensity V x

example [OpensMeasurableSpace E] (h : IsStationaryOn U V) :
    IsStationaryVarifoldOn m U (toPaperLib V) :=
  toPaperLib_stationary h

-- Reflection recovers the local measure requirements too.
example [OpensMeasurableSpace E] (h : IsStationaryVarifoldOn m U (toPaperLib V)) :
    IsOn U V ∧ (∀ ⦃X : E → E⦄, IsTestFieldOn U X → firstVariation V X = 0) :=
  toPaperLib_stationary_iff.mp h

variable [BorelSpace E]

example (h : IsStationaryOn U V) (hb : closedBall x R ⊆ U)
    (hr : 0 < r) (hrs : r ≤ s) (hs : s < R) :
    massRatio m (weight V) x r ≤ massRatio m (weight V) x s :=
  monotoneOn_massRatio_of_stationary h hb ⟨hr, hrs.trans_lt hs⟩ ⟨hr.trans_le hrs, hs⟩ hrs

-- The density asserted finite is the very value attained as the positive-radius limit.
example (h : IsStationaryOn U V) (hx : x ∈ U) :
    ∃ d : ℝ≥0∞, d < ⊤ ∧ d = lowerDensity m (weight V) x ∧ d = upperDensity m (weight V) x ∧
      Tendsto (massRatio m (weight V) x) (𝓝[>] 0) (𝓝 d) :=
  ⟨lowerDensity m (weight V) x, lowerDensity_lt_top_of_stationary h hx, rfl,
    (hasDensityAt_of_stationary h hx).upperDensity_eq.symm, hasDensityAt_of_stationary h hx⟩

-- For a positive-dimensional atom the mass ratio falls strictly as the radius increases.
-- Thus even a genuine general varifold on the whole space cannot always be stationary.
example (P : OpenGA.Grassmannian E m) (x : E) (hm : 0 < m) :
    IsVarifoldOn m univ (toPaperLib (Measure.dirac (x, P))) ∧
    ¬ IsStationaryVarifoldOn m univ (toPaperLib (Measure.dirac (x, P))) := by
  constructor
  · rw [toPaperLib, Measure.map_dirac' measurable_position_projection]
    exact (isVarifoldOn_dirac isOpen_univ (mem_univ x) (projectionGrassmannianEquiv E m P).property).1
  intro h
  have hmono := monotoneOn_massRatio_of_stationary (toPaperLib_stationary_iff.mp h)
    (subset_univ (closedBall x 3))
  have hle := hmono (show (1 : ℝ) ∈ Ioo 0 3 by norm_num)
    (show (2 : ℝ) ∈ Ioo 0 3 by norm_num) (by norm_num)
  rw [weight, Measure.map_dirac' measurable_fst] at hle
  change massRatio m (Measure.dirac x) x 1 ≤ massRatio m (Measure.dirac x) x 2 at hle
  rw [massRatio, massRatio, Measure.dirac_apply_of_mem (mem_ball_self one_pos),
    Measure.dirac_apply_of_mem (mem_ball_self (by norm_num : (0 : ℝ) < 2)), one_div, one_div] at hle
  refine (not_lt_of_ge hle) (ENNReal.inv_strictAnti ?_)
  apply ENNReal.mul_lt_mul_right (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  rw [ENNReal.ofReal_lt_ofReal_iff (pow_pos (by norm_num : (0 : ℝ) < 2) m), one_pow]
  exact one_lt_pow₀ (by norm_num) hm.ne'

assert_no_sorry LeanGeometry.Compat.toPaperLib_volumeRatio
assert_no_sorry LeanGeometry.Compat.toPaperLib_lowerDensity
assert_no_sorry LeanGeometry.Compat.toPaperLib_stationary
assert_no_sorry LeanGeometry.Compat.toPaperLib_stationary_iff
assert_no_sorry LeanGeometry.Compat.monotoneOn_massRatio_of_stationary
assert_no_sorry LeanGeometry.Compat.hasDensityAt_of_stationary
assert_no_sorry LeanGeometry.Compat.lowerDensity_lt_top_of_stationary
#print axioms LeanGeometry.Compat.toPaperLib_volumeRatio
#print axioms LeanGeometry.Compat.toPaperLib_lowerDensity
#print axioms LeanGeometry.Compat.toPaperLib_stationary
#print axioms LeanGeometry.Compat.toPaperLib_stationary_iff
#print axioms LeanGeometry.Compat.monotoneOn_massRatio_of_stationary
#print axioms LeanGeometry.Compat.hasDensityAt_of_stationary
#print axioms LeanGeometry.Compat.lowerDensity_lt_top_of_stationary
