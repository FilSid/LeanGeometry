module

public import LeanGeometry.Geometry.Kahler.GradientPairing
public import LeanGeometry.Geometry.Kahler.ConeCutoff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Local gradient energy from compactly supported smooth tests

Use the test χ² u in Xu–Zhang §4. The uniform energy bound for the
cutoffs includes their transition away from the sublevel. Only pointwise
convergence to one on the smaller sublevel is needed here.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The gradient pairing vanishes off the closed support of its first argument. -/
theorem gradientPair_hasCompactSupport (hw : IsPositiveForm w) (p q : FunR)
    (hp : HasCompactSupport p) : HasCompactSupport (hw.gradientPair p q) := by
  refine HasCompactSupport.intro' hp.isCompact (isClosed_tsupport _) ?_
  intro x hx
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have ht := (e.val.continuousAt_symm (e.val.map_source he)).tendsto
  rw [e.val.left_inv he] at ht
  have hzero : p ∘ e.val.symm =ᶠ[𝓝 (e.val x)] Function.const V (0 : ℝ) :=
    ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)
  change fderiv ℝ (p ∘ e.val.symm) (e.val x) (hw.chartGradient q e (e.val x)) = 0
  rw [hzero.fderiv_eq, fderiv_const]
  rfl

/-- A compactly supported smooth cutoff has compactly supported energy. -/
theorem gradientSq_hasCompactSupport (hw : IsPositiveForm w) (p : FunR)
    (hp : HasCompactSupport p) : HasCompactSupport (hw.gradientSq p) := by
  rw [← show hw.gradientPair p p = hw.gradientSq p from funext (hw.gradientPair_self p)]
  exact hw.gradientPair_hasCompactSupport p p hp

/-- Product rule in the first argument of the real gradient pairing. -/
theorem gradientPair_mul_left (hw : IsPositiveForm w) (p q r : FunR) (x : X) :
    hw.gradientPair (p * q) r x = p x * hw.gradientPair q r x + q x * hw.gradientPair p r x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have he : (p * q) ∘ e.val.symm = (p ∘ e.val.symm) * (q ∘ e.val.symm) := rfl
  change fderiv ℝ ((p * q) ∘ e.val.symm) (e.val x) (hw.chartGradient r e (e.val x)) = _
  rw [he, fderiv_mul ((smooth_in_chart p e hz).differentiableAt (by simp))
    ((smooth_in_chart q e hz).differentiableAt (by simp))]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp_apply,
    e.val.left_inv hx]
  rfl

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Recover finite energy of `u` on a sublevel from the weak equation
`Δ_f u = d` for compactly supported smooth tests. A bound on `|u|` is
only used on the larger sublevel containing the cutoff supports. -/
theorem integrableOn_gradientSq_of_cutoffs (hw : IsPositiveForm w) (f u : FunR)
    {b B C M d : ℝ} (hu : ∀ x, f x ≤ B → |u x| ≤ C) (χ : ℕ → FunR)
    (hc : ∀ j, HasCompactSupport (χ j)) (hχ : ∀ j x, χ j x ∈ Icc (0 : ℝ) 1)
    (hs : ∀ j x, χ j x ≠ 0 → f x ≤ B)
    (hl : ∀ x, f x ≤ b → Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hM : ∀ j, (∫ x, hw.gradientSq (χ j) x ∂μ) ≤ M)
    (htest : ∀ T : FunR, HasCompactSupport T →
      (∫ x, T x * d + hw.gradientPair T u x ∂μ) = 0) :
    IntegrableOn (hw.gradientSq u) {x | f x ≤ b} μ := by
  let K := {x | f x ≤ B}
  let D := K.indicator (fun x ↦ u x * d)
  let E := fun j x ↦ χ j x * u x * hw.gradientPair (χ j) u x
  have hK : MeasurableSet K := measurableSet_le f.contMDiff.continuous.measurable measurable_const
  have hD : Integrable D μ := by
    refine (integrable_indicator_iff hK).mpr (IntegrableOn.of_bound (measure_lt_top _ _)
      (u.contMDiff.continuous.mul continuous_const).aestronglyMeasurable (C * |d|) ?_)
    filter_upwards [ae_restrict_mem hK] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hu x hx) (abs_nonneg _)
  have hG (j : ℕ) : Integrable (hw.gradientSq (χ j)) μ :=
    (hw.gradientSq_continuous (χ j)).integrable_of_hasCompactSupport
      (hw.gradientSq_hasCompactSupport (χ j) (hc j))
  refine integrableOn_of_cutoff_energy (χ := fun j x ↦ χ j x) (E := E)
    (B := fun j x ↦ C ^ 2 * hw.gradientSq (χ j) x) (C := C ^ 2 * M)
    (Eventually.of_forall (hw.gradientSq_nonneg u)) hD
    (fun j ↦ Eventually.of_forall (hχ j)) ?_ (fun j ↦ (hG j).const_mul (C ^ 2))
    (fun j ↦ Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hw.gradientSq_nonneg (χ j) x))
    ?_ ?_ ?_ ?_
  · have hb := measurableSet_le f.contMDiff.continuous.measurable (measurable_const (a := b))
    exact (ae_restrict_mem hb).mono hl
  · intro j
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM j) (sq_nonneg _)
  · intro j
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : χ j x = 0
    · simp [E, hx]
    have hu' : u x ^ 2 ≤ C ^ 2 := sq_le_sq.mpr ((hu x (hs j x hx)).trans (le_abs_self _))
    have hp := mul_le_mul hu' (hw.gradientPair_sq_le (χ j) u x) (sq_nonneg _) (sq_nonneg _)
    unfold E
    rw [mul_pow, mul_pow, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq ?_
    ring
  · intro j
    apply (((χ j).contMDiff.continuous.pow 2).mul
      (hw.gradientSq_continuous u)).integrable_of_hasCompactSupport
    exact (hc j).mono fun x hx hzero ↦ hx (by simp [hzero])
  · intro j
    let T : FunR := χ j * χ j * u
    have hT : HasCompactSupport T := (hc j).mono fun x hx hzero ↦
      hx (by change χ j x * χ j x * u x = 0; rw [hzero, zero_mul, zero_mul])
    have he : (fun x ↦ χ j x ^ 2 * hw.gradientSq u x + χ j x ^ 2 * D x + 2 * E j x) =
        fun x ↦ T x * d + hw.gradientPair T u x := by
      funext x
      have hd : χ j x ^ 2 * D x = χ j x ^ 2 * (u x * d) := by
        by_cases hx : χ j x = 0
        · simp [hx]
        · rw [show D x = u x * d from indicator_of_mem (hs j x hx) _]
      rw [hd, show hw.gradientPair T u x = _ from hw.gradientPair_mul_left (χ j * χ j) u u x,
        hw.gradientPair_mul_left, hw.gradientPair_self]
      change _ + _ + 2 * (χ j x * u x * hw.gradientPair (χ j) u x) =
        χ j x * χ j x * u x * d + (χ j x * χ j x * hw.gradientSq u x + _)
      ring
    rw [he]
    exact ⟨((T.contMDiff.continuous.mul continuous_const).integrable_of_hasCompactSupport
      hT.mul_right).add ((hw.gradientPair_continuous T u).integrable_of_hasCompactSupport
        (hw.gradientPair_hasCompactSupport T u hT)), htest T hT⟩

end LeanGeometry.Kahler.IsPositiveForm
