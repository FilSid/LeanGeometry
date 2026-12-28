module

public import LeanGeometry.Bridges.Kahler.PrimitiveWeakLevi
public import LeanGeometry.Geometry.Kahler.ChartRepresentative
public import LeanGeometry.Geometry.Kahler.FlowPairing
public import Mathlib.Analysis.SpecialFunctions.Exp
import LeanGeometry.Bridges.Kahler.LeviCoordinates
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! # The rescaled metric limit as a weak complex Hessian

Transfer the primitive identity to Euclidean charts and test in each
complex line. Pointwise monotonicity of the rescaled forms supplies
the domination needed for the distributional limit.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory TopologicalSpace Set KAWA Real
open scoped Distributions Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n

/-- The decreasing limit of the rescaled pullbacks on a complex line
is nonnegative, is bounded above by the original metric, and represents
the weak Levi form of the limit of the primitives on that line. -/
theorem weakLevi_limit_of_rescaled_pullback (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop)
    (e : Chart n X) (v : V)
    (hd : ∀ (s : ℝ) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧
        exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v) =
          exp (-2 * a * s) * w.val e z ![v,Complex.I • v] +
            localDDC (U s ∘ e.val.symm) z ![v,Complex.I • v])
    (hm : ∀ z, z ∈ e.val.target →
      let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t) :
    let D := potentialDomain e ⊤
    let H (t : ℝ) (y : E) := exp (-2 * a * t) *
      pullbackPairing w (Φ t) e ((euclideanModelEquiv n).symm y) v (Complex.I • v)
    let A := fun y ↦ ⨅ t, H t y
    (∀ y ∈ D, 0 ≤ A y ∧ A y ≤ w.val e ((euclideanModelEquiv n).symm y) ![v,Complex.I • v] ∧
      Tendsto (fun t ↦ H t y) atTop (𝓝 (A y))) ∧
      LocallyIntegrableOn A D volume ∧ ∀ η : 𝓓(D, ℝ),
        (∫ y, weakLevi η (q v) y * g ((euclideanChart e).symm y)) = ∫ y, η y * A y := by
  intro D H A
  let M := fun y : E ↦ w.val e ((euclideanModelEquiv n).symm y) ![v,Complex.I • v]
  let P := fun s ↦ U s ∘ (euclideanChart e).symm
  have hz (y : E) (hy : y ∈ D) : (euclideanModelEquiv n).symm y ∈ e.val.target := hy.1
  have hM : ContinuousOn M D := by
    let L := ContinuousAlternatingMap.apply ℝ V ℝ ![v,Complex.I • v]
    intro y hy
    exact (L.continuous.continuousAt.comp (((w.property.2.1 e _ (hz y hy)).1.continuousAt).comp
      (euclideanModelEquiv n).symm.continuous.continuousAt)).continuousWithinAt
  have h0 (y : E) (hy : y ∈ D) : H 0 y = M y := by
    simp only [H, M, mul_zero, exp_zero, one_mul, pullbackPairing_zero w Φ e (hz y hy)]
  have hl (y : E) (hy : y ∈ D) : Tendsto (fun t ↦ H t y) atTop (𝓝 (A y)) := by
    have h := hm _ (hz y hy)
    refine tendsto_atTop_ciInf h.1 ⟨0,?_⟩
    rintro _ ⟨t,rfl⟩
    exact h.2 t
  have hP (s : ℝ) : ContDiffOn ℝ 2 (P s) D := by
    intro y hy
    exact ((hd s _ (hz y hy)).1.comp y
      (euclideanModelEquiv n).symm.contDiff.contDiffAt).contDiffWithinAt
  have he (s : ℝ) (y : E) (hy : y ∈ D) :
      weakLevi (P s) (q v) y = H s y - exp (-2 * a * s) * M y := by
    obtain ⟨h,h'⟩ := hd s _ (hz y hy)
    have hL := weakLevi_coordinates h v
    rw [(euclideanModelEquiv n).apply_symm_apply] at hL
    exact hL.trans (eq_sub_of_add_eq' h'.symm)
  constructor
  · intro y hy
    refine ⟨le_ciInf (hm _ (hz y hy)).2, ?_, hl y hy⟩
    exact ((hm _ (hz y hy)).1.le_of_tendsto (hl y hy) 0).trans (h0 y hy).le
  have hp : TendstoLocallyUniformlyOn P (g ∘ (euclideanChart e).symm) atTop D :=
    (hU.tendstoLocallyUniformlyOn (s := univ)).comp _ (mapsTo_univ _ _)
      ((euclideanChart e).continuousOn_symm.mono fun _ hy ↦ hy.1)
  refine integral_weakLevi_mul_eq_of_tendsto _ hP hp hM ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    intro y hy
    have hn : 0 ≤ M y := (h0 y hy) ▸ (hm _ (hz y hy)).2 0
    have h1 : H t y ≤ M y := ((hm _ (hz y hy)).1 ht).trans (h0 y hy).le
    have h2 : exp (-2 * a * t) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le) ht)
    have h3 : exp (-2 * a * t) * M y ≤ M y := mul_le_of_le_one_left hn h2
    have h4 : 0 ≤ H t y := (hm _ (hz y hy)).2 t
    rw [he t y hy, abs_le]
    exact ⟨by linarith, (sub_le_self _ (mul_nonneg (exp_pos _).le hn)).trans h1⟩
  intro y hy
  have hexp : Tendsto (fun t : ℝ ↦ exp (-2 * a * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two ha) tendsto_id)
  have h := (hl y hy).sub (hexp.mul_const (M y))
  rw [zero_mul, sub_zero] at h
  exact h.congr fun t ↦ (he t y hy).symm

end LeanGeometry.Kahler
