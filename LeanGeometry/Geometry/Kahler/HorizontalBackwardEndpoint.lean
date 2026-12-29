module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardLength
public import LeanGeometry.Geometry.Kahler.GradientContinuation
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Global trajectories and backward limits of radial gradients

The exponential time estimate makes the trajectory Cauchy for every
filter on the time interval along which exponential time converges.
This gives both finite-time continuation and convergence to a zero
of the potential at negative infinity.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Manifold Set Filter
open scoped ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {γ : ℝ → X} {U : Set ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem exists_limit (hw : IsPositiveForm w) (hc : IsCompleteMetric w) (p : FunR)
    (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (hU : IsOpen U) (hI : OrdConnected U) (h₀ : 0 ∈ U)
    (hγ : hw.IsGradientCurveOn p γ U) {l : Filter ℝ} [l.NeBot] {r : ℝ}
    (hl : ∀ᶠ t in l, t ∈ U) (he : Tendsto Real.exp l (𝓝 r)) :
    ∃ y, Tendsto γ l (𝓝 y) := by
  obtain ⟨g,hg,hcomp⟩ := hc
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
  let : CompleteSpace X := hcomp
  let k := √(2 * p (γ 0))
  have hd : Tendsto (fun a : ℝ × ℝ ↦ ENNReal.ofReal (|Real.exp a.2 - Real.exp a.1| * k))
      (l ×ˢ l) (𝓝 0) := by
    have h : Tendsto (fun a : ℝ × ℝ ↦ Real.exp a.2 - Real.exp a.1) (l ×ˢ l) (𝓝 (r - r)) :=
      (he.comp tendsto_snd).sub (he.comp tendsto_fst)
    simpa only [sub_self, abs_zero, zero_mul, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (h.abs.mul_const k)
  apply cauchy_map_iff_exists_tendsto.mp
  rw [cauchy_map_iff', uniformity_basis_edist.tendsto_right_iff]
  intro ε hε
  filter_upwards [tendsto_fst.eventually hl, tendsto_snd.eventually hl,
    hd.eventually (gt_mem_nhds hε)] with a ha hb hab
  change edist (γ a.1) (γ a.2) < ε
  apply lt_of_le_of_lt _ hab
  rcases le_total a.1 a.2 with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact hw.edist_le_exp_sub_of_gradientSq p g hg hp hU hI h₀ hγ ha hb h
  · rw [edist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact hw.edist_le_exp_sub_of_gradientSq p g hg hp hU hI h₀ hγ hb ha h

/-- The real gradient of a potential with squared gradient twice its
value on a complete metric has trajectories defined for all times. -/
theorem IsPositiveForm.exists_global_gradient_curve_of_gradientSq (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn p γ univ := by
  apply hw.exists_global_gradient_curve_of_tendsto p x
  intro I η hI hC h₀ hη t ht
  have hne := mem_closure_iff_nhdsWithin_neBot.mp ht
  exact exists_limit hw hc p hp hI hC h₀ hη self_mem_nhdsWithin
    (Real.continuous_exp.continuousAt.mono_left nhdsWithin_le_nhds)

/-- Every such global trajectory converges to a point of the zero locus
as the flow time tends to negative infinity. -/
theorem IsPositiveForm.exists_tendsto_atBot_of_gradientSq (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (hγ : hw.IsGradientCurveOn p γ univ) :
    ∃ y, Tendsto γ atBot (𝓝 y) ∧ p y = 0 := by
  obtain ⟨y,hy⟩ := exists_limit hw hc p hp isOpen_univ ordConnected_univ (mem_univ _) hγ
    (Eventually.of_forall mem_univ) Real.tendsto_exp_atBot
  refine ⟨y,hy,tendsto_nhds_unique ((p.2.continuous.tendsto y).comp hy) ?_⟩
  have ht : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos zero_lt_two).mpr tendsto_id)
  have hlim := ht.mul_const (p (γ 0))
  rw [zero_mul] at hlim
  exact hlim.congr' (Eventually.of_forall fun t ↦
    (hw.potential_eq_exp_mul_of_gradientSq p hp isOpen_univ ordConnected_univ
      (mem_univ _) hγ (mem_univ t)).symm)

end LeanGeometry.Kahler
