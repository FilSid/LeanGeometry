module

public import LeanGeometry.GMT.QValued.DLSRollLocal
import LeanGeometry.GMT.QValued.DLSDenseGradientLimit

/-! # Removability of the point in the metric domination argument -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔹c" => closedBall (0:X) 1
local notation "μ" => volume.restrict 𝔹

variable {M : Type*} [MetricSpace M] [SeparableSpace M]
  {V : Source 2 → M} {u : Source 2 → ℝ} {b : Fin 2 → Source 2 → ℝ}


private def pinch (c ε t : ℝ) := max (t-ε) (min (t+ε) c)

private theorem pinch_lip (c ε : ℝ) : LipschitzWith 1 (pinch c ε) := by
  have h : LipschitzWith 1 (fun t : ℝ => t - ε) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_sub_right,NNReal.coe_one,one_mul]
  have h' : LipschitzWith 1 (fun t : ℝ => t + ε) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_add_right,NNReal.coe_one,one_mul]
  simpa only [max_eq_left zero_le_one,max_self] using! h.max (h'.min (LipschitzWith.const c))

/-- Truncate the scalar test near its central value. This makes it
constant on a neighborhood of the missing point without enlarging any
of the derivative bounds. Then pass to the limit in the weak equation. -/
theorem dls_scalar_bound_of_punctured (hb : ∀ j, MemLp (b j) 2 μ)
    (hV : ∀ a, DLSScalarBound 𝒟 2 (fun z => dist (V z) a) b)
    (hc : ContinuousOn u 𝔹c)
    (h : ∀ x ∈ 𝔹c, x ≠ 0 → ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W ∩ 𝔹, ∀ z ∈ W ∩ 𝔹, dist (u y) (u z) ≤ dist (V y) (V z)) :
    DLSScalarBound 𝒟 2 u b := by
  let ε (i : ℕ) := 1 / ((i:ℝ) + 1)
  let w (i : ℕ) := pinch (u 0) (ε i) ∘ u
  have hp (i : ℕ) : 0 < ε i := by unfold ε; positivity
  have h₁ (i : ℕ) : ε i ≤ 1 := by unfold ε; exact (div_le_one (by positivity)).mpr (by simp)
  have hw (i : ℕ) : DLSScalarBound 𝒟 2 (w i) b := by
    apply dls_scalar_bound_of_local hb hV
      ((pinch_lip _ _).continuous.comp_continuousOn hc)
    intro x hx
    by_cases hn : x = 0
    · subst x
      obtain ⟨δ,hδ,he⟩ := Metric.continuousWithinAt_iff.mp (hc _ hx) _ (hp i)
      have hz (y : X) (hy : y ∈ ball (0:X) δ ∩ 𝔹) : pinch (u 0) (ε i) (u y) = u 0 := by
        have h' := he (ball_subset_closedBall hy.2) (mem_ball.mp hy.1)
        rw [Real.dist_eq,abs_lt] at h'
        rw [pinch,min_eq_right (by linarith),max_eq_right (by linarith)]
      refine ⟨ball 0 δ,isOpen_ball,mem_ball_self hδ,fun y hy z hz' => ?_⟩
      rw [Function.comp_apply,Function.comp_apply,hz y hy,hz z hz',dist_self]
      exact dist_nonneg
    obtain ⟨W,ho,hx',he⟩ := h x hx hn
    refine ⟨W,ho,hx',fun y hy z hz => ?_⟩
    exact ((pinch_lip _ _).dist_le_mul _ _).trans (by rw [NNReal.coe_one,one_mul];exact he y hy z hz)
  have ht (x : X) : Tendsto (fun i => w i x) atTop (𝓝 (u x)) := by
    have hl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha : Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u x)) := tendsto_const_nhds
    simpa only [w,pinch,Function.comp_apply,sub_zero,add_zero,max_eq_left (min_le_left _ _)] using
      (ha.sub hl).max ((ha.add hl).min (tendsto_const_nhds (x:=u 0)))
  have hu : MemLp u 2 μ := (memLp_two_iff_integrable_sq
    (hc.aestronglyMeasurable (isClosed_closedBall.measurableSet) |>.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl))).mpr
    ((hc.pow 2).integrableOn_compact (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall)
  have hbound (i) (x : X) : |w i x| ≤ |u x| + 1 := by
    change |max (u x - ε i) (min (u x + ε i) (u 0))| ≤ _
    rw [abs_le]
    exact ⟨le_max_of_le_left (by linarith [neg_abs_le (u x),h₁ i]),
      max_le (by linarith [le_abs_self (u x),hp i])
        (min_le_of_left_le (by linarith [le_abs_self (u x),h₁ i]))⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine ⟨hu,fun j => ?_⟩
  exact dls_dominated_weak_partial_of_bound isBounded_ball one_le_two (hb j)
    (fun i => (hw i).2 j) (fun i => (hw i).1)
    (((hu.integrable one_le_two).abs).add (integrable_const 1))
    (fun i => Eventually.of_forall (hbound i)) (Eventually.of_forall ht)

end LeanGeometry.QValued
