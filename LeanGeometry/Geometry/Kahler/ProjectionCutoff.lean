module

public import LeanGeometry.Geometry.Kahler.GlobalPotential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Squared coordinates and polynomial cutoffs on a regular locus

The transition vanishes on a neighbourhood of the polynomial zero set.
Outside that set the cutoff eventually equals one at each fixed point.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Real
open scoped Manifold ContDiff Topology

variable {m n : ℕ}
local notation "W" => (Fin m → ℂ)

/-- Smoothness of the transition as a function of the projection. -/
theorem polynomial_transition_contDiff (P : MvPolynomial (Fin m) ℂ) (j : ℕ) :
    ContDiff ℝ ∞ (fun y : W ↦
      smoothTransition (((j : ℝ) + 1) * ‖MvPolynomial.eval y P‖ ^ 2 - 1)) := by
  have hp : ContDiff ℝ ∞ (fun y : W ↦ MvPolynomial.eval y P) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval_C]
      exact contDiff_const
    | add p q hp hq =>
      simp only [_root_.map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (contDiff_apply ℝ (fun _ ↦ ℂ) i)
  exact (smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul (hp.norm_sq ℂ)).sub contDiff_const)

/-- The transition vanishes near each exceptional point, including
points outside a regular chart. -/
theorem polynomial_transition_eventually_zero {Y : Type*} [TopologicalSpace Y]
    (U : Y → W) (hU : Continuous U) (P : MvPolynomial (Fin m) ℂ) (j : ℕ)
    {y : Y} (hy : MvPolynomial.eval (U y) P = 0) :
    ∀ᶠ z in 𝓝 y,
      smoothTransition (((j : ℝ) + 1) * ‖MvPolynomial.eval (U z) P‖ ^ 2 - 1) = 0 := by
  have hc : Continuous (fun z ↦ ((j : ℝ) + 1) * ‖MvPolynomial.eval (U z) P‖ ^ 2) :=
    continuous_const.mul (((MvPolynomial.continuous_eval P).comp hU).norm.pow 2)
  have ht : ((j : ℝ) + 1) * ‖MvPolynomial.eval (U y) P‖ ^ 2 < 1 := by simp [hy]
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with z hz
  exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.le)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Composition with a holomorphic projection is smooth. -/
theorem contMDiff_comp_projection (u : X → W) (G : W → ℝ) (hG : ContDiff ℝ ∞ G)
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (G ∘ u) := by
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e := achart V x
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have hm : ContDiffAt ℝ ∞ (u ∘ e.val.symm) (e.val x) :=
    ((h e _ hz).restrict_scalars ℝ).of_le (by simp)
  exact hG.contDiffAt.comp (e.val x) hm

/-- Square of the norm of one coordinate of the holomorphic map. -/
@[expose] noncomputable def smoothProjectionSq (u : X → W)
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (i : Fin m) : FunR :=
  ⟨fun x ↦ ‖u x i‖ ^ 2, contMDiff_comp_projection u (fun y ↦ ‖y i‖ ^ 2)
    (ContDiff.norm_sq ℂ (contDiff_apply ℝ (fun _ ↦ ℂ) i)) hu⟩

theorem smoothProjectionSq_apply (u : X → W)
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (i : Fin m) (x : X) :
    smoothProjectionSq u hu i x = ‖u x i‖ ^ 2 := rfl

/-- A smooth cutoff near a polynomial relation on the projection. -/
@[expose] noncomputable def projectionCutoff (u : X → W)
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (P : MvPolynomial (Fin m) ℂ) (j : ℕ) : FunR :=
  ⟨fun x ↦ smoothTransition (((j : ℝ) + 1) * ‖MvPolynomial.eval (u x) P‖ ^ 2 - 1),
    contMDiff_comp_projection u _ (polynomial_transition_contDiff P j) hu⟩

theorem projectionCutoff_apply (u : X → W)
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (P : MvPolynomial (Fin m) ℂ) (j : ℕ) (x : X) : projectionCutoff u hu P j x =
    smoothTransition (((j : ℝ) + 1) * ‖MvPolynomial.eval (u x) P‖ ^ 2 - 1) := rfl

theorem projectionCutoff_bounds (u : X → W)
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (P : MvPolynomial (Fin m) ℂ) (j : ℕ) (x : X) :
    projectionCutoff u hu P j x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem projectionCutoff_eventually_one (u : X → W)
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (P : MvPolynomial (Fin m) ℂ) {x : X} (hx : MvPolynomial.eval (u x) P ≠ 0) :
    ∀ᶠ j : ℕ in atTop, projectionCutoff u hu P j x = 1 := by
  have h : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h' := h.atTop_mul_const (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  filter_upwards [h'.eventually (eventually_ge_atTop (1 + 1))] with j hj
  exact smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr hj)

end LeanGeometry.Kahler
