module

public import LeanGeometry.Ilmanen1995.SlicewiseArea
public import LeanGeometry.Ilmanen1995.WeakAreaBlowup
public import LeanGeometry.Ilmanen1995.PlanarGenus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Shrinking circular cylinders on the punctured material plane -/

noncomputable section

namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

@[expose] public def material : TopologicalSpace.Opens P :=
  ⟨{(0 : P)}ᶜ, isClosed_singleton.isOpen_compl⟩

public abbrev M := ↥material

@[expose] public def base : M := ⟨(1, 0), by change (1, 0) ≠ (0 : P); simp⟩

public instance : Nonempty M := ⟨base⟩

public theorem genus : materialTwiceCappedGenus ∞ (univ : Set M) = 0 :=
  materialTwiceCappedGenus_eq_zero_of_injective (by simp) univ continuous_subtype_val
    Subtype.val_injective

@[expose] public def radius (t : ℝ) := Real.sqrt (2 * (1 - t))
@[expose] public def length (x : P) := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
@[expose] public def param (R : ℝ) (x : P) : E :=
  !₂[R * (x.1 / length x), R * (x.2 / length x), Real.log (length x)]
@[expose] public def slice (R : ℝ) (x : M) : E := param R x.val
@[expose] public def flow (w : ℝ × M) : E := slice (radius w.1) w.2
@[expose] public def cylinder (R : ℝ) := {y : E | y 0 ^ 2 + y 1 ^ 2 = R ^ 2}

public theorem radius_pos {t : ℝ} (ht : t < 1) : 0 < radius t :=
  Real.sqrt_pos.2 (by linarith)

public theorem length_sq (x : P) : length x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

public theorem length_pos (x : M) : 0 < length x.val := by
  apply Real.sqrt_pos.mpr
  by_contra! h
  have h0 : x.val ≠ 0 := x.property
  exact h0 (Prod.ext (show x.val.1 = 0 by nlinarith [sq_nonneg x.val.2])
    (show x.val.2 = 0 by nlinarith [sq_nonneg x.val.1]))

public theorem param_smooth (x : M) (R : ℝ) : ContDiffAt ℝ ∞ (param R) x.val := by
  have hl : ContDiffAt ℝ ∞ length x.val :=
    (show ContDiffAt ℝ ∞ (fun y : P ↦ y.1 ^ 2 + y.2 ^ 2) x.val by fun_prop).sqrt
      (Real.sqrt_pos.mp (length_pos x)).ne'
  have hn := (length_pos x).ne'
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact contDiffAt_const.mul (contDiffAt_fst.div hl hn)
  · exact contDiffAt_const.mul (contDiffAt_snd.div hl hn)
  · exact hl.log hn

public theorem slice_smooth (R : ℝ) : ContMDiff IP IE ∞ (slice R) := fun x ↦
  (param_smooth x R).contMDiffAt.comp x (contMDiff_subtype_val x)

public theorem smooth : ContMDiffOn ((IR).prod IP) IE ∞ flow (Ico (0:ℝ) 1 ×ˢ univ) := by
  rintro ⟨t, x⟩ hx
  let F := fun w : ℝ × P ↦ param (radius w.1) w.2
  have hR : ContDiffAt ℝ ∞ (fun w : ℝ × P ↦ radius w.1) (t, x.val) :=
    (show ContDiffAt ℝ ∞ (fun w : ℝ × P ↦ 2 * (1 - w.1)) (t,x.val) by fun_prop).sqrt
      (show 2 * (1 - t) ≠ 0 by linarith [show t < 1 from hx.1.2])
  have hl : ContDiffAt ℝ ∞ (fun w : ℝ × P ↦ length w.2) (t, x.val) :=
    (show ContDiffAt ℝ ∞ (fun w : ℝ × P ↦ w.2.1 ^ 2 + w.2.2 ^ 2) (t, x.val) by fun_prop).sqrt
      (Real.sqrt_pos.mp (length_pos x)).ne'
  have hn := (length_pos x).ne'
  have hf : ContDiffAt ℝ ∞ F (t, x.val) := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact hR.mul (contDiffAt_snd.fst.div hl hn)
    · exact hR.mul (contDiffAt_snd.snd.div hl hn)
    · exact hl.log hn
  have hmap : ContMDiff ((IR).prod IP) 𝓘(ℝ, ℝ × P) ∞ (fun w : ℝ × M ↦ (w.1,w.2.val)) :=
    contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)
  exact (hf.contMDiffAt.comp (t,x) (hmap (t,x))).contMDiffWithinAt

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
