module

public import LeanGeometry.Geometry.Kahler.ConeGradient
public import Mathlib.Dynamics.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Dilation velocity from the Reeb field

For a holomorphic action with complex time, imaginary time rotates and
real time dilates. The Reeb identity on the imaginary axis determines
the derivative along the real axis and the holomorphic gradient field.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter
open scoped ContDiff Manifold Topology

variable {X : Type*} [TopologicalSpace X]

/-- Restriction of a complex action to the real axis. -/
@[expose] noncomputable def realTime (P : Flow ℂ X) : Flow ℝ X where
  toFun t := P t
  cont' := P.continuous (Complex.continuous_ofReal.comp continuous_fst) continuous_snd
  map_add' t s x := by rw [Complex.ofReal_add, P.map_add]
  map_zero' x := by rw [Complex.ofReal_zero, P.map_zero_apply]

namespace IsPositiveForm

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The identity ξ = J∇f, stated only for the compact rotation
direction, supplies all three regular flow inputs of the cone theorem. -/
theorem gradient_of_reeb_action (hw : IsPositiveForm w) {f : FunR} (P : Flow ℂ X)
    (hP : ∀ (t : ℂ) (e g : Chart n X) z, z ∈ e.val.target →
      P t (e.val.symm z) ∈ g.val.source →
      ContDiffAt ℂ ω (fun p : ℂ × V ↦ g.val (P p.1 (e.val.symm p.2))) (t,z))
    (hξ : ∀ x (e : Chart n X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ e.val (P (t * Complex.I) x))
        (Complex.I • hw.chartGradient f e (e.val x)) 0) :
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) ∧
    (∀ x t (e : Chart n X), realTime P t x ∈ e.val.source →
      HasDerivAt (fun u ↦ e.val (realTime P u x))
        (hw.chartGradient f e (e.val (realTime P t x))) t) ∧
    ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      realTime P t (e.val.symm z) ∈ g.val.source →
      let B := fun u ↦ g.val ∘ realTime P u ∘ e.val.symm
      ContDiffAt ℂ 2 (B t) z ∧ ContDiffAt ℝ 2 (Function.uncurry B) (t,z) := by
  let H (e : Chart n X) (p : ℂ × V) := e.val (P p.1 (e.val.symm p.2))
  have hH (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      ContDiffAt ℂ ω (H e) (0,z) :=
    hP 0 e e z hz (by rw [P.map_zero_apply]; exact e.val.map_target hz)
  have hD (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      fderiv ℂ (H e) (0,z) (1,0) = hw.chartGradient f e z := by
    have hc : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) * Complex.I, z)) (Complex.I,0) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 0) |>.mul_const Complex.I).prodMk
        (hasDerivAt_const (0 : ℝ) z)
    have hd := ((hH e z hz).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have hd' : HasFDerivAt (H e) ((fderiv ℂ (H e) (0,z)).restrictScalars ℝ)
        (((0 : ℝ) : ℂ) * Complex.I,z) := by simpa using hd
    have hr := hξ _ e (e.val.map_target hz)
    rw [e.val.right_inv hz] at hr
    have he : fderiv ℂ (H e) (0,z) (Complex.I,0) = Complex.I • hw.chartGradient f e z :=
      (hd'.comp_hasDerivAt (l := H e) 0 hc).unique hr
    apply smul_right_injective V Complex.I_ne_zero
    dsimp only
    rw [← map_smul, show Complex.I • ((1,0) : ℂ × V) = (Complex.I,0) by simp, he]
  refine ⟨?_,?_,?_⟩
  · intro e z hz
    have hd := ((hH e z hz).fderiv_right (m := ω) (by simp)).clm_apply
      (contDiffAt_const (c := ((1,0) : ℂ × V)))
    have hz' : ContDiffAt ℂ ω (fun y : V ↦ ((0 : ℂ),y)) z :=
      contDiffAt_const.prodMk contDiffAt_id
    apply (hd.comp z hz').congr_of_eventuallyEq
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    exact (hD e y hy).symm
  · intro x t e hx
    let y := realTime P t x
    let z := e.val y
    have hz : z ∈ e.val.target := e.val.map_source hx
    have hc : HasDerivAt (fun u : ℝ ↦ (((u - t : ℝ) : ℂ), z)) (1,0) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (t : ℂ)).prodMk
        (hasDerivAt_const t z)
    have hd := ((hH e z hz).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have hd' : HasFDerivAt (H e) ((fderiv ℂ (H e) (0,z)).restrictScalars ℝ)
        (((t - t : ℝ) : ℂ), z) := by simpa using hd
    have hr := hd'.comp_hasDerivAt t hc
    change HasDerivAt _ (fderiv ℂ (H e) (0,z) (1,0)) t at hr
    rw [hD e z hz] at hr
    apply hr.congr_of_eventuallyEq
    filter_upwards with u
    change e.val (realTime P u x) = e.val (realTime P (u - t) (e.val.symm (e.val y)))
    rw [e.val.left_inv hx, ← (realTime P).map_add, sub_add_cancel]
  · intro t e g z hz hx
    have h := (hP t e g z hz hx).of_le (m := 2) (by simp)
    constructor
    · exact h.comp z (contDiffAt_const.prodMk contDiffAt_id)
    have hi : ContDiffAt ℝ 2 (fun p : ℝ × V ↦ ((p.1 : ℂ),p.2)) (t,z) :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (t,z) contDiffAt_fst).prodMk contDiffAt_snd
    have hj := (h.restrict_scalars ℝ).comp (t,z) hi
    exact hj

end IsPositiveForm
end LeanGeometry.Kahler
