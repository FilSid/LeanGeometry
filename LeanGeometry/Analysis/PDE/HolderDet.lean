module

public import LeanGeometry.Analysis.PDE.HolderLog
public import LeanGeometry.Analysis.Matrix.JacobiDet
import all LeanGeometry.Analysis.PDE.HolderLog
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-!
# The logarithmic determinant on matrix fields

The complex entries have real and imaginary parts in the same graph space.
We first lift the determinant polynomial, then identify the derivative of
the log ratio by evaluating at each point and applying Jacobi's identity.
-/

public section
namespace LeanGeometry.holderGraph
open Filter
open scoped Topology
noncomputable section

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ} {n : ℕ}
local notation "G" => (holderGraph a b d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a b d) (x : E)

private def Lift (f : E → P → ℝ) : Prop :=
  ∃ (F : E → G) (D : E →L[ℝ] G), HasStrictFDerivAt F D x ∧
    ∀ y p, (F y).val.1 p = f y p

private def LiftC (f : E → P → ℂ) : Prop :=
  Lift a b d x (fun y p ↦ (f y p).re) ∧ Lift a b d x (fun y p ↦ (f y p).im)

private theorem lift_const (r : ℝ) : Lift a b d x (fun _ _ ↦ r) := by
  obtain ⟨v,hv⟩ := exists_of_bound (a := a) (b := b) (d := d)
    (fun _ ↦ r) (C := ‖r‖) (fun _ ↦ le_rfl) (fun _ ↦ by simp)
  exact ⟨_,_,hasStrictFDerivAt_const v x,fun _ ↦ hv⟩

private theorem liftC_const (r : ℂ) : LiftC a b d x (fun _ _ ↦ r) :=
  ⟨lift_const _ _ _ _ _,lift_const _ _ _ _ _⟩

variable {a b d x} {f g : E → P → ℝ} {u v : E → P → ℂ}

private theorem Lift.add (hf : Lift a b d x f) (hg : Lift a b d x g) :
    Lift a b d x (fun y p ↦ f y p + g y p) := by
  obtain ⟨F,_,hF,hf⟩ := hf
  obtain ⟨H,_,hH,hg⟩ := hg
  exact ⟨_,_,hF.add hH,fun y p ↦ congrArg₂ (· + ·) (hf y p) (hg y p)⟩

private theorem Lift.sub (hf : Lift a b d x f) (hg : Lift a b d x g) :
    Lift a b d x (fun y p ↦ f y p - g y p) := by
  obtain ⟨F,_,hF,hf⟩ := hf
  obtain ⟨H,_,hH,hg⟩ := hg
  exact ⟨_,_,hF.sub hH,fun y p ↦ congrArg₂ (· - ·) (hf y p) (hg y p)⟩

private theorem strict_product {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : Y →L[ℝ] Y →L[ℝ] Y) {F H : E → Y} {L R : E →L[ℝ] Y}
    (hF : HasStrictFDerivAt F L x) (hH : HasStrictFDerivAt H R x) :
    ∃ D : E →L[ℝ] Y, HasStrictFDerivAt (fun y ↦ m (F y) (H y)) D x :=
  ⟨_,m.hasStrictFDerivAt_of_bilinear hF hH⟩

private theorem Lift.mul (hf : Lift a b d x f) (hg : Lift a b d x g) :
    Lift a b d x (fun y p ↦ f y p * g y p) := by
  obtain ⟨F,_,hF,hf⟩ := hf
  obtain ⟨H,_,hH,hg⟩ := hg
  obtain ⟨D,hD⟩ := strict_product mulCLM hF hH
  refine ⟨_,D,hD,?_⟩
  intro y p
  exact (mulCLM_apply (F y) (H y) p).trans (congrArg₂ (· * ·) (hf y p) (hg y p))

private theorem LiftC.mul (hu : LiftC a b d x u) (hv : LiftC a b d x v) :
    LiftC a b d x (fun y p ↦ u y p * v y p) := by
  simp only [LiftC, Complex.mul_re, Complex.mul_im]
  exact ⟨(hu.1.mul hv.1).sub (hu.2.mul hv.2), (hu.1.mul hv.2).add (hu.2.mul hv.1)⟩

private theorem liftC_prod {ι : Type*} (s : Finset ι) (f : ι → E → P → ℂ)
    (h : ∀ i, LiftC a b d x (f i)) : LiftC a b d x (fun y p ↦ ∏ i ∈ s, f i y p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact liftC_const _ _ _ _ _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

private theorem liftC_sum {ι : Type*} (s : Finset ι) (f : ι → E → P → ℂ)
    (h : ∀ i, LiftC a b d x (f i)) : LiftC a b d x (fun y p ↦ ∑ i ∈ s, f i y p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact liftC_const _ _ _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(h i).1.add ih.1, (h i).2.add ih.2⟩

private theorem det_lift (A : E → P → M)
    (h : ∀ i j, LiftC a b d x (fun y p ↦ A y p i j)) :
    Lift a b d x (fun y p ↦ (A y p).det.re) := by
  suffices hh : LiftC a b d x (fun y p ↦ (A y p).det) from hh.1
  simp only [Matrix.det_apply']
  apply liftC_sum
  intro σ
  exact (liftC_const _ _ _ _ _).mul (liftC_prod _ _ fun i ↦ h (σ i) i)

end Lift

open scoped Matrix.Norms.Elementwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eval_line {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y} {D : E →L[ℝ] Y} (hd : HasStrictFDerivAt F D 0)
    (L : Y →L[ℝ] ℝ) (v : E) :
    HasDerivAt (fun t : ℝ ↦ L (F (t • v))) (L (D v)) 0 := by
  have ht : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa only [one_smul] using! (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hh : HasFDerivAt F D ((0 : ℝ) • v) := by rw [zero_smul]; exact hd.hasFDerivAt
  exact L.hasFDerivAt.comp_hasDerivAt 0 (hh.comp_hasDerivAt 0 ht)

private theorem det_direction (A : M) (B : E →L[ℝ] M) (h : 0 < A.det.re)
    (hi : A.det.im = 0) {F : E → G} {D : E →L[ℝ] G} (hd : HasStrictFDerivAt F D 0)
    (p : P) (hf : ∀ v, (F v).val.1 p = (A + B v).det.re) (v : E) :
    (D v).val.1 p / A.det.re = (A⁻¹ * B v).trace.re := by
  have hu := eval_line hd (evaluate p) v
  have hm : HasDerivAt (fun t : ℝ ↦ A + B (t • v)) (B v) 0 := by
    simp only [map_smul]
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const (B v)).const_add A
  have hA : IsUnit (A + B ((0 : ℝ) • v)).det := by
    rw [zero_smul,map_zero,add_zero]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ h.ne' (by rw [h0]; rfl)
  have hh := (KAWA.hasDerivWithinAt_det (hm.hasDerivWithinAt (s := Set.univ)) hA).hasDerivAt
    Filter.univ_mem
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hh
  change HasDerivAt (fun t : ℝ ↦ (A + B (t • v)).det.re)
    (((A + B ((0 : ℝ) • v)).det) * ((A + B ((0 : ℝ) • v))⁻¹ * B v).trace).re 0 at hr
  rw [zero_smul,map_zero,add_zero,Complex.mul_re,hi,zero_mul,sub_zero] at hr
  have he : HasDerivAt (fun t : ℝ ↦ (A + B (t • v)).det.re) ((D v).val.1 p) 0 := by
    simp_rw [← hf]
    exact hu
  rw [he.unique hr, mul_div_cancel_left₀ _ h.ne']

/-- Strict linearization of the log determinant ratio on Hölder matrix
fields. The real and imaginary entries of the affine variation are bounded
linear maps into the graph space. The base determinant is real and bounded
away from zero. The derivative is the real trace of the inverse times the
variation, simultaneously at every point. -/
theorem exists_strict_log_det_ratio (A : P → M) (B : P → E →L[ℝ] M)
    {c : ℝ} (hc : 0 < c) (h : ∀ p, c ≤ (A p).det.re) (hi : ∀ p, (A p).det.im = 0)
    (hA : ∀ i j, ∃ u v : G, ∀ p, u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im)
    (hB : ∀ i j, ∃ L R : E →L[ℝ] G, ∀ w p,
      (L w).val.1 p = (B p w i j).re ∧ (R w).val.1 p = (B p w i j).im) :
    ∃ (F : E → G) (D : E →L[ℝ] G), HasStrictFDerivAt F D 0 ∧
      (∀ w p, (D w).val.1 p = ((A p)⁻¹ * B p w).trace.re) ∧
      ∀ᶠ w in 𝓝 0, ∀ p, 0 < (A p + B p w).det.re ∧
        (F w).val.1 p = Real.log ((A p + B p w).det.re / (A p).det.re) := by
  have hm (i j : Fin n) : LiftC a b d (0 : E) (fun w p ↦ (A p + B p w) i j) := by
    obtain ⟨u,v,hv⟩ := hA i j
    obtain ⟨L,R,hr⟩ := hB i j
    refine ⟨⟨_,_,L.hasStrictFDerivAt.const_add u,?_⟩,⟨_,_,R.hasStrictFDerivAt.const_add v,?_⟩⟩
    · intro w p
      change u.val.1 p + (L w).val.1 p = _
      simp only [(hv p).1,(hr w p).1, Matrix.add_apply, Complex.add_re]
    · intro w p
      change v.val.1 p + (R w).val.1 p = _
      simp only [(hv p).2,(hr w p).2, Matrix.add_apply, Complex.add_im]
  obtain ⟨F,D,hd,hF⟩ := det_lift (fun w p ↦ A p + B p w) hm
  have hz (p : P) : (F 0).val.1 p = (A p).det.re := by simp only [hF,map_zero,add_zero]
  obtain ⟨g,T,hg,hT,hv⟩ := exists_strict_log_ratio (F 0) hc (fun p ↦ (h p).trans_eq (hz p).symm)
  refine ⟨_,_,hg.comp 0 hd,?_,?_⟩
  · intro w p
    refine (hT (D w) p).trans ?_
    rw [hz]
    exact det_direction (A p) (B p) (hc.trans_le (h p)) (hi p) hd p (fun v ↦ hF v p) w
  filter_upwards [hd.continuousAt.eventually hv] with w hw
  intro p
  have he := hw p
  rw [hz,hF] at he
  exact he

end
end LeanGeometry.holderGraph
