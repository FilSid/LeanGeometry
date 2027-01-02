module

public import LeanGeometry.Ilmanen1995.CylinderCounterexample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Connected caps of the actual shrinking cylinder

Even a slice at a slightly different radius has connected intersection
with a small ball centered on the limiting cylinder. The cap is the
radial projection of a convex set missing the axis.
-/

namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open Metric Set Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem convex_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) (x y : ℝ) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have h : 0 ≤ a*b*(x-y)^2 := by positivity
  linear_combination h + (a*x^2+b*y^2)*he

private theorem cap_dist {x p : E} {R : ℝ} (hx : x ∈ cylinder R)
    (hp : p 0^2+p 1^2 = 2) :
    dist x p ^ 2 = R^2+2-2*(x 0*p 0+x 1*p 1)+(x 2-p 2)^2 := by
  change x 0 ^ 2 + x 1 ^ 2 = R ^ 2 at hx
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  linear_combination hx + hp

public theorem cylinder_cap_preconnected {p : E} (hp : p 0^2+p 1^2 = 2)
    {R b : ℝ} (hR : 0 < R) (hb : b ∈ Ioc 0 1) :
    IsPreconnected (cylinder R ∩ ball p b) := by
  let W (x : E) := R^2+2-2*(x 0*p 0+x 1*p 1)+(x 2-p 2)^2
  let C := {x : E | x 0^2+x 1^2 ≤ R^2 ∧ W x < b^2}
  have hcv : Convex ℝ C := by
    intro x hx y hy a c ha hc he
    obtain ⟨hx,hx'⟩ := hx
    obtain ⟨hy,hy'⟩ := hy
    constructor
    · change (a*x 0+c*y 0)^2+(a*x 1+c*y 1)^2 ≤ R^2
      refine (add_le_add (convex_sq ha hc he _ _) (convex_sq ha hc he _ _)).trans ?_
      linear_combination a*hx + c*hy + R^2*he
    · have hl : a*W x + c*W y < b^2 := by
        rcases ha.eq_or_lt with h|h
        · subst a
          simpa [show c = 1 by simpa using he] using hy'
        linear_combination a*hx' + c*hy' + b^2*he
      refine lt_of_le_of_lt ?_ hl
      change W (a • x+c • y) ≤ _
      have hd : a*x 2+c*y 2-p 2 = a*(x 2-p 2)+c*(y 2-p 2) := by
        linear_combination p 2*he
      unfold W
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hd]
      linear_combination convex_sq ha hc he (x 2-p 2) (y 2-p 2) - (R^2+2)*he
  let d (x : E) := Real.sqrt (x 0^2+x 1^2)
  have hd (x : E) (hx : x ∈ C) : 0 < x 0*p 0+x 1*p 1 := by
    have hh := hx.2
    unfold W at hh
    nlinarith only [hh,sq_nonneg R,sq_nonneg (x 2-p 2),hb.1,hb.2]
  have hd' (x : E) (hx : x ∈ C) : 0 < d x := by
    apply Real.sqrt_pos.mpr
    by_contra! h
    have h₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    simpa [h₀,h₁] using hd x hx
  let f (x : E) : E := !₂[(R/d x)*x 0,(R/d x)*x 1,x 2]
  have hf : ContinuousOn f C := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hn : ∀ x : C, d x ≠ 0 := fun x ↦ (hd' x x.property).ne'
    have hdC : Continuous (fun x : C ↦ d x) := by unfold d; fun_prop
    have hq := continuous_const.div (g := fun x : C ↦ d x) (f := fun _ ↦ R) hdC hn
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (f := fun x : C ↦ WithLp.ofLp (f x.val)) (continuous_pi ?_)
    intro i
    fin_cases i
    · exact hq.mul (by fun_prop : Continuous (fun x : C ↦ x.val 0))
    · exact hq.mul (by fun_prop : Continuous (fun x : C ↦ x.val 1))
    · exact (by fun_prop : Continuous (fun x : C ↦ x.val 2))
  suffices f '' C = cylinder R ∩ ball p b by
    rw [← this]
    exact hcv.isPreconnected.image f hf
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hd₀ := hd' y hy
    have hd₂ : d y ^ 2 = y 0^2+y 1^2 := Real.sq_sqrt (by positivity)
    have hm : f y ∈ cylinder R := by
      change ((R/d y)*y 0)^2+((R/d y)*y 1)^2 = R^2
      rw [mul_pow,mul_pow,← mul_add,← hd₂,div_pow,div_mul_cancel₀ _ (by positivity)]
    refine ⟨hm,mem_ball.mpr ((sq_lt_sq₀ dist_nonneg hb.1.le).mp ?_)⟩
    rw [cap_dist hm hp]
    have hq : 1 ≤ R/d y := (one_le_div hd₀).mpr (le_of_sq_le_sq (hd₂.le.trans hy.1) hR.le)
    have hc := le_mul_of_one_le_left (hd y hy).le hq
    have hh := hy.2
    unfold W at hh
    change R^2+2-2*((R/d y)*y 0*p 0+(R/d y)*y 1*p 1)+(y 2-p 2)^2 < _
    linarith only [hh,hc]
  rintro ⟨hx,hb'⟩
  have he : d x = R := by
    unfold d
    rw [show x 0^2+x 1^2 = R^2 from hx,Real.sqrt_sq hR.le]
  have hw : W x < b^2 := (cap_dist hx hp).symm.trans_lt
    ((sq_lt_sq₀ dist_nonneg hb.1.le).mpr (mem_ball.mp hb'))
  refine ⟨x,⟨(show x 0^2+x 1^2 = R^2 from hx).le,hw⟩,?_⟩
  ext i
  fin_cases i <;> simp [f,he,hR.ne']

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
