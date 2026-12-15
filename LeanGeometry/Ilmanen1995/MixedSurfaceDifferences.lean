module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Mixed differences and Hölder estimates for the chart equation -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

variable {X : Type} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def mixed {D Y : Type*} [AddCommMonoid D] [AddCommGroup Y] :
    List D → (D → Y) → D → Y
  | [] => id
  | h :: l => fun f ↦ fwdDiff h (mixed l f)

variable {l : List X} {f : X → F} {x : X} {r C : ℝ}

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem mixed_bound (hr : 0 ≤ r) (hl : ∀ h ∈ l, ‖h‖ ≤ r)
    (hf : ∀ y : X, ‖y-x‖ ≤ l.length*r → ‖f y‖ ≤ C) :
    ‖mixed l f x‖ ≤ 2^l.length * C := by
  induction l generalizing x with
  | nil => simpa [mixed] using hf x (by simp)
  | cons h l ih =>
    have hh := hl h (by simp)
    have hl' : ∀ v ∈ l, ‖v‖ ≤ r := fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)
    have hb : ‖mixed l f (x+h)‖ ≤ 2^l.length * C := by
      apply ih hl'
      intro y hy
      apply hf
      have hw := norm_add_le (y-(x+h)) h
      rw [show y-(x+h)+h = y-x by abel] at hw
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
    have ha := ih (x := x) hl' fun y hy ↦ hf y (by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith)
    change ‖mixed l f (x+h) - mixed l f x‖ ≤ _
    rw [List.length_cons,pow_succ]
    apply (norm_sub_le _ _).trans
    linarith

private theorem mixed_hasFDerivAt (l : List X) (hf : Differentiable ℝ f) (x : X) :
    HasFDerivAt (mixed l f) (mixed l (fderiv ℝ f) x) x := by
  induction l generalizing x with
  | nil => exact (hf x).hasFDerivAt
  | cons h l ih =>
    have he := (ih (x+h)).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const h)
    exact he.sub (ih x)

private theorem mixed_derivative_bound (hr : 0 ≤ r) (hl : ∀ h ∈ l, ‖h‖ ≤ r)
    (hf : ContDiff ℝ ∞ f) (hC : 0 ≤ C)
    (hb : ∀ y, ‖iteratedFDeriv ℝ l.length f y‖ ≤ C) :
    ‖mixed l f x‖ ≤ C * r^l.length := by
  induction l generalizing F f x with
  | nil => simpa [mixed] using hb x
  | cons h l ih =>
    have hh := hl h (by simp)
    have hl' : ∀ v ∈ l, ‖v‖ ≤ r := fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)
    have hd (y : X) : ‖mixed l (fderiv ℝ f) y‖ ≤ C * r^l.length :=
      ih (f := fderiv ℝ f) hl' (hf.fderiv_right (m := ∞) (by simp)) (fun z ↦ by
        rw [norm_iteratedFDeriv_fderiv]; exact hb z)
    have he := (convex_univ (𝕜 := ℝ) (E := X)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (mixed_hasFDerivAt l (hf.differentiable (by simp)) z).hasFDerivWithinAt)
      (fun z _ ↦ hd z) (mem_univ x) (mem_univ (x+h))
    rw [add_sub_cancel_left] at he
    rw [List.length_cons,pow_succ,← mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left hh (by positivity))

/-- A uniform mixed difference estimate near a base point, for all
increments of size at most the same radius. -/
private def DifferenceBound (f : X → F) (p : X) (k : ℕ) (a : ℝ) : Prop :=
  ∃ C > 0, ∃ R > (0:ℝ), ∀ᶠ x in 𝓝 p, ∀ r ∈ Ioc (0:ℝ) R, ∀ l : List X,
    l.length = k → (∀ h ∈ l, ‖h‖ ≤ r) → ‖mixed l f x‖ ≤ C*r^a

/-- Hölder continuity on a single neighborhood of the base point.
The radius and constant may depend on the base point. -/
private def LocalHolder (f : X → F) (p : X) (a : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∃ U ∈ 𝓝 p, HolderOnWith C a.toNNReal f U

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem localHolder_iff {p : X} {a : ℝ} (ha : 0 ≤ a) :
    LocalHolder f p a ↔ ∃ C > 0, ∀ᶠ z : X × X in 𝓝 (p,p),
      ‖f z.1 - f z.2‖ ≤ C * ‖z.1-z.2‖^a := by
  rw [nhds_prod_eq]
  constructor
  · rintro ⟨C,U,hU,hC⟩
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [prod_mem_prod hU hU] with z hz
    have h := hC.dist_le hz.1 hz.2
    rw [Real.coe_toNNReal _ ha,dist_eq_norm,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · rintro ⟨C,hC,h⟩
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp h
    refine ⟨C.toNNReal,U ∩ V,inter_mem hU hV,?_⟩
    intro x hx y hy
    rw [edist_nndist,edist_nndist,← ENNReal.coe_rpow_of_nonneg _ (by positivity),
      ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
      NNReal.coe_rpow, ← dist_nndist, ← dist_nndist,
      Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hC.le,dist_eq_norm,dist_eq_norm]
    exact hUV (a := (x,y)) ⟨hx.1,hy.2⟩

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
