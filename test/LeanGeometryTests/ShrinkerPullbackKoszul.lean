module

import LeanGeometry.Geometry.Kahler.PullbackKoszul
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Filter
open scoped Topology

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

example {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {g : A → A →L[ℝ] A →L[ℝ] C} {k : B → B →L[ℝ] B →L[ℝ] C} {F : A → B} {y : A}
    (hg : DifferentiableAt ℝ g y) (hk : DifferentiableAt ℝ k (F y))
    (hf : DifferentiableAt ℝ F y) (hd : DifferentiableAt ℝ (fderiv ℝ F) y)
    (hp : ∀ᶠ x in 𝓝 y, ∀ u v, g x u v = k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (w u v : A) :
    fderiv ℝ g y w u v =
      k (F y) (fderiv ℝ F y u) (fderiv ℝ (fderiv ℝ F) y w v) +
      (k (F y) (fderiv ℝ (fderiv ℝ F) y w u) (fderiv ℝ F y v) +
        fderiv ℝ k (F y) (fderiv ℝ F y w) (fderiv ℝ F y u) (fderiv ℝ F y v)) :=
  fderiv_apply_apply_of_pullback hg hk hf hd hp w u v

example {g : A → A →L[ℝ] A →L[ℝ] ℝ} {k : B → B →L[ℝ] B →L[ℝ] ℝ} {F : A → B} {y : A}
    (hg : DifferentiableAt ℝ g y) (hk : DifferentiableAt ℝ k (F y))
    (hs : ∀ u v, k (F y) u v = k (F y) v u) (hf : ContDiffAt ℝ 2 F y)
    (hp : ∀ᶠ x in 𝓝 y, ∀ u v, g x u v = k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (u v t : A) (ht : fderiv ℝ F y t = 0) :
    fderiv ℝ g y u t v + fderiv ℝ g y v t u - fderiv ℝ g y t u v = 0 :=
  koszul_eq_zero_of_pullback hg hk hs hf hp u v t ht

assert_no_sorry LeanGeometry.Kahler.fderiv_apply_apply_of_pullback
assert_no_sorry LeanGeometry.Kahler.koszul_eq_zero_of_pullback
