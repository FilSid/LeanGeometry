module

import LeanGeometry.Geometry.Kahler.HorizontalPlot
import Mathlib.Util.AssertNoSorry

/-! Zero chart differentials and constancy along real horizontal plots. -/

open KAWA LeanGeometry.Kahler

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {Ω : Set A}

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) {f : A → Y} (hf : ContinuousOn f Ω)
    (hd : ∀ z ∈ Ω, ∀ q ∈ atlas E Y, f z ∈ q.source → HasFDerivAt (q ∘ f) (0 : A →L[ℝ] E) z)
    {x y : A} (hx : x ∈ Ω) (hy : y ∈ Ω) : f x = f y :=
  eq_of_hasFDerivAt_chart_zero ho hc hf hd hx hy

example {n m : ℕ} {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) {γ : A → X} (hγ : ContinuousOn γ Ω)
    {R : X → Y} (hR : Continuous R)
    (hd : ∀ x ∈ Ω, ∀ (e : Chart n X) (q : Chart m Y), γ x ∈ e.val.source →
      R (γ x) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ R ∘ e.val.symm) (e.val (γ x)) ∧
      DifferentiableAt ℝ (e.val ∘ γ) x ∧
      ∀ v, fderiv ℂ (q.val ∘ R ∘ e.val.symm) (e.val (γ x))
        (fderiv ℝ (e.val ∘ γ) x v) = 0)
    {x y : A} (hx : x ∈ Ω) (hy : y ∈ Ω) : R (γ x) = R (γ y) :=
  eq_of_fderiv_comp_eq_zero ho hc hγ hR hd hx hy

assert_no_sorry LeanGeometry.Kahler.eq_of_hasFDerivAt_chart_zero
assert_no_sorry LeanGeometry.Kahler.eq_of_fderiv_comp_eq_zero
