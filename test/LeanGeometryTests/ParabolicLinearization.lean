module

import LeanGeometry.KahlerRicciFlow.MetricLinearization
import LeanGeometry.KahlerRicciFlow.LinearHeatBound
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry LeanGeometry.holderGraph Filter Set
open scoped Matrix Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

noncomputable section Calculus

variable {P Q X : Type*} {a b : Q → P} {d : Q → ℝ} {π : P → X} {n : ℕ}
  {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph (π ∘ a) (π ∘ b) d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example : G →L[ℝ] G →L[ℝ] G := holderGraph.mulCLM

example (u v : G) (p : P) :
    (mulCLM u v).val.1 p = u.val.1 p * v.val.1 p :=
  mulCLM_apply u v p

example (u : G) {c : ℝ} (hc : 0 < c) (hu : ∀ p, c ≤ u.val.1 p) :
    ∃ (F : G → G) (D : G ≃L[ℝ] G), HasStrictFDerivAt F (D : G →L[ℝ] G) u ∧
      (∀ w p, (D w).val.1 p = w.val.1 p / u.val.1 p) ∧
      ∀ᶠ v in 𝓝 u, ∀ p, 0 < v.val.1 p ∧ (F v).val.1 p = Real.log (v.val.1 p / u.val.1 p) :=
  exists_strict_log_ratio u hc hu

example (A : P → M) (B : P → E →L[ℝ] M)
    {c : ℝ} (hc : 0 < c) (h : ∀ p, c ≤ (A p).det.re) (hi : ∀ p, (A p).det.im = 0)
    (hA : ∀ i j, ∃ u v : G, ∀ p, u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im)
    (hB : ∀ i j, ∃ L R : E →L[ℝ] G, ∀ w p,
      (L w).val.1 p = (B p w i j).re ∧ (R w).val.1 p = (B p w i j).im) :
    ∃ (F : E → G) (D : E →L[ℝ] G), HasStrictFDerivAt F D 0 ∧
      (∀ w p, (D w).val.1 p = ((A p)⁻¹ * B p w).trace.re) ∧
      ∀ᶠ w in 𝓝 0, ∀ p, 0 < (A p + B p w).det.re ∧
        (F w).val.1 p = Real.log ((A p + B p w).det.re / (A p).det.re) :=
  exists_strict_log_det_ratio A B hc h hi hA hB

example (hπ : Function.Surjective π) {F : E → G} {D : E →L[ℝ] G} {x : E}
    (hd : HasStrictFDerivAt F D x)
    (hc : ∀ᶠ y in 𝓝 x, ∀ p q, π p = π q → (F y).val.1 p = (F y).val.1 q) :
    ∃ (f : E → H) (L : E →L[ℝ] H), HasStrictFDerivAt f L x ∧
      (∀ w p, (L w).val.1 (π p) = (D w).val.1 p) ∧
      ∀ᶠ y in 𝓝 x, ∀ p, (f y).val.1 (π p) = (F y).val.1 p :=
  exists_strict_descent hπ hd hc

example (hπ : Function.Surjective π)
    (A : P → M) (B : P → E →L[ℝ] M) (hA : ∀ p, (A p).PosDef)
    {c : ℝ} (hc : 0 < c) (hd : ∀ p, c ≤ (A p).det.re)
    (ha : ∀ i j, ∃ u v : G, ∀ p, u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im)
    (hb : ∀ i j, ∃ L S : E →L[ℝ] G, ∀ w p,
      (L w).val.1 p = (B p w i j).re ∧ (S w).val.1 p = (B p w i j).im)
    (htr : ∀ p q, π p = π q → ∃ J : M, A p = Jᴴ * A q * J ∧
      ∀ w, B p w = Jᴴ * B q w * J)
    (R : H) (T : E →L[ℝ] H) (I : E →L[ℝ] Z) :
    ∃ (F : E → H × Z) (D : E →L[ℝ] H × Z),
      F 0 = (R,0) ∧ HasStrictFDerivAt F D 0 ∧
      (∀ w, (D w).2 = I w ∧ ∀ p, (D w).1.val.1 (π p) =
        (T w).val.1 (π p) - ((A p)⁻¹ * B p w).trace.re) ∧
      ∀ᶠ w in 𝓝 0, (F w).2 = I w ∧ ∀ p, 0 < (A p + B p w).det.re ∧
        (F w).1.val.1 (π p) = R.val.1 (π p) +
          ((T w).val.1 (π p) - Real.log ((A p + B p w).det.re / (A p).det.re)) :=
  exists_strict_parabolic_residual hπ A B hA hc hd ha hb htr R T I

end Calculus

section Bound


variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X] {T M C : ℝ} {f h : X × ℝ → ℝ}
  {A : X × ℝ → Matrix (Fin n) (Fin n) ℂ}

local notation "V" => (Fin n → ℂ)
local notation "slice(" u "," t ")" => (fun y ↦ u (y,t))

example
    (hc : ContinuousOn f (univ ×ˢ Icc 0 T)) (h₀ : ∀ x, |f (x,0)| ≤ M)
    (hh : ∀ t ∈ Ioc 0 T, ∀ x, |h (x,t)| ≤ C)
    (hp : ∀ t ∈ Ioc 0 T, ∀ x, (A (x,t)).PosDef)
    (hs : ∀ t ∈ Ioc 0 T, ∀ x, ContDiffAt ℝ 2
      (slice(f,t) ∘ (chartAt V x).symm) (chartAt V x x))
    (he : ∀ t (ht : t ∈ Ioc 0 T), ∀ x, HasDerivWithinAt (fun r ↦ f (x,r))
      (((A (x,t))⁻¹ * chartHessian (Fin n) slice(f,t) x (hs t ht x)).trace.re + h (x,t))
      (Iio t) t) (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |f (x,t)| ≤ M + C * t :=
  linear_heat_abs_le hc h₀ hh hp hs he x ht

example (hc : ContinuousOn f (univ ×ˢ Icc 0 T)) (h₀ : ∀ x, f (x,0) = 0)
    (hp : ∀ t ∈ Ioc 0 T, ∀ x, (A (x,t)).PosDef)
    (hs : ∀ t ∈ Ioc 0 T, ∀ x, ContDiffAt ℝ 2
      (slice(f,t) ∘ (chartAt V x).symm) (chartAt V x x))
    (he : ∀ t (ht : t ∈ Ioc 0 T), ∀ x, HasDerivWithinAt (fun r ↦ f (x,r))
      ((A (x,t))⁻¹ * chartHessian (Fin n) slice(f,t) x (hs t ht x)).trace.re
      (Iio t) t) (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) : f (x,t) = 0 := by
  have h := linear_heat_abs_le (M := 0) (C := 0) (h := fun _ ↦ 0) hc
    (fun y ↦ by simp [h₀]) (fun _ _ _ ↦ by simp) hp hs
    (fun r hr y ↦ by simpa only [add_zero] using he r hr y) x ht
  exact abs_nonpos_iff.mp (by simpa using h)

end Bound

namespace KAWA
open Matrix

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
variable {s : Finset X} {K : X → Set (Fin n → ℂ)} {α : ℝ} {e : X → Chart n X}
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {S : ℝ} {w : ℝ → ↥(closedForms n X)}
  {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "P" => ChartPoints s K

example (p : P) : p.2.val.2 ∈ K p.1 := p.2.property.2
example (p : P) : chartPoint e p =
    ((e p.1).val.symm p.2.val.2,⟨p.2.val.1,p.2.property.1⟩) := rfl

example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (hl : α < 1)
    (B : P → E →L[ℝ] M)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥(chartPieces s K α), ∀ u p,
      (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im)
    (htr : ∀ p q : P, chartPoint e p = chartPoint e q →
      let D := LinearMap.toMatrix' (fderiv ℂ ((e q.1).val ∘ (e p.1).val.symm) p.2.val.2).toLinearMap
      ∀ u, B p u = Dᴴ * B q u * D)
    (R : ↥(chartForcing s e K α)) (T : E →L[ℝ] ↥(chartForcing s e K α)) (I : E →L[ℝ] Z) :
    let A := fun p : P ↦ metricMatrix (w p.2.val.1) (e p.1) p.2.val.2
    ∃ (F : E → ↥(chartForcing s e K α) × Z) (D : E →L[ℝ] ↥(chartForcing s e K α) × Z),
      F 0 = (R,0) ∧ HasStrictFDerivAt F D 0 ∧
      (∀ u, (D u).2 = I u ∧ ∀ p : P, (D u).1.val.1 (chartPoint e p) =
        (T u).val.1 (chartPoint e p) - ((A p)⁻¹ * B p u).trace.re) ∧
      ∀ᶠ u in 𝓝 0, (F u).2 = I u ∧ ∀ p : P, 0 < (A p + B p u).det.re ∧
        (F u).1.val.1 (chartPoint e p) = R.val.1 (chartPoint e p) +
          ((T u).val.1 (chartPoint e p) - Real.log ((A p + B p u).det.re / (A p).det.re)) :=
  SmoothMetricFamily.exists_strict_residual hw hS hp hK hc hα hl B hb htr R T I

end KAWA

assert_no_sorry LeanGeometry.holderGraph.mulCLM
assert_no_sorry LeanGeometry.holderGraph.mulCLM_apply
assert_no_sorry LeanGeometry.holderGraph.exists_strict_log_ratio
assert_no_sorry LeanGeometry.holderGraph.exists_strict_log_det_ratio
assert_no_sorry LeanGeometry.holderGraph.exists_strict_descent
assert_no_sorry KAWA.exists_strict_parabolic_residual
assert_no_sorry KAWA.linear_heat_abs_le
assert_no_sorry KAWA.SmoothMetricFamily.exists_strict_residual
assert_no_sorry KAWA.ChartPoints
assert_no_sorry KAWA.chartPieces
assert_no_sorry KAWA.chartPoint
