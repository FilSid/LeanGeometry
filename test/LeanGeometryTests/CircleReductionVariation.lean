module

import LeanGeometry.Geometry.Kahler.CircleReductionVariation
import LeanGeometry.Bridges.Kahler.ShrinkerFlowJacobian
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Filter
open scoped ContDiff Manifold Topology

variable {m : ℕ} {s : ℝ} {z : Fin m → ℂ}
local notation "V" => (Fin m → ℂ)
local notation "A" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : A)

variable {y : ℝ × (Fin m → ℂ) → ℝ} {P : (Fin (m + 1) → ℂ) → ℝ}

example : circleReductionFamily y s = circleReductionSection (fun x ↦ y (s, x)) := rfl

example (a : ℝ) : circleReductionPotential a P y s =
    P ∘ circleReductionFamily y s + (2 * a * s) • (fun x ↦ y (s, x)) := rfl

example {Q : ℝ → V → ℝ} {U : V → ℝ}
    (hQ : ContDiffAt ℝ 3 (Function.uncurry Q) (s, z))
    (h : ∀ᶠ x in 𝓝 z, HasDerivAt (fun t ↦ Q t x) (U x) s) :
    HasDerivAt (fun t ↦ localDDC (Q t) z) (localDDC U z) s :=
  hasDerivAt_localDDC hQ h

example {r : ℕ∞ω} (hy : ContDiffAt ℝ r y (s, z)) :
    ContDiffAt ℝ r (Function.uncurry (circleReductionFamily y)) (s, z) :=
  contDiffAt_circleReductionFamily hy

example (a : ℝ) {r : ℕ∞ω} (hy : ContDiffAt ℝ r y (s, z))
    (hP : ContDiffAt ℝ r P (circleReductionFamily y s z)) :
    ContDiffAt ℝ r (Function.uncurry (circleReductionPotential a P y)) (s, z) :=
  contDiffAt_circleReductionPotential a hy hP

example (hy : DifferentiableAt ℝ y (s, z)) :
    HasDerivAt (fun t ↦ circleReductionFamily y t z)
      (deriv (fun t ↦ y (t, z)) s • (I • η)) s :=
  hasDerivAt_circleReductionFamily hy

example (a : ℝ)
    (hy : DifferentiableAt ℝ y (s, z))
    (hP : DifferentiableAt ℝ P (circleReductionFamily y s z))
    (hd : fderiv ℝ P (circleReductionFamily y s z) (I • η) = -(2 * a * s)) :
    HasDerivAt (fun t ↦ circleReductionPotential a P y t z) (2 * a * y (s, z)) s :=
  hasDerivAt_circleReductionPotential a hy hP hd

example (a : ℝ)
    (hy : ContDiffAt ℝ 3 y (s, z)) (hP : ContDiffAt ℝ 3 P (circleReductionFamily y s z))
    (hd : ∀ᶠ x in 𝓝 z, fderiv ℝ P (circleReductionFamily y s x) (I • η) = -(2 * a * s)) :
    HasDerivAt (fun t ↦ localDDC (circleReductionPotential a P y t) z)
      ((2 * a) • localDDC (fun x ↦ y (s, x)) z) s :=
  hasDerivAt_localDDC_circleReductionPotential a hy hP hd

example {a : ℝ} (ha : a ≠ 0)
    (hy : ContDiffAt ℝ 3 y (s, z)) (hP : ContDiffAt ℝ 3 P (circleReductionFamily y s z))
    (hd : ∀ᶠ x in 𝓝 z, fderiv ℝ P (circleReductionFamily y s x) (I • η) = -(2 * a * s)) :
    HasDerivAt (fun t ↦ a⁻¹ • localDDC (circleReductionPotential a P y t) z)
      ((2 : ℝ) • localDDC (fun x ↦ y (s, x)) z) s :=
  hasDerivAt_circleReductionForm ha hy hP hd

example {a : ℝ} (ha : a ≠ 0)
    (hy : ContDiffAt ℝ 3 y (s, z)) (hP : ContDiffAt ℝ 3 P (circleReductionFamily y s z))
    (hd : ∀ᶠ t in 𝓝 s, ∀ᶠ x in 𝓝 z,
      fderiv ℝ P (circleReductionFamily y t x) η = 0 ∧
      fderiv ℝ P (circleReductionFamily y t x) (I • η) = -(2 * a * t))
    (w : A → A [⋀^Fin 2]→L[ℝ] ℝ)
    (hw : ∀ᶠ t in 𝓝 s, localDDC P (circleReductionFamily y t z) =
      a • w (circleReductionFamily y t z)) :
    HasDerivAt (fun t ↦ (w (circleReductionFamily y t z)).compContinuousLinearMap
      (fderiv ℝ (circleReductionFamily y t) z))
      ((2 : ℝ) • localDDC (fun x ↦ y (s, x)) z) s :=
  hasDerivAt_circleReductionPullback ha hy hP hd w hw

-- For a normalized moment component the two vertical derivatives follow
-- from the circle action. The shrinker equation supplies the pulled-back form.
example {X : Type*} [TopologicalSpace X] [T3Space X] [ChartedSpace A X]
    [IsManifold 𝓘(ℂ, A) ω X] [MulAction Circle X] [ContinuousSMul Circle X]
    {w : ↥(closedForms (m + 1) X)} {a : ℝ} {f u : C^∞⟮𝓘(ℝ, A), X; ℝ⟯}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, A) 𝓘(ℂ, A) ω (fun x : X ↦ g • x))
    (hf : ∀ (g : Circle) (x : X), f (g • x) = f x)
    (hgen : ∀ (x : X) (q : Chart (m + 1) X), x ∈ q.val.source →
      HasDerivAt (fun t ↦ q.val (Circle.exp t • x))
        (I • hs.positive.chartGradient u q (q.val x)) 0)
    (hm : ∀ x, hs.positive.momentOperator f a u x = 0)
    (e : Chart (m + 1) X) (G : A → A) (hy : ContDiffAt ℝ 3 y (s, z))
    (hc : ∀ᶠ p in 𝓝 (circleReductionFamily y s z), G p ∈ e.val.target ∧
      ContDiffAt ℂ ω G p ∧ (fderiv ℂ G p).IsInvertible ∧
      fderiv ℂ G p η = I • hs.positive.chartGradient u e (G p))
    (hl : ∀ᶠ t in 𝓝 s, ∀ᶠ x in 𝓝 z, u (e.val.symm (G (circleReductionFamily y t x))) = t) :
    let b := fun p ↦ (w.val e (G p)).compContinuousLinearMap (fderiv ℝ G p)
    HasDerivAt (fun t ↦ (b (circleReductionFamily y t z)).compContinuousLinearMap
      (fderiv ℝ (circleReductionFamily y t) z))
      ((2 : ℝ) • localDDC (fun x ↦ y (s, x)) z) s := by
  intro b
  obtain ⟨hz, hG, hi, _⟩ := hc.self_of_nhds
  have hP := hs.positive.pullbackReductionPotential_smooth f e G hz hG hi
  have hσ := (contDiffAt_circleReductionFamily hy).continuousAt
  have ht : ContinuousAt (fun t : ℝ ↦ (t, z)) s := continuousAt_id.prodMk continuousAt_const
  have hv := (hσ.comp (f := fun t ↦ (t, z)) ht).eventually hc
  refine hasDerivAt_circleReductionPullback hs.scale_pos.ne' hy (hP.of_le (by simp)) ?_ b ?_
  · have hd := hσ.eventually hc.eventually_nhds
    filter_upwards [ht.eventually hd.eventually_nhds, hl] with t htc htl
    have hx : ContinuousAt (fun x : V ↦ (t, x)) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hx.eventually htc, htl] with x hxc hxl
    obtain ⟨h₁, h₂, h₃, _⟩ := hxc.self_of_nhds
    have h := hs.positive.fderiv_pullbackReductionPotential f u hhol hf hgen e G h₁ h₂ h₃
      (v := η) (hxc.mono fun _ hp ↦ hp.2.2.2) (hm _)
    exact ⟨h.1, h.2.trans (by erw [hxl, neg_mul, neg_mul])⟩
  · filter_upwards [hv] with t h
    exact hs.localDDC_pullbackReductionPotential_eq e G h.1 h.2.1 h.2.2.1

assert_no_sorry LeanGeometry.Kahler.hasDerivAt_localDDC
assert_no_sorry LeanGeometry.Kahler.circleReductionFamily
assert_no_sorry LeanGeometry.Kahler.circleReductionPotential
assert_no_sorry LeanGeometry.Kahler.contDiffAt_circleReductionFamily
assert_no_sorry LeanGeometry.Kahler.contDiffAt_circleReductionPotential
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_circleReductionFamily
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_circleReductionPotential
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_localDDC_circleReductionPotential
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_circleReductionForm
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_circleReductionPullback
