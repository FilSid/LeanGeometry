module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedDeterminant
import Mathlib.Util.AssertNoSorry

/-! Determinants on overlaps and the invariant logarithmic volume on a slice. -/

open LeanGeometry.Kahler KAWA Filter Matrix MulAction
open scoped Manifold ContDiff Topology

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (L : (ι → ℂ) →L[ℂ] (ι → ℂ))
    (h : ∀ v r, (star v ⬝ᵥ (P *ᵥ r)).im = (star (L v) ⬝ᵥ (Q *ᵥ L r)).im) :
    P.det = (Complex.normSq L.toLinearMap.det : ℂ) * Q.det :=
  det_eq_normSq_mul_of_im_pairing L h

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "V" => (Fin m → ℂ)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

example {z v : V} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    {A : V → V} {B : V → ℂ} (ha : ContDiffAt ℂ ω A z) (hb : ContDiffAt ℂ ω B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) :
    ∀ᶠ a in 𝓝 z, (C.reducedMatrix a).det =
      (Complex.normSq (fderiv ℂ A a).toLinearMap.det : ℂ) * (D.reducedMatrix (A a)).det :=
  C.eventually_det_reducedMatrix_transition D hh hp hz hv hg ha hb htr

example {z : V} (hz : z ∈ C.U) (g : stabilizer Circle x.val) :
    (C.reducedMatrix (C.ρ g z)).det = (C.reducedMatrix z).det :=
  C.det_reducedMatrix_invariant hh hp hz g

example {z : V} (hz : z ∈ C.U) (g : stabilizer Circle x.val) :
    Real.log (C.reducedMatrix (C.ρ g z)).det.re = Real.log (C.reducedMatrix z).det.re := by
  rw [C.det_reducedMatrix_invariant hh hp hz g]

assert_no_sorry LeanGeometry.Kahler.det_eq_normSq_mul_of_im_pairing
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.eventually_det_reducedMatrix_transition
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.det_reducedMatrix_invariant
