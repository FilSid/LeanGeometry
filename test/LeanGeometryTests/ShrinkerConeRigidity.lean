module

import LeanGeometry.Geometry.Kahler.ConeRigidity
import LeanGeometry.Geometry.Kahler.ConeMetric
import Mathlib.Util.AssertNoSorry

/-! The radial homeomorphism and the metric use one and the same shift. -/

open LeanGeometry.Kahler KAWA Filter MeasureTheory Set Real
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [MeasurableSpace X] [OpensMeasurableSpace X]
    [PreconnectedSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]
    (hw : IsPositiveForm w) {f φ : FunR} {κ L C : ℝ}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hb : ∀ x, ∀ᶠ t in atBot, φ (Φ t x) ∈ Icc L C) (hG : Integrable (hw.gradientSq f) μ)
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ ∞ η → ContDiff ℝ ∞ ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (φ x - f x) * (2 * n - κ) +
        deriv η (f x) * ψ (φ x - f x) *
          (deriv (fun s ↦ φ (Φ s x)) 0 - hw.gradientSq f x) +
        η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0) :
    κ = 2 * n ∧ hw.ricci = 0 ∧ (∃ b : ℝ, ∀ x, φ x = b + f x) ∧
    ∃ c : ℝ,
      let g : FunR := ContMDiffMap.const c + f
      let P := {x : X // 0 < g x}
      (∀ x, g x = 0 ↔ ∀ t, Φ t x = x) ∧
      (∃ A : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
        ∀ r p, (A (r,p)).val = Φ (log r.val) p.val.val) ∧
      ∀ (e q : Chart n X) (z : V), z ∈ e.val.target → 2 * g (e.val.symm z) = 1 →
      ∀ r : ℝ, 0 < r → Φ (log r) (e.val.symm z) ∈ q.val.source →
        ContDiffAt ℂ 2 (q.val ∘ Φ (log r) ∘ e.val.symm) z →
        DifferentiableAt ℝ (fun p : ℝ × V ↦ q.val (Φ p.1 (e.val.symm p.2))) (log r,z) →
      ∀ (a b : ℝ) (u v : V), fderiv ℝ (g ∘ e.val.symm) z u = 0 →
        fderiv ℝ (g ∘ e.val.symm) z v = 0 →
        let F := fun p : ℝ × V ↦ q.val (Φ (log p.1) (e.val.symm p.2))
        let D := fderiv ℝ F (r,z)
        w.val q (F (r,z)) ![D (a,u), Complex.I • D (b,v)] =
          a * b + r ^ 2 * w.val e z ![u, Complex.I • v] := by
  obtain ⟨hk, he, hr, _, c, hd, hgrad, _, hfix, hen, _, A, hA, _⟩ :=
    hw.rigidity_of_smooth_tests hs hp ha hi Φ hflow hb hG htest
  refine ⟨hk, hr, he, c, hfix, ⟨A, hA⟩, ?_⟩
  intro e q z hz hu r hpos hx hh ha'
  refine hw.radial_metric Φ hd hen ?_ e q hz hu hpos hx hh ha'
  intro y t a hy
  rw [hgrad a _ (a.val.map_source hy)]
  exact hflow y t a hy

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rigidity_of_smooth_tests
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rigidity_of_invariant_potential
