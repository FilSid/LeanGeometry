module

public import LeanGeometry.Geometry.Kahler.ConeRegular
public import LeanGeometry.Geometry.Kahler.ConeNormalization
public import LeanGeometry.Geometry.Kahler.ConePositivity
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Ring

/-! # Regular-locus rigidity from an invariant potential and a weak equation

The tests in this version of the argument in Xu–Zhang §4 are imposed on
the original potentials. Their translations by arbitrary real constants
are still admissible tests. This permits the same measure and the same
flow throughout the two normalizations and the energy argument.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set Real
open scoped Manifold ContDiff Topology

private theorem translate_tests {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f u B G U : Y → ℝ} {d : ℝ}
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ ∞ η → ContDiff ℝ ∞ ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (u x) * d +
        deriv η (f x) * ψ (u x) * (B x - G x) + η (f x) * deriv ψ (u x) * U x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0)
    {g v : Y → ℝ} {a b : ℝ} (hg : ∀ x, g x = a + f x) (hv : ∀ x, v x = b + u x)
    (η ψ : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hcut : ∃ c, ∀ t, c ≤ t → η t = 0) :
    let H := fun x ↦ η (g x) * ψ (v x) * d +
      deriv η (g x) * ψ (v x) * (B x - G x) + η (g x) * deriv ψ (v x) * U x
    Integrable H μ ∧ (∫ x, H x ∂μ) = 0 := by
  obtain ⟨c, hc⟩ := hcut
  have h := htest (fun t ↦ η (a + t)) (fun t ↦ ψ (b + t))
    (hη.comp (contDiff_const.add contDiff_id)) (hψ.comp (contDiff_const.add contDiff_id))
    ⟨c - a, fun t ht ↦ hc _ (by linarith)⟩
  simpa only [deriv_comp_const_add, hg, hv] using h

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem gradientSq_shift (hw : IsPositiveForm w) {f g : FunR}
    {c : ℝ} (hc : ∀ x, g x = c + f x) : hw.gradientSq g = hw.gradientSq f := by
  funext x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hg : g ∘ e.val.symm = fun y ↦ c + (f ∘ e.val.symm) y := funext fun _ ↦ hc _
  have he : (globalDC n X g).val e (e.val x) = (globalDC n X f).val e (e.val x) := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [globalDC_apply g e hz, globalDC_apply f e hz, hg, fderiv_const_add]
  have hv : hw.chartGradient g e (e.val x) = hw.chartGradient f e (e.val x) := by
    rw [chartGradient, he, chartGradient]
  change w.val e (e.val x) ![hw.chartGradient g e (e.val x),
    Complex.I • hw.chartGradient g e (e.val x)] = _
  rw [hv]
  rfl

/-- Regular-locus conclusions for the original soliton and a single radial
coordinate. The smooth test identity uses the derivative of φ along the given flow.
Its derivation by singular integration by parts is a separate input. -/
theorem rigidity_of_smooth_tests [MeasurableSpace X] [OpensMeasurableSpace X]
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
    κ = 2 * n ∧ (∃ b : ℝ, ∀ x, φ x = b + f x) ∧ hw.ricci = 0 ∧ ddC n X f = w ∧
    ∃ c : ℝ,
      let g : FunR := ContMDiffMap.const c + f
      ddC n X g = w ∧ (∀ (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient g e z = hw.chartGradient f e z) ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x = 0 ↔ ∀ t, Φ t x = x) ∧
      (∀ x, hw.gradientSq g x = 2 * g x) ∧
      (∀ x t, g (Φ t x) = exp (2 * t) * g x) ∧
      let P := {x : X // 0 < g x}
      ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
        (∀ r p, (e (r,p)).val = Φ (log r.val) p.val.val) ∧
        (∀ x, (e.symm x).1.val = √(2 * g x.val)) ∧
        (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * g x.val))) x.val) := by
  obtain ⟨c, hc⟩ := hw.exists_add_const_of_invariant_potential f φ hp ha hi
  let g : FunR := ContMDiffMap.const c + f
  let p : FunR := ContMDiffMap.const (-L) + φ
  have hgrad (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      hw.chartGradient g e z = hw.chartGradient f e z := (hc.2 e z hz).1
  have hpair (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient g e z) = 2 * g (e.val.symm z) :=
    (hc.2 e z hz).2
  have hΦ (x : X) (t : ℝ) (e : Chart n X) (hx : Φ t x ∈ e.val.source) :
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient g e (e.val (Φ t x))) t := by
    rw [hgrad e _ (e.val.map_source hx)]
    exact hflow x t e hx
  have hbound := hw.bounds_of_backward_orbits Φ hΦ hpair hb
  have hB (x : X) : deriv (fun s ↦ φ (Φ s x)) 0 = 2 * g x := by
    have h := hw.hasDerivAt_gradient_flow Φ hΦ φ (fun y ↦ 2 * g y) hpair x 0
    rw [Φ.map_zero_apply] at h
    exact h.deriv
  have hgp (x : X) : g x = c + f x := rfl
  have huv (x : X) : (p - g) x = (-L - c) + (φ - f) x := by
    change -L + φ x - (c + f x) = (-L - c) + (φ x - f x)
    ring
  have henergy := hw.gradientSq_shift hgp
  have hd : ddC n X g = ddC n X f := hc.1
  have hd' : ddC n X p = w := by
    have hz : ddC n X (ContMDiffMap.const (-L)) = 0 :=
      ddC_zero_of_locally_constant _ (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    rw [show p = ContMDiffMap.const (-L) + φ from rfl, map_add, hz, zero_add, hp]
  have hnonneg (x : X) : 0 ≤ p x := by
    change 0 ≤ -L + φ x
    linarith only [(hbound x).2.1]
  have hpair' (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      fderiv ℝ (p ∘ e.val.symm) z (hw.chartGradient g e z) = 2 * g (e.val.symm z) := by
    have he : p ∘ e.val.symm = fun y ↦ -L + (φ ∘ e.val.symm) y := rfl
    rw [he, fderiv_const_add, hpair e z hz]
  have htest' := translate_tests (u := fun x ↦ φ x - f x)
    (B := fun x ↦ deriv (fun s ↦ φ (Φ s x)) 0) (G := hw.gradientSq f)
    (U := hw.gradientSq (φ - f)) (d := 2 * n - κ) htest hgp
    (v := fun x ↦ p x - g x) huv
  simp only [hB, ← henergy, ← hw.gradientSq_shift huv] at htest'
  obtain ⟨hk, ⟨b, he⟩, hr, hdd, hen⟩ := hw.ricci_eq_zero_of_smooth_tests
    (κ := κ) (by rw [hd, hs]) hd' (fun x ↦ (hbound x).1) hnonneg
    (by rw [henergy]; exact hG) hpair' htest'
  have he' (x : X) : φ x = (L + b + c) + f x := by
    have hh : -L + φ x = b + (c + f x) := he x
    linarith only [hh]
  exact ⟨hk, ⟨_, he'⟩, hr, hd.symm.trans hdd, c, hdd, hgrad, fun x ↦ (hbound x).1,
    fun x ↦ (hbound x).2.2.2, hen, (hw.potential_flow Φ hen hΦ).2, hw.radial_homeomorph Φ hen hΦ⟩

/-- The invariant potential gives rigidity when the weak equation is known for all C¹ products. -/
theorem rigidity_of_invariant_potential [MeasurableSpace X] [OpensMeasurableSpace X]
    [PreconnectedSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]
    (hw : IsPositiveForm w) {f φ : FunR} {κ L C : ℝ}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hb : ∀ x, ∀ᶠ t in atBot, φ (Φ t x) ∈ Icc L C) (hG : Integrable (hw.gradientSq f) μ)
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ 1 η → ContDiff ℝ 1 ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (φ x - f x) * (2 * n - κ) +
        deriv η (f x) * ψ (φ x - f x) *
          (deriv (fun s ↦ φ (Φ s x)) 0 - hw.gradientSq f x) +
        η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0) :
    κ = 2 * n ∧ (∃ b : ℝ, ∀ x, φ x = b + f x) ∧ hw.ricci = 0 ∧ ddC n X f = w ∧
    ∃ c : ℝ,
      let g : FunR := ContMDiffMap.const c + f
      ddC n X g = w ∧ (∀ (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient g e z = hw.chartGradient f e z) ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x = 0 ↔ ∀ t, Φ t x = x) ∧
      (∀ x, hw.gradientSq g x = 2 * g x) ∧
      (∀ x t, g (Φ t x) = exp (2 * t) * g x) ∧
      let P := {x : X // 0 < g x}
      ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
        (∀ r p, (e (r,p)).val = Φ (log r.val) p.val.val) ∧
        (∀ x, (e.symm x).1.val = √(2 * g x.val)) ∧
        (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * g x.val))) x.val) :=
  hw.rigidity_of_smooth_tests (κ := κ) hs hp ha hi Φ hflow hb hG
    (fun η ψ hη hψ ↦ htest η ψ (hη.of_le (by simp)) (hψ.of_le (by simp)))

end LeanGeometry.Kahler.IsPositiveForm
