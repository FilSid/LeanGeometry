module

public import LeanGeometry.Geometry.Kahler.ConeGradient
public import LeanGeometry.Geometry.Kahler.ConeEnergy
public import LeanGeometry.Geometry.Kahler.ConeFlow
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Ricci vanishing on the regular locus from a global potential and a weak identity

The singular integration by parts and construction of a global potential in
Xu–Zhang §4 precede this step. Both the Ricci form and the energies in the
weak identity use a single Kähler form. The regular locus may include the
vertex. The radial chart uses only the open set where the potential is positive.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set Real
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem locally_constant_of_gradientSq_eq_zero (hw : IsPositiveForm w) (f : FunR)
    (h : ∀ x, hw.gradientSq f x = 0) : IsLocallyConstant (f : X → ℝ) := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have hd := f.contMDiff.mdifferentiable (by simp)
  apply hd.isLocallyConstant_of_mfderiv_eq_zero
  intro x
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  rw [mfderiv, ite_eq_left (hd x), ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact (hw.gradientSq_eq_zero_iff f e (e.val.map_source hx)).mp (h _)

/-- The smooth product test identity gives the drift coefficient, equality of the two
potentials up to a constant, the full Ricci form and the real gradient length. -/
theorem ricci_eq_zero_of_smooth_tests [MeasurableSpace X] [OpensMeasurableSpace X]
    [PreconnectedSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]
    (hw : IsPositiveForm w) {f φ : FunR} {κ : ℝ}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x)
    (hi : Integrable (hw.gradientSq f) μ)
    (hpair : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) = 2 * f (e.val.symm z))
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ ∞ η → ContDiff ℝ ∞ ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (φ x - f x) * (2 * n - κ) +
        deriv η (f x) * ψ (φ x - f x) * (2 * f x - hw.gradientSq f x) +
        η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0) :
    κ = 2 * n ∧ (∃ c : ℝ, ∀ x, φ x = c + f x) ∧
      hw.ricci = 0 ∧ ddC n X f = w ∧ ∀ x, hw.gradientSq f x = 2 * f x := by
  obtain ⟨hd, hu⟩ := drift_and_energy_eq_zero_of_smooth_tests
    (u := fun x ↦ φ x - f x) (d := 2 * n - κ) hf
    (fun x ↦ by rw [← zero_sub (f x)]; exact sub_le_sub (hφ x) le_rfl)
    (hw.gradientSq_nonneg f) hi (hw.gradientSq_continuous (φ - f))
    (hw.gradientSq_nonneg (φ - f)) htest
  have hl := hw.locally_constant_of_gradientSq_eq_zero (φ - f) hu
  obtain ⟨p,_⟩ := nonempty_of_measureReal_ne_zero (measureReal_univ_pos (μ := μ)).ne'
  have he (x : X) : φ x = (φ p - f p) + f x :=
    sub_eq_iff_eq_add.mp (hl.apply_eq_of_preconnectedSpace x p)
  have hdif := ddC_zero_of_locally_constant (φ - f) ((IsLocallyConstant.iff_eventually_eq _).mp hl)
  rw [map_sub, hp] at hdif
  have hdd := (sub_eq_zero.mp hdif).symm
  rw [hdd] at hs
  refine ⟨(sub_eq_zero.mp hd).symm, ⟨_, he⟩, add_right_cancel (hs.trans (zero_add w).symm),
    hdd, ?_⟩
  intro x
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := hpair e _ (e.val.map_source hx)
  have hcomp : φ ∘ e.val.symm = fun y ↦ φ p - f p + (f ∘ e.val.symm) y :=
    funext fun y ↦ he (e.val.symm y)
  rw [hcomp, fderiv_const_add, ← hw.chartGradient_pairing f e (e.val.map_source hx),
    ← hw.gradientSq_apply f e (e.val.map_source hx), e.val.left_inv hx] at h
  exact h

/-- The regular-locus conclusion also follows from the identity for all C¹ products. -/
theorem ricci_eq_zero_of_product_tests [MeasurableSpace X] [OpensMeasurableSpace X]
    [PreconnectedSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]
    (hw : IsPositiveForm w) {f φ : FunR} {κ : ℝ}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x)
    (hi : Integrable (hw.gradientSq f) μ)
    (hpair : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) = 2 * f (e.val.symm z))
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ 1 η → ContDiff ℝ 1 ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (φ x - f x) * (2 * n - κ) +
        deriv η (f x) * ψ (φ x - f x) * (2 * f x - hw.gradientSq f x) +
        η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0) :
    κ = 2 * n ∧ (∃ c : ℝ, ∀ x, φ x = c + f x) ∧
      hw.ricci = 0 ∧ ddC n X f = w ∧ ∀ x, hw.gradientSq f x = 2 * f x :=
  hw.ricci_eq_zero_of_smooth_tests (κ := κ) hs hp hf hφ hi hpair
    (fun η ψ hη hψ ↦ htest η ψ (hη.of_le (by simp)) (hψ.of_le (by simp)))

/-- The orbit equation is forced by the actual gradient flow and its energy.
Its homogeneity conclusion also applies where the energy vanishes. -/
theorem potential_flow (hw : IsPositiveForm w) {f : FunR} (Φ : Flow ℝ X)
    (hen : ∀ x, hw.gradientSq f x = 2 * f x)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t) :
    (∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * f (Φ t x)) t) ∧
    (∀ x t, f (Φ t x) = exp (2 * t) * f x) := by
  suffices hd : ∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * f (Φ t x)) t from
    ⟨hd, Φ.eq_exp_mul_of_hasDerivAt hd⟩
  intro x t
  let e : Chart n X := achart V (Φ t x)
  have hx : Φ t x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hh := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t (hflow x t e hx)
  rw [← hw.chartGradient_pairing f e hz, ← hw.gradientSq_apply f e hz,
    e.val.left_inv hx, hen] at hh
  apply hh.congr_of_eventuallyEq
  have hc : Continuous (fun s ↦ Φ s x) := Φ.continuous continuous_id continuous_const
  filter_upwards [hc.continuousAt.eventually (e.val.open_source.eventually_mem hx)] with s hs
  exact congrArg f (e.val.left_inv hs).symm


/-- A zero of f in the regular locus is allowed. The splitting chart and
its inverse use the same flow, restricted to the positive set of f. -/
theorem radial_homeomorph (hw : IsPositiveForm w) {f : FunR} (Φ : Flow ℝ X)
    (hen : ∀ x, hw.gradientSq f x = 2 * f x)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t) :
    let P := {x : X // 0 < f x}
    ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * f x.val) = 1}) ≃ₜ P,
      (∀ r p, (e (r,p)).val = Φ (log r.val) p.val.val) ∧
      (∀ x, (e.symm x).1.val = √(2 * f x.val)) ∧
      (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * f x.val))) x.val) := by
  intro P
  obtain ⟨hd,he⟩ := hw.potential_flow Φ hen hflow
  have hi : IsInvariant Φ {x | 0 < f x} := by
    intro t x hx
    change 0 < f (Φ t x)
    rw [he]
    exact mul_pos (exp_pos _) hx
  obtain ⟨e,h₁,h₂,h₃⟩ := (Φ.restrict hi).exists_radial_homeomorph
    (f := fun x : P ↦ f x.val) (f.contMDiff.continuous.comp continuous_subtype_val)
    (fun x ↦ x.property) (fun x t ↦ hd x.val t)
  exact ⟨e, fun r p ↦ congrArg Subtype.val (h₁ r p), h₂,
    fun x ↦ congrArg Subtype.val (h₃ x)⟩

end LeanGeometry.Kahler.IsPositiveForm
