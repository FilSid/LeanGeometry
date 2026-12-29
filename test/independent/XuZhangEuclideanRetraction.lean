module

import LeanGeometry.Geometry.Kahler.SubmersionBochner
import LeanGeometry.Bridges.Kahler.HorizontalRetraction
import LeanGeometry.Geometry.Kahler.HorizontalPlot
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex
open scoped Manifold ContDiff RealInnerProductSpace

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "T" => euclideanModelEquiv n

example (hw : IsPositiveForm w) (hc : IsCompleteMetric w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v,I • v])
    (Z : X → C)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      let H := {v | ∀ u, D u = 0 → realMetricPairing (w.val e z) (T u) (T v) = 0}
      (∀ u v, v ∈ H → realMetricPairing (w.val e z) (T u) (T v) =
        ⟪euclideanModelEquiv d (D u), euclideanModelEquiv d (D v)⟫) ∧
      Set.SurjOn D H Set.univ) :
    ∃ R : X → X, Continuous R ∧ (∀ x, Z (R x) = 0) ∧ (∀ x, R (R x) = R x) ∧
      (∀ x, Z x = 0 → R x = x) ∧
      ∀ x, ∃ σ : C → X, σ (Z x) = x ∧ (∀ b, Z (σ b) = b) ∧
        (∀ y, R y = R x ↔ σ (Z y) = y) ∧
        ∀ (e : Chart n X) z, σ z ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ σ) z := by
  obtain ⟨s,r,hz,hi,hs,hr,hss,hrr,hsr,_⟩ :=
    hw.exists_parallel_frame_of_holomorphic_submersion hR Z hh
      (fun e z h ↦ ⟨_, (hsub e z h).1, (hsub e z h).2⟩)
  obtain ⟨R,hcR,h0,hid,_,hσ⟩ :=
    hw.exists_horizontal_retraction hc s r Z hz hh hi hs hr hss hrr hsr
  refine ⟨R,hcR,h0,hid,?_,?_⟩
  · intro x hx
    obtain ⟨σ,_,_,hv,_⟩ := hσ x
    have h₁ := (hv (R x)).mp (hid x)
    have h₂ := (hv x).mp rfl
    rw [h0] at h₁
    rw [hx] at h₂
    exact h₁.symm.trans h₂
  · intro x
    obtain ⟨σ,_,hZ,hv,ha⟩ := hσ x
    exact ⟨σ,(hv x).mp rfl,hZ,hv,ha⟩

example {Ω : Set ℝ} (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    {γ : ℝ → X} (hγ : ContinuousOn γ Ω) {R : X → X} (hR : Continuous R)
    (hd : ∀ z ∈ Ω, ∀ (e q : Chart n X), γ z ∈ e.val.source → R (γ z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ R ∘ e.val.symm) (e.val (γ z)) ∧
      DifferentiableAt ℝ (e.val ∘ γ) z ∧
      ∀ v, fderiv ℂ (q.val ∘ R ∘ e.val.symm) (e.val (γ z))
        (fderiv ℝ (e.val ∘ γ) z v) = 0)
    (h0 : (0 : ℝ) ∈ Ω) (h1 : (1 : ℝ) ∈ Ω) : R (γ 0) = R (γ 1) :=
  eq_of_fderiv_comp_eq_zero ho hc hγ hR hd h0 h1

assert_no_sorry IsPositiveForm.exists_horizontal_retraction
assert_no_sorry eq_of_hasFDerivAt_chart_zero
assert_no_sorry eq_of_fderiv_comp_eq_zero
#print axioms IsPositiveForm.exists_horizontal_retraction
#print axioms eq_of_hasFDerivAt_chart_zero
#print axioms eq_of_fderiv_comp_eq_zero
