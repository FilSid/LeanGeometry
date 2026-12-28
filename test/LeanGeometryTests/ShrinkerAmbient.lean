module

import LeanGeometry.Bridges.Kahler.AmbientRigidity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter MeasureTheory Set Real Topology
open scoped Manifold ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  [SigmaCompactSpace X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X


example [ConnectedSpace X] (hw : IsPositiveForm w) {f φ : FunR}
    (heq : hw.ricci + ddC n X f = w) (hwφ : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hrot : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0)
    (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    {i : X → Y} (hi : IsEmbedding i) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (i x) = f x)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (α : ι → ℝ) (hc : Continuous h)
    (hr : ∀ y, h y ≠ 0 ↔ y ∈ range i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((h ∘ i) ∘ e.val.symm) z)
    (hs : ∀ x t k, h (i (Φ t x)) k = (exp (α k * t) : ℂ) * h (i x) k)
    {d : ℕ} {q : Y → Fin d → ℂ} (hq : IsEmbedding q) {o : Y} (ho : q o = 0)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k)
    (hscale : ∀ x t k, q (i (Φ t x)) k = (exp (β k * t) : ℂ) * q (i x) k)
    (hb : ∀ y : Y, ∃ D : ℝ, ∀ᶠ z in 𝓝 y, ∀ x, i x = z → |φ x| ≤ D) :
    (∀ x, hw.driftLaplacian f (φ - f) x = 0) ∧
    (∃ b : ℝ, ∀ x, φ x = b + f x) ∧ hw.ricci = 0 ∧ ddC n X f = w ∧
    ∃ c : ℝ,
      let g : FunR := ContMDiffMap.const c + f
      ddC n X g = w ∧ (∀ (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient g e z = hw.chartGradient f e z) ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x = 0 ↔ i x = o) ∧
      (∀ x, hw.gradientSq g x = 2 * g x) ∧
      (∀ x t, g (Φ t x) = exp (2 * t) * g x) ∧
      let P := {x : X // 0 < g x}
      ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
        (∀ r p, (e (r,p)).val = Φ (log r.val) p.val.val) ∧
        (∀ x, (e.symm x).1.val = √(2 * g x.val)) ∧
        (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * g x.val))) x.val) :=
  hw.rigidity_of_homogeneous heq hwφ ha hrot hm hG hi hF hlow hf Φ hflow h α hc hr hh hs
    hq ho hβ hscale hb

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rigidity_of_homogeneous
