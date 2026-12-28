module

import LeanGeometry.Bridges.Kahler.HomogeneousCutoff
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

example (hw : IsPositiveForm w) (f : FunR)
    (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    {i : X → Y} (hi : IsInducing i) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (i x) = f x)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (α : ι → ℝ) (hc : Continuous h)
    (hr : ∀ y, h y ≠ 0 ↔ y ∈ range i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((h ∘ i) ∘ e.val.symm) z)
    (hs : ∀ x t k, h (i (Φ t x)) k = (exp (α k * t) : ℂ) * h (i x) k) :
    hw.HasSublevelCutoffs f :=
  hw.hasSublevelCutoffs_of_homogeneous f hm hG hi hF hlow hf Φ hflow h α hc hr hh hs

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasSublevelCutoffs_of_homogeneous
