module

public import LeanGeometry.Bridges.Kahler.WeightedStokes
public import LeanGeometry.Geometry.Kahler.ConeRigidity
import LeanGeometry.Geometry.Kahler.ConeProductTest

/-! # Rigidity on the regular locus from geometric cutoffs

The weighted measure here is fixed by ω and f. The only moments used
from Xu–Zhang Definition 2.7 are orders zero and two. The cutoff family
has bounded total energy and vanishing energy on the inner sublevel.
Neither the drift constant nor the weak product identities are inputs.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter MeasureTheory Set Real
open scoped Manifold ContDiff Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Geometric cutoff condition used for the two families of tests in §4.
The larger support level and the energy bound may depend on b. -/
@[expose] def HasSublevelCutoffs (hw : IsPositiveForm w) (f : FunR) : Prop :=
  letI : MeasurableSpace X := borel X
  ∀ b : ℝ, ∃ (B M : ℝ) (χ : ℕ → FunR),
    (∀ j, HasCompactSupport (χ j)) ∧ (∀ j x, χ j x ∈ Icc (0 : ℝ) 1) ∧
    (∀ j x, χ j x ≠ 0 → f x ≤ B) ∧
    (∀ x, f x ≤ b → Tendsto (fun j ↦ χ j x) atTop (𝓝 1)) ∧
    (∀ j, (∫ x, hw.gradientSq (χ j) x ∂(hw.weightedVolume f)) ≤ M) ∧
    Tendsto (fun j ↦ ∫ x in {x | f x ≤ b}, hw.gradientSq (χ j) x ∂(hw.weightedVolume f))
      atTop (𝓝 0)

/-- Apply the regular-locus argument to the original unnormalized potentials
using only the compact support theorem and the cutoff estimates. -/
theorem rigidity_of_cutoffs [ConnectedSpace X]
    (hw : IsPositiveForm w) {f φ : FunR} {L C : ℝ}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hb : ∀ x, ∀ᶠ t in atBot, φ (Φ t x) ∈ Icc L C)
    (hlow : ∃ a, ∀ x, a ≤ f x)
    (hu : ∀ b : ℝ, ∃ D, ∀ x, f x ≤ b → |φ x - f x| ≤ D)
    (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    (hcut : hw.HasSublevelCutoffs f) :
    (∀ x, hw.driftLaplacian f (φ - f) x = 0) ∧
    (∃ b : ℝ, ∀ x, φ x = b + f x) ∧ hw.ricci = 0 ∧ ddC n X f = w ∧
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
  let μ := hw.weightedVolume f
  let : IsFiniteMeasure μ := hm
  let : μ.IsOpenPosMeasure := hw.weightedVolume_isOpenPosMeasure f
  obtain ⟨c,d,hpair,hd⟩ := hw.exists_const_driftLaplacian hs hp ha hi
  have hc (T : FunR) (ht : HasCompactSupport T) :
      (∫ x, T x * d + hw.gradientPair T (φ - f) x ∂μ) = 0 := by
    simpa only [hd] using hw.integral_driftLaplacian f (φ - f) T ht
  have hB (x : X) : deriv (fun s ↦ φ (Φ s x)) 0 = 2 * (c + f x) := by
    have h := hw.hasDerivAt_gradient_flow Φ hflow φ (hw.gradientPair φ f)
      (fun e _ hz ↦ (hw.gradientPair_apply φ f e hz).symm) x 0
    rw [Φ.map_zero_apply] at h
    exact h.deriv.trans (hpair x)
  have H := hw.rigidity_of_smooth_tests (μ := μ) (κ := 2 * n - d) hs hp
    (fun e z hz ↦ (ha e z hz).differentiableAt (by simp)) hi Φ hflow hb hG (by
      intro η ψ hη hψ hb'
      simp only [sub_sub_cancel, hB]
      exact hw.product_tests_of_compact_support f φ hlow hu hpair hG hcut hc η ψ hη hψ hb')
  exact ⟨fun x ↦ (hd x).trans (sub_eq_self.mp H.1), H.2⟩

end LeanGeometry.Kahler.IsPositiveForm
