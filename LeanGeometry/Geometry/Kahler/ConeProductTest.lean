module

public import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import LeanGeometry.Geometry.Kahler.ConeTestBounds
import LeanGeometry.Geometry.Kahler.GradientTest
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # Product tests on the regular locus

In Xu–Zhang §4, smooth compact tests give finite energy on every
sublevel. We apply the compact identity to χ η(f) ψ(φ−f). The only
energy of χ needed to remove it from this identity is on the sublevel
supporting η(f), where it tends to zero. Total cutoff energy is allowed
to stay bounded away from zero.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MeasurableSpace X] {μ : Measure X}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem cutoff_product_test (hw : IsPositiveForm w) (f φ χ : FunR)
    {c d : ℝ} (hc : HasCompactSupport χ)
    (hpair : ∀ x, hw.gradientPair φ f x = 2 * (c + f x))
    (htest : ∀ T : FunR, HasCompactSupport T →
      (∫ x, T x * d + hw.gradientPair T (φ - f) x ∂μ) = 0)
    {η ψ : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ) :
    let H := fun x ↦ η (f x) * ψ (φ x - f x) * d +
      deriv η (f x) * ψ (φ x - f x) * (2 * (c + f x) - hw.gradientSq f x) +
      η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x
    (∫ x, χ x * H x + η (f x) * ψ (φ x - f x) * hw.gradientPair χ (φ - f) x ∂μ) = 0 := by
  intro H
  let T : FunR := ⟨fun x ↦ χ x * (η (f x) * ψ (φ x - f x)),
    χ.contMDiff.mul ((hη.comp_contMDiff f.contMDiff).mul (hψ.comp_contMDiff (φ - f).contMDiff))⟩
  have hT : HasCompactSupport T := hc.mono fun x hx hzero ↦
    hx (by change χ x * _ = 0; rw [hzero, zero_mul])
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans (htest T hT)
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hp := hw.fderiv_cutoff_test f φ χ e (e.val.map_source hx)
    (hη.of_le (by simp)) (hψ.of_le (by simp))
  dsimp only at hp
  rw [e.val.left_inv hx, hpair] at hp
  change χ x * H x + _ = χ x * (η (f x) * ψ (φ x - f x)) * d +
    fderiv ℝ ((fun y ↦ χ y * (η (f y) * ψ (φ y - f y))) ∘ e.val.symm) (e.val x)
      (hw.chartGradient (φ - f) e (e.val x))
  rw [hp]
  unfold H
  ring

variable [OpensMeasurableSpace X] [IsFiniteMeasure μ]

/-- Smooth product tests from the compactly supported weak equation for
the difference of the two potentials. The smaller sublevel and the larger
support bound are allowed to depend on the test. -/
theorem product_tests_of_compact_support (hw : IsPositiveForm w) (f φ : FunR) {c d : ℝ}
    (hlow : ∃ a, ∀ x, a ≤ f x)
    (hu : ∀ b : ℝ, ∃ C, ∀ x, f x ≤ b → |φ x - f x| ≤ C)
    (hpair : ∀ x, hw.gradientPair φ f x = 2 * (c + f x))
    (hG : Integrable (hw.gradientSq f) μ)
    (hcut : ∀ b : ℝ, ∃ (B M : ℝ) (χ : ℕ → FunR),
      (∀ j, HasCompactSupport (χ j)) ∧ (∀ j x, χ j x ∈ Icc (0 : ℝ) 1) ∧
      (∀ j x, χ j x ≠ 0 → f x ≤ B) ∧
      (∀ x, f x ≤ b → Tendsto (fun j ↦ χ j x) atTop (𝓝 1)) ∧
      (∀ j, (∫ x, hw.gradientSq (χ j) x ∂μ) ≤ M) ∧
      Tendsto (fun j ↦ ∫ x in {x | f x ≤ b}, hw.gradientSq (χ j) x ∂μ) atTop (𝓝 0))
    (htest : ∀ T : FunR, HasCompactSupport T →
      (∫ x, T x * d + hw.gradientPair T (φ - f) x ∂μ) = 0)
    (η ψ : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hb : ∃ b, ∀ t, b ≤ t → η t = 0) :
    let H := fun x ↦ η (f x) * ψ (φ x - f x) * d +
      deriv η (f x) * ψ (φ x - f x) * (2 * (c + f x) - hw.gradientSq f x) +
      η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x
    Integrable H μ ∧ (∫ x, H x ∂μ) = 0 := by
  classical
  intro H
  obtain ⟨b,hb⟩ := hb
  have hU (s : ℝ) : IntegrableOn (hw.gradientSq (φ - f)) {x | f x ≤ s} μ := by
    obtain ⟨B,M,χ,hc,hχ,hs,hl,hM,_⟩ := hcut s
    obtain ⟨C,hC⟩ := hu B
    exact hw.integrableOn_gradientSq_of_cutoffs f (φ - f) hC χ hc hχ hs hl hM htest
  obtain ⟨B,M,χ,hc,hχ,_,hl,_,hlim⟩ := hcut b
  let K := {x | f x ≤ b}
  have hf := f.contMDiff.continuous.measurable
  have hK : MeasurableSet K := measurableSet_le hf measurable_const
  let r := fun j ↦ K.piecewise (fun x ↦ χ j x) 1
  let g := fun j ↦ K.indicator (hw.gradientSq (χ j))
  let p := fun j ↦ K.indicator (hw.gradientPair (χ j) (φ - f))
  refine product_test_of_cutoffs (χ := r) (B := g) (A := p) (c := c) (d := d)
    (u := fun x ↦ φ x - f x) hf (φ.contMDiff.continuous.measurable.sub hf)
    hlow hu hG hU (Eventually.of_forall (hw.gradientSq_nonneg _))
    η ψ (hη.of_le (by simp)) (hψ.of_le (by simp)) hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun j ↦ Measurable.piecewise hK (χ j).contMDiff.continuous.measurable measurable_one
  · intro j
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · simpa only [r, piecewise_eq_of_mem _ _ _ hx] using hχ j x
    · simp [r, hx]
  · refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · simpa only [r, piecewise_eq_of_mem _ _ _ hx] using hl x hx
    · simp [r, hx]
  · intro j
    exact ((hw.gradientSq_continuous (χ j)).integrable_of_hasCompactSupport
      (hw.gradientSq_hasCompactSupport (χ j) (hc j))).indicator hK
  · intro j
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · simpa only [g, indicator_of_mem hx] using hw.gradientSq_nonneg (χ j) x
    · simp [g, hx]
  · simpa only [g, integral_indicator hK] using hlim
  · exact fun j ↦ (hw.gradientPair_continuous (χ j) (φ - f)).measurable.indicator hK
  · intro j
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · simpa only [p, g, indicator_of_mem hx, hw.gradientPair_comm (χ j) (φ - f)] using
        hw.gradientPair_sq_le (φ - f) (χ j) x
    · simp [p, g, hx]
  · intro j
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
      (hw.cutoff_product_test f φ (χ j) (hc j) hpair htest hη hψ)
    change r j x * H x + η (f x) * ψ (φ x - f x) * p j x =
      χ j x * H x + η (f x) * ψ (φ x - f x) * hw.gradientPair (χ j) (φ - f) x
    by_cases hx : x ∈ K
    · simp [r, p, hx]
    · have ht : b < f x := lt_of_not_ge hx
      have he : η =ᶠ[𝓝 (f x)] fun _ ↦ 0 := (lt_mem_nhds ht).mono fun t h ↦ hb t h.le
      simp [H, hb _ ht.le, he.deriv_eq]

end LeanGeometry.Kahler.IsPositiveForm
