module

import LeanGeometry.Bridges.Kahler.DiracWeakTranspose
import LeanGeometry.Analysis.DiracSmoothingDual
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open KAWA MeasureTheory DiracSmoothing
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {μ : Measure (Fin n → ℂ)} [μ.IsAddHaarMeasure] {K : Set (Fin n → ℂ)}
    {u : PolyIndex n 1 → (Fin n → ℂ) → ℂ} {g : PolyIndex n 0 → (Fin n → ℂ) → ℂ}

local notation "V" => (Fin n → ℂ)

example
    (e : Chart n X) (hK : IsCompact K) (hKU : K ⊆ e.val.target)
    (hu : ∀ i, MemLp (u i) 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    (huK : ∀ i, Function.support (u i) ⊆ K) (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hwk : ∀ t : ↥(grade hw f 0),
      (∫ z, ∑ i, u i z * (gradeDirac hw f 0 t).val.coeff e z i.val ∂μ) =
      ∫ z, ∑ j, g j z * t.val.coeff e z j.val ∂μ) :
    ∀ j (φ : V → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ e.val.target →
      (∫ y, φ y * g j y ∂μ) = ∑ i, ∫ y, u i y *
        ((∑ d, polyPrincipal (metricMatrix w e) i j d y * fderiv ℝ φ y (polyDirection n d)) +
          polyLower (chartLogWeight w f e) i j y * φ y) ∂μ :=
  weak_transpose_of_gradeDirac (hw := hw) (f := f) (μ := μ) e hK hKU hu hg huK hgK hwk

example
    (e : Chart n X) (hK : IsCompact K) (hKU : K ⊆ e.val.target)
    (hu : ∀ i, MemLp (u i) 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    (huK : ∀ i, Function.support (u i) ⊆ K) (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hwk : ∀ t : ↥(grade hw f 0),
      (∫ z, ∑ i, u i z * (gradeDirac hw f 0 t).val.coeff e z i.val ∂μ) =
      ∫ z, ∑ j, g j z * t.val.coeff e z j.val ∂μ) :
    ∃ L : Set V, IsCompact L ∧ K ⊆ L ∧ L ⊆ e.val.target ∧
      ∀ ε : ℝ, 0 < ε → ∃ w' : PolyIndex n 1 → V → ℂ,
        (∀ i, ContDiff ℝ ∞ (w' i) ∧ HasCompactSupport (w' i) ∧ tsupport (w' i) ⊆ L) ∧
        (∀ T : PolyIndex n 1 → V → ℂ, (∀ i, MemLp (T i) 2 (μ.restrict L)) →
          ‖(∫ x, ∑ i, u i x * T i x ∂μ) - (∫ x, ∑ i, w' i x * T i x ∂μ)‖ ≤
            ε * ∑ i, (eLpNorm (T i) 2 (μ.restrict L)).toReal) ∧
        ∀ v : PolyIndex n 0 → V → ℂ, (∀ j, ContDiffOn ℝ 1 (v j) e.val.target) →
          let D := firstOrder (polyDirection n)
            (polyPrincipal (a := 0) (b := 1) (metricMatrix w e))
            (polyLower (chartLogWeight w f e))
          ‖(∫ x, ∑ i, u i x * D v i x ∂μ) - (∫ x, ∑ i, w' i x * D v i x ∂μ)‖ ≤
            ε * ∑ j, (eLpNorm (v j) 2 (μ.restrict L)).toReal :=
  exists_smooth_dual_approximation hK e.val.open_target hKU (polyDirection n)
    (fun i j d ↦ (hw.polyPrincipal_smooth e i j d).of_le (by simp))
    (fun i j ↦ (hw.polyLower_smooth f e i j).continuousOn) hu hg huK hgK
    (weak_transpose_of_gradeDirac (hw := hw) (f := f) (μ := μ) e hK hKU hu hg huK hgK hwk)

assert_no_sorry LeanGeometry.Kahler.PolySection.weak_transpose_of_gradeDirac
