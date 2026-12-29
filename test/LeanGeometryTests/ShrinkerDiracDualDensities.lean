module

import LeanGeometry.Bridges.Kahler.DiracDualDensities
import LeanGeometry.Bridges.Kahler.DiracWeakTranspose
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection MeasureTheory
open scoped ContDiff Manifold

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] {w : ↥(closedForms n X)}
  (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (e : Chart n X)

local notation "V" => (Fin n → ℂ)

example (h : C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯) (hs : tsupport (h : X → ℂ) ⊆ e.val.source)
    (ℓ : ↥(grade hw f 1) →L[ℂ] ℂ) (hℓ : ∀ t, ℓ (gradeDirac hw f 0 t) = 0) :
    ∃ (K : Set V) (u : PolyIndex n 1 → V → ℂ) (g : PolyIndex n 0 → V → ℂ),
      IsCompact K ∧ K ⊆ e.val.target ∧
      (∀ i, MemLp (u i) 2 volume) ∧ (∀ j, MemLp (g j) 2 volume) ∧
      (∀ i, Function.support (u i) ⊆ K) ∧ (∀ j, Function.support (g j) ⊆ K) ∧
      (∀ t : ↥(grade hw f 1), ℓ (gradeMultiplier hw f 1 h t) =
        ∫ z, ∑ i, u i z * t.val.coeff e z i.val ∂volume) ∧
      ∀ j (φ : V → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ e.val.target →
        (∫ y, φ y * g j y ∂volume) = ∑ i, ∫ y, u i y *
          ((∑ d, polyPrincipal (metricMatrix w e) i j d y * fderiv ℝ φ y (polyDirection n d)) +
            polyLower (chartLogWeight w f e) i j y * φ y) ∂volume := by
  obtain ⟨K, u, g, hK, hKU, hu, hg, huK, hgK, heq, hwk⟩ :=
    exists_dual_densities volume e h hs ℓ hℓ
  exact ⟨K, u, g, hK, hKU, hu, hg, huK, hgK, heq,
    weak_transpose_of_gradeDirac e hK hKU hu hg huK hgK hwk⟩

assert_no_sorry exists_dual_densities

end
