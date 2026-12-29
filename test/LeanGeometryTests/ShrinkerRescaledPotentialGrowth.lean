module

import LeanGeometry.Analysis.RescaledPotentialGrowth
import Mathlib.Util.AssertNoSorry

open LeanGeometry Set Real Filter

example {P W : ℝ → ℝ} {a r R C K δ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hrR : r ≤ R) (hK : 0 < K) (hδ : 0 < δ)
    (h₀ : |2 * P r / (a * r) - r| ≤ C) (h₁ : |2 * P R / (a * R) - R| ≤ C)
    (hd : ∀ x ∈ Icc r R, ∃ p w, HasDerivAt P p x ∧ HasDerivAt W w x ∧
      (2 * (w - 2 * W x / x) / (a * x ^ 2)) ^ 2 ≤
        K / x ^ 2 * (1 + 2 * P x / (a * x ^ 2) - 2 * p / (a * x))) :
    |2 * W R / (a * R ^ 2) - 2 * W r / (a * r ^ 2)| ≤
      2 * δ * C + K / (4 * δ * r) :=
  rescaled_potential_segment_le ha hr hrR hK hδ h₀ h₁ hd

variable {X : Type*} [TopologicalSpace X] {P G : X → ℝ} {F : ℝ → X → ℝ}

example {a B C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hP : ∀ x, 0 < P x) (hProp : ∀ A, IsCompact {x | P x ≤ A}) (hG : Continuous G)
    (hl : TendstoLocallyUniformly F G atTop) (hzero : ∀ x, F 0 x = P x)
    (hseg : ∀ x, B ≤ P x → ∃ (γ : ℝ → X) (R : ℝ), γ R = x ∧ 1 ≤ R ∧
      (∀ t ∈ Icc 1 R, |2 * P (γ t) / (a * t) - t| ≤ C) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc 1 R, ∃ p w,
        HasDerivAt (P ∘ γ) p t ∧ HasDerivAt (fun u ↦ F (T + log (R / u) / a) (γ u)) w t ∧
        (w - 2 * F (T + log (R / t) / a) (γ t) / t) ^ 2 ≤
          2 * a * P (γ t) * (1 + 2 * P (γ t) / (a * t ^ 2) - 2 * p / (a * t))) :
    (∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ P x → |G x / P x - 1| ≤ ε) ∧ IsProperMap G :=
  rescaled_potential_growth ha hC hP hProp hG hl hzero hseg

assert_no_sorry LeanGeometry.rescaled_potential_segment_le
assert_no_sorry LeanGeometry.rescaled_potential_growth
