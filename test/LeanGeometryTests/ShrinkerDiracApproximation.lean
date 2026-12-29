module

import LeanGeometry.Bridges.Kahler.DiracApproximation
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold InnerProductSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (e : Chart n X) (h : FunC)
    (hs : tsupport (h : X → ℂ) ⊆ e.val.source)
    (ℓ : ↥(grade hw f 1) →L[ℂ] ℂ) (hℓ : ∀ t, ℓ (gradeDirac hw f 0 t) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ↥(grade hw f 1),
      (∀ v, ‖ℓ (gradeMultiplier hw f 1 h v) - ⟪t, v⟫_ℂ‖ ≤ ε * ‖v‖) ∧
      ∀ s, ‖ℓ (gradeMultiplier hw f 1 h (gradeDirac hw f 0 s)) -
        ⟪t, gradeDirac hw f 0 s⟫_ℂ‖ ≤ ε * ‖s‖ :=
  exists_local_adjoint_approx e h hs ℓ hℓ ε hε

assert_no_sorry PolySection.exists_local_adjoint_approx
