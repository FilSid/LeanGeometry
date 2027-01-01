module

import LeanGeometry.Bridges.Kahler.NormalAreaForm
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open ContinuousAlternatingMap
open Matrix (vecCons)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

local notation "μ₀" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

example (ℓ : E →L[ℝ] ℂ) (A : E [⋀^Fin k]→L[ℝ] ℂ) (u v : E) (w : Fin k → E)
    (hu : ℓ u = 1) (hv : ℓ v = Complex.I) (hw : ∀ i, ℓ (w i) = 0) :
    (∀ a b, normalAreaForm ℓ ![a,b] = (star (ℓ a) * ℓ b).im) ∧
    pairedWedge μ₀ (μ₀).continuous₂ (normalAreaForm ℓ) A
      (vecCons u (vecCons v w) ∘ Fin.cast (Nat.add_comm 2 k)) = A w :=
  ⟨normalAreaForm_apply ℓ, pairedWedge_normalAreaForm_apply_vecCons_vecCons ℓ A u v w hu hv hw⟩

end LeanGeometry.Kahler

assert_no_sorry LeanGeometry.Kahler.pairedWedge_one_one_apply_vecCons_vecCons
assert_no_sorry LeanGeometry.Kahler.normalAreaForm
assert_no_sorry LeanGeometry.Kahler.normalAreaForm_apply
assert_no_sorry LeanGeometry.Kahler.pairedWedge_normalAreaForm_apply_vecCons_vecCons
