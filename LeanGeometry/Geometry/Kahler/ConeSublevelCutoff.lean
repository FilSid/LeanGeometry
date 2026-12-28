module

public import LeanGeometry.Geometry.Kahler.GlobalPotential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smooth cutoff for a sublevel and a logarithmic potential -/

public section
namespace LeanGeometry.Kahler

open Real
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

/-- The outer transition cuts off in the soliton potential. The inner
one cuts off near the singular set using a logarithmic potential. -/
@[expose] noncomputable def sublevelCutoff (f ℓ : FunR) (b : ℝ) (j : ℕ) : FunR := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff (n := ⊤)
  have ho : ContDiff ℝ ∞ (fun t : ℝ ↦ smoothTransition (b + 2 - t)) :=
    hs.comp (contDiff_const.sub contDiff_id)
  have hi : ContDiff ℝ ∞ (fun t : ℝ ↦ smoothTransition (1 + t / (j + 1 : ℝ))) :=
    hs.comp (contDiff_const.add (contDiff_id.div_const _))
  exact ⟨fun x ↦ smoothTransition (b + 2 - f x) * smoothTransition (1 + ℓ x / (j + 1 : ℝ)),
    (ho.comp_contMDiff f.contMDiff).mul (hi.comp_contMDiff ℓ.contMDiff)⟩

theorem sublevelCutoff_apply (f ℓ : FunR) (b : ℝ) (j : ℕ) (x : X) :
    sublevelCutoff f ℓ b j x =
      smoothTransition (b + 2 - f x) * smoothTransition (1 + ℓ x / (j + 1 : ℝ)) := rfl

end LeanGeometry.Kahler
