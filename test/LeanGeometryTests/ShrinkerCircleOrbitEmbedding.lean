module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitEmbedding
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Set Topology
namespace Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

-- Identify the actual chart with the image of its transverse domain.
example {Y : Type*} [TopologicalSpace Y] (F : E → Y) (hF : IsProperMap F)
    (he : ∀ z v, F z = F v ↔ ∃ g : H, C.ρ g z = v) :
    ∃ e : C.V ≃ₜ F '' (C.U : Set (Fin (n + 1 - 1) → ℂ)), ∀ z : C.U,
      (e ⟨C.proj z.val, C.image_proj ▸ mem_image_of_mem _ z.property⟩ : Y) = F z.val := by
  obtain ⟨P, hP, hi⟩ := C.exists_isEmbedding_comp_proj_of_isProperMap F hF he
  have hr : range (fun q : C.V ↦ P q.val) = F '' (C.U : Set (Fin (n + 1 - 1) → ℂ)) := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨z, hz, heq⟩ := C.image_proj.symm.subset q.property
      exact ⟨z, hz, (hP z hz).symm.trans (congrArg P heq)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨_, C.image_proj ▸ mem_image_of_mem _ hz⟩, hP z hz⟩
  exact ⟨hi.toHomeomorph.trans (Homeomorph.setCongr hr), fun z ↦ hP z z.property⟩

assert_no_sorry exists_isEmbedding_comp_proj_of_isProperMap

end Kahler.IsPositiveForm.CircleQuotientChart
end LeanGeometry
