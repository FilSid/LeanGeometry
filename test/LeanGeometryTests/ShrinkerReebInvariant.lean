module

import LeanGeometry.Geometry.Kahler.ReebInvariant
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) {f : FunR}
    {j : X → Y} (hd : DenseRange j) {F : Y → ℝ} (hF : Continuous F)
    (hf : ∀ x, F (j x) = f x) {P : Flow ℂ Y} {Q : Flow ℂ X}
    (hequiv : ∀ t x, j (Q t x) = P t (j x))
    (hξ : ∀ x (e : Chart n X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ e.val (Q (t * Complex.I) x))
        (Complex.I • hw.chartGradient f e (e.val x)) 0)
    (y : Y) (s : ℝ) : F (P (s * Complex.I) y) = F y := by
  exact hw.invariant_of_reeb hd hF hf hequiv hξ y s

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.invariant_of_reeb
