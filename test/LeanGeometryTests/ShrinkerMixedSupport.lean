module

import LeanGeometry.Geometry.Kahler.MixedSupport
import Mathlib.Util.AssertNoSorry

/-! # Tests supported on a compact subset of the smooth locus -/

open KAWA LeanGeometry.Kahler Filter MeasureTheory
open scoped Manifold Topology ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
variable (w : ↥(closedForms (n + 1) X)) (B : Fin n → ↥(closedForms (n + 1) X))

example [T2Space X] [SigmaCompactSpace X] (p t : FunR) (ht : HasCompactSupport t) :
    ∃ q : FunR, HasCompactSupport q ∧ ∀ x ∈ tsupport t,
      mixedDensity w (Fin.cons (ddC _ X p) B) x =
        mixedDensity w (Fin.cons (ddC _ X q) B) x := by
  obtain ⟨q, hq, he⟩ := exists_compact_representative p ht.isCompact
  exact ⟨q, hq, fun x hx ↦ mixedDensity_ddC_congr B w (he x hx)⟩

example (p : FunR) {x : X} (hx : x ∉ tsupport p) :
    mixedDensity w (Fin.cons (ddC _ X p) B) x = 0 :=
  mixedDensity_ddC_eq_zero B w p hx

example [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (hw : IsPositiveForm w) (t p : FunR) (ht : HasCompactSupport t) :
    Integrable (fun x ↦ p x * mixedDensity w (Fin.cons (ddC _ X t) B) x) μ :=
  hw.integrable_mul_mixedDensity_ddC B p t (.inr ht)

assert_no_sorry LeanGeometry.Kahler.mixedDensity_ddC_congr
assert_no_sorry LeanGeometry.Kahler.mixedDensity_ddC_eq_zero
assert_no_sorry LeanGeometry.Kahler.exists_compact_representative
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrable_mul_mixedDensity_ddC
