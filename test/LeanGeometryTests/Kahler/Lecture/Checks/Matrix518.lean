module

import LeanGeometry.KahlerRicciFlow
import LeanGeometry.Geometry.Kahler.ComponentPotential
import LeanGeometryTests.Kahler.Lecture.Reduction

#check KAWA.exists_ddC_of_connected

example : KahlerLecture.ComponentReduction := @KAWA.exists_ddC_of_connected

open scoped ComplexOrder Matrix.Norms.Frobenius

example (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (H : Matrix (Fin d) (Fin d) ℂ), H.PosDef →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      H.trace ≤ (↑((d : ℝ) + δ) : ℂ) →
      (↑(1 - δ) : ℂ) ≤ H.det →
      ‖H - 1‖ ^ 2 ≤ C * δ := by
  exact KAWA.hilbertSchmidt_estimate d
