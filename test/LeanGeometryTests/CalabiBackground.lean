module

import LeanGeometry.KahlerRicciFlow.CalabiBackground
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

open KAWA Matrix Complex Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise

assert_no_sorry KAWA.backgroundContraction
assert_no_sorry KAWA.IsKahlerRicciFlow.connection_heat_background
assert_no_sorry KAWA.IsKahlerRicciFlow.calabi_heat_background
assert_no_sorry KAWA.IsKahlerRicciFlow.calabi_heat_le_background

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example (g : ↥(closedForms n X)) (e : Chart n X) (k : Fin n) :
    backgroundContraction b g e z k =
      ∑ a, ∑ l, (metricMatrix g e z)⁻¹ a l •
        chernCovDerivative (chernSymbol g e z) (chernCurvature b e) z a k l := rfl

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    deriv (fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k) t -
      connectionFrameLaplacian b (w t) e z P = -backgroundContraction b (w t) e z :=
  hw.connection_heat_background ht hb hg e hz hP

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let D := fun k ↦ chernSymbol (w t) e z k - chernSymbol b e z k
    let B := backgroundContraction b (w t) e z
    deriv (fun s ↦ calabiEnergy b (w s) e z) t -
        complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      -(calabiContraction G⁻¹ G⁻¹ G B D + calabiContraction G⁻¹ G⁻¹ G D B).re -
      calabiDissipation b (w t) e z P :=
  hw.calabi_heat_background ht hb hg e hz hP

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let S := calabiFunction hb hg
    deriv (fun s ↦ calabiEnergy b (w s) e z) t - complexLaplacian hg S (e.val.symm z) ≤
      S (e.val.symm z) + connectionSquare G (backgroundContraction b (w t) e z) -
        calabiDissipation b (w t) e z P :=
  hw.calabi_heat_le_background ht hb hg e hz hP

-- A bound on the contracted background term suffices for the scalar
-- cutoff inequality with the same dissipation as in the gradient estimate.
example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let S := calabiFunction hb hg
    let x := e.val.symm z
    let Y := calabiDissipation b (w t) e z P
    ∀ A : ℝ, connectionSquare G (backgroundContraction b (w t) e z) ≤ A * (1 + S x) →
      gradientNormSq hg S x ≤ 2 * S x * Y ∧
      deriv (fun s ↦ calabiEnergy b (w s) e z) t - complexLaplacian hg S x ≤
        (A + 1) * (1 + S x) - Y := by
  intro G S x Y A h
  refine ⟨gradientNormSq_calabiFunction_le hb hg e hz hP,
    (hw.calabi_heat_le_background ht hb hg e hz hP).trans ?_⟩
  change S x + connectionSquare G (backgroundContraction b (w t) e z) - Y ≤ _
  linarith only [h]
