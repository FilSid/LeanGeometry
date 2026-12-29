module

import LeanGeometry.KahlerRicciFlow.CalabiCancellation
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

open KAWA Matrix Complex Set
open scoped ContDiff Manifold Matrix.Norms.Elementwise

assert_no_sorry KAWA.connectionFrameLaplacian
assert_no_sorry KAWA.IsKahlerRicciFlow.calabi_heat_connection
assert_no_sorry KAWA.IsKahlerRicciFlow.calabi_heat_le_connection

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

example (g : ↥(closedForms n X)) (e : Chart n X) (P : Mat) :
    let X := connectionDifferenceFrame b g e z
    let H := fderiv ℝ (fderiv ℝ X) z
    connectionFrameLaplacian b g e z P =
      ∑ j, (4 : ℝ)⁻¹ • (H (fun k ↦ P k j) (fun k ↦ P k j) +
        H (I • (fun k ↦ P k j)) (I • (fun k ↦ P k j))) := by
  rfl

variable {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let X := fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k
    let E := deriv X t - connectionFrameLaplacian b (w t) e z P
    deriv (fun s ↦ calabiEnergy b (w s) e z) t -
        complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      (calabiContraction G⁻¹ G⁻¹ G E (X t) + calabiContraction G⁻¹ G⁻¹ G (X t) E).re -
      calabiDissipation b (w t) e z P :=
  hw.calabi_heat_connection ht hb hg e hz hP

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let X := fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k
    let E := deriv X t - connectionFrameLaplacian b (w t) e z P
    let S := calabiFunction hb hg
    deriv (fun s ↦ calabiEnergy b (w s) e z) t - complexLaplacian hg S (e.val.symm z) ≤
      S (e.val.symm z) + connectionSquare G E - calabiDissipation b (w t) e z P :=
  hw.calabi_heat_le_connection ht hb hg e hz hP

-- The same Y works in the gradient estimate and the scalar heat inequality.
example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let X := fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k
    let E := deriv X t - connectionFrameLaplacian b (w t) e z P
    let S := calabiFunction hb hg
    let x := e.val.symm z
    let Y := calabiDissipation b (w t) e z P
    ∀ A : ℝ, connectionSquare G E ≤ A * (1 + S x) →
      gradientNormSq hg S x ≤ 2 * S x * Y ∧
      deriv (fun s ↦ calabiEnergy b (w s) e z) t - complexLaplacian hg S x ≤
        (A + 1) * (1 + S x) - Y := by
  intro G X E S x Y A h
  refine ⟨gradientNormSq_calabiFunction_le hb hg e hz hP,
    (hw.calabi_heat_le_connection ht hb hg e hz hP).trans ?_⟩
  change S x + connectionSquare G E - Y ≤ _
  linarith only [h]
