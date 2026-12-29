module

import LeanGeometry.KahlerRicciFlow.CalabiMixed
import Mathlib.Util.AssertNoSorry

open KAWA Matrix Complex Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise

assert_no_sorry KAWA.connectionFrameLaplacian_eq

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ)
    (k : Fin n) :
    connectionFrameLaplacian b g e z P k =
      ∑ a, ∑ l, (metricMatrix g e z)⁻¹ a l •
        (chernCovDerivative (chernSymbol g e z) (chernCurvature b e) z a k l -
         chernCovDerivative (chernSymbol g e z) (chernCurvature g e) z a k l) :=
  connectionFrameLaplacian_eq hb hg e hz hP k

-- Factor independence for the contraction occurring in the heat estimate.
example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) {P Q : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ)
    (hQ : (metricMatrix g e z)⁻¹ = Q * Qᴴ) :
    connectionFrameLaplacian b g e z P = connectionFrameLaplacian b g e z Q := by
  funext k
  rw [connectionFrameLaplacian_eq hb hg e hz hP, connectionFrameLaplacian_eq hb hg e hz hQ]

-- The actual heat estimate now uses a contraction of covariant derivatives.
example {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let Γ := chernSymbol (w t) e z
    let d := deriv (fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k) t
    let L := fun k ↦ ∑ a, ∑ l, G⁻¹ a l •
      (chernCovDerivative Γ (chernCurvature b e) z a k l -
       chernCovDerivative Γ (chernCurvature (w t) e) z a k l)
    let S := calabiFunction hb hg
    deriv (fun s ↦ calabiEnergy b (w s) e z) t - complexLaplacian hg S (e.val.symm z) ≤
      S (e.val.symm z) + connectionSquare G (d - L) - calabiDissipation b (w t) e z P := by
  intro G Γ d L S
  have he : connectionFrameLaplacian b (w t) e z P = L :=
    funext (connectionFrameLaplacian_eq hb hg e hz hP)
  rw [← he]
  exact hw.calabi_heat_le_connection ht hb hg e hz hP
