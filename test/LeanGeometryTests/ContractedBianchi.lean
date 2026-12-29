module

import LeanGeometry.Geometry.Kahler.ContractedBianchi
import LeanGeometry.KahlerRicciFlow.CalabiTime
import Mathlib.Util.AssertNoSorry

open KAWA Matrix Complex Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.chernCovDerivative_symm
assert_no_sorry KAWA.contracted_chern_bianchi

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (a k l : Fin n) :
    let T := chernCovDerivative (chernSymbol g e z) (chernCurvature g e) z
    T a k l = T k a l := chernCovDerivative_symm hg e hz a k l

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) :
    let Q := (metricMatrix g e z)⁻¹
    let R := metricMatrix (ricciForm g hg) e
    (∑ a, ∑ l, Q a l • chernCovDerivative (chernSymbol g e z) (chernCurvature g e) z a k l) =
      Q * (wirtinger R z (Pi.single k 1) - R z * chernSymbol g e z k) :=
  contracted_chern_bianchi hg e hz k

-- Use the contracted identity in the time derivative of the flowing connection.
example {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T) (hg : IsKahler (w t))
    (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) :
    let Q := (metricMatrix (w t) e z)⁻¹
    HasDerivAt (fun s ↦ chernSymbol (w s) e z k)
      (-(∑ a, ∑ l, Q a l • chernCovDerivative (chernSymbol (w t) e z)
        (chernCurvature (w t) e) z a k l)) t := by
  intro Q
  rw [contracted_chern_bianchi hg e hz k, ← Matrix.mul_neg, neg_sub]
  exact hw.hasDerivAt_chernSymbol ht hg e hz k
