module

import LeanGeometry.KahlerRicciFlow.CalabiTime
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
  {z : Fin n → ℂ} {t T : ℝ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.IsKahlerRicciFlow.hasDerivAt_chernSymbol
assert_no_sorry KAWA.IsKahlerRicciFlow.hasDerivAt_connectionDifference
assert_no_sorry KAWA.calabiContraction
assert_no_sorry KAWA.IsKahlerRicciFlow.hasDerivAt_calabiEnergy

noncomputable example (U W G : M) (D E : Fin n → M) : ℂ := calabiContraction U W G D E

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t))
    (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) :
    let R := metricMatrix (ricciForm (w t) hp) e
    HasDerivAt (fun s ↦ chernSymbol (w s) e z k)
      ((metricMatrix (w t) e z)⁻¹ *
        (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1))) t :=
  hw.hasDerivAt_chernSymbol ht hp e hz k

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t))
    (b : ↥(closedForms n X)) (e : Chart n X) (hz : z ∈ e.val.target) :
    let R := metricMatrix (ricciForm (w t) hp) e
    HasDerivAt (fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k)
      (fun k ↦ (metricMatrix (w t) e z)⁻¹ *
        (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1))) t :=
  hw.hasDerivAt_connectionDifference ht hp b e hz

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t))
    (b : ↥(closedForms n X)) (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix (w t) e z
    let Q := G⁻¹
    let R := metricMatrix (ricciForm (w t) hp) e
    let q := Q * R z * Q
    let D := fun k ↦ chernSymbol (w t) e z k - chernSymbol b e z k
    let d := fun k ↦ Q * (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1))
    HasDerivAt (fun r ↦ calabiEnergy b (w r) e z)
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
        calabiContraction Q Q G D d).re t :=
  hw.hasDerivAt_calabiEnergy ht hp b e hz

-- The formula also computes the time derivative of the global energy.
example (hw : IsKahlerRicciFlow w₀ w T) (hb : IsKahler w₀) (ht : t ∈ Ioo 0 T)
    (hp : IsKahler (w t)) (e : Chart n X) (hz : z ∈ e.val.target)
    (S : ℝ → X → ℝ)
    (hs : ∀ s (h : s ∈ Ico 0 T), S s = ⇑(calabiFunction hb (hw.2.2.choose s h))) :
    deriv (fun r ↦ S r (e.val.symm z)) t =
      deriv (fun r ↦ calabiEnergy w₀ (w r) e z) t := by
  have h := hw.hasDerivAt_calabiEnergy ht hp w₀ e hz
  rw [h.deriv]
  apply HasDerivAt.deriv
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ico_mem_nhds ht.1 ht.2] with s hs'
  rw [hs s hs', calabiFunction_apply hb _ e hz]

end KAWA
