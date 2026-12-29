module

import LeanGeometry.KahlerRicciFlow.CalabiSpace
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix Complex Set
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

assert_no_sorry KAWA.calabiSecond
assert_no_sorry KAWA.sndFDeriv_calabiEnergy
assert_no_sorry KAWA.complexLaplacian_calabiFunction
assert_no_sorry KAWA.IsKahlerRicciFlow.calabi_heat_identity

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

noncomputable example (e : Chart n X) (v : V) : ℝ := calabiSecond b g e z v

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    fderiv ℝ (fderiv ℝ (calabiEnergy b g e)) z v v =
      calabiSecond b g e z v + 2 * calabiDirectionSq b g e z v :=
  sndFDeriv_calabiEnergy hb hg e hz v

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      (∑ a : Fin n, (calabiSecond b g e z (fun i ↦ P i a) +
        calabiSecond b g e z (I • (fun i ↦ P i a))) / 4) + calabiDissipation b g e z P :=
  complexLaplacian_calabiFunction hb hg e hz hP

example
    {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let Q := G⁻¹
    let R := metricMatrix (ricciForm (w t) hg) e
    let q := Q * R z * Q
    let D := fun k ↦ chernSymbol (w t) e z k - chernSymbol b e z k
    let d := fun k ↦ Q * (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1))
    deriv (fun s ↦ calabiEnergy b (w s) e z) t -
        complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
        calabiContraction Q Q G D d).re -
      (∑ a : Fin n, (calabiSecond b (w t) e z (fun i ↦ P i a) +
        calabiSecond b (w t) e z (I • (fun i ↦ P i a))) / 4) -
      calabiDissipation b (w t) e z P :=
  hw.calabi_heat_identity ht hb hg e hz hP

-- After bounding the remaining contractions, the heat and gradient
-- bounds use the very same dissipation, also at zero energy.
example
    {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let Q := G⁻¹
    let R := metricMatrix (ricciForm (w t) hg) e
    let q := Q * R z * Q
    let D := fun k ↦ chernSymbol (w t) e z k - chernSymbol b e z k
    let d := fun k ↦ Q * (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1))
    ∀ A : ℝ,
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
        calabiContraction Q Q G D d).re -
      (∑ a : Fin n, (calabiSecond b (w t) e z (fun i ↦ P i a) +
        calabiSecond b (w t) e z (I • (fun i ↦ P i a))) / 4) ≤ A * (1 + calabiFunction hb hg (e.val.symm z)) →
      ∃ Y : ℝ, gradientNormSq hg (calabiFunction hb hg) (e.val.symm z) ≤
          2 * calabiFunction hb hg (e.val.symm z) * Y ∧
        deriv (fun s ↦ calabiEnergy b (w s) e z) t -
            complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) ≤
          A * (1 + calabiFunction hb hg (e.val.symm z)) - Y := by
  intro G Q R q D d A h
  refine ⟨calabiDissipation b (w t) e z P, gradientNormSq_calabiFunction_le hb hg e hz hP, ?_⟩
  rw [hw.calabi_heat_identity ht hb hg e hz hP]
  exact sub_le_sub h le_rfl
end KAWA
