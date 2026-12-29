module

import LeanGeometry.KahlerRicciFlow.CalabiConnection
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix
open scoped Manifold ContDiff Matrix.Norms.Elementwise
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.connectionSquare
assert_no_sorry KAWA.connectionDifferenceFrame
assert_no_sorry KAWA.calabiDirectionSq_connection
assert_no_sorry KAWA.calabiDissipation_connection

noncomputable example (G : M) (D : Fin n → M) : ℝ := connectionSquare G D
noncomputable example (e : Chart n X) : V → Fin n → M := connectionDifferenceFrame b g e z

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    calabiDirectionSq b g e z v =
      connectionSquare (metricMatrix g e z) (fderiv ℝ (connectionDifferenceFrame b g e z) z v) :=
  calabiDirectionSq_connection hb hg e hz v

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (P : M) :
    let G := metricMatrix g e z
    let D := connectionDifferenceFrame b g e z
    calabiDissipation b g e z P =
      (∑ a, connectionSquare G (wirtinger D z (fun i ↦ P i a))) +
        ∑ a, connectionSquare G (wirtingerBar D z (fun i ↦ P i a)) :=
  calabiDissipation_connection hb hg e hz P

-- Check that both terms, with the same frame, enter the gradient bound.
example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    {P : M} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix g e z
    let D := connectionDifferenceFrame b g e z
    let x := e.val.symm z
    gradientNormSq hg (calabiFunction hb hg) x ≤
      2 * calabiFunction hb hg x *
        ((∑ a, connectionSquare G (wirtinger D z (fun i ↦ P i a))) +
          ∑ a, connectionSquare G (wirtingerBar D z (fun i ↦ P i a))) := by
  have h := gradientNormSq_calabiFunction_le hb hg e hz hP
  rw [calabiDissipation_connection hb hg e hz] at h
  exact h

end KAWA
