module

import LeanGeometry.KahlerRicciFlow.CalabiCurvature
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix
open scoped Manifold ContDiff Matrix.Norms.Elementwise
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.differentiable_chernFrame
assert_no_sorry KAWA.wirtingerBar_connectionDifferenceFrame

example (G : V → M) (x : V) : Differentiable ℂ (chernFrame G x) :=
  differentiable_chernFrame G x

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    (k l : Fin n) :
    wirtingerBar (connectionDifferenceFrame b g e z) z (Pi.single l 1) k =
      chernCurvature b e z k l - chernCurvature g e z k l :=
  wirtingerBar_connectionDifferenceFrame hb hg e hz k l

-- In a flat background the second summand in the dissipation sees
-- the negative of the full curvature of the current metric.
example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    (hflat : ∀ k l, chernCurvature b e z k l = 0) (l : Fin n) :
    wirtingerBar (connectionDifferenceFrame b g e z) z (Pi.single l 1) =
      (fun k ↦ -chernCurvature g e z k l) := by
  funext k
  rw [wirtingerBar_connectionDifferenceFrame hb hg e hz, hflat, zero_sub]

end KAWA
