module

import LeanGeometry.KahlerRicciFlow.PotentialAndVolume
import LeanGeometry.KahlerRicciFlow.CalabiYau
import LeanGeometryTests.Kahler.Integration.VolumeCriterion
import Mathlib.Util.AssertNoSorry

#check KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero

example : KahlerIntegration.UniformVolumeCriterion :=
  @KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero

open KAWA Matrix

example {n : ℕ} (A G : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    topWedgeCoeff (fun _ ↦ (G + t • A)ᵀ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (t : ℂ) ^ S.card * topWedgeCoeff (fun i ↦ if i ∈ S then Aᵀ else Gᵀ) :=
  KAWA.topWedgeCoeff_add_smul A G t

assert_no_sorry KAWA.topWedgeCoeff_add_smul
#print axioms KAWA.topWedgeCoeff_add_smul
