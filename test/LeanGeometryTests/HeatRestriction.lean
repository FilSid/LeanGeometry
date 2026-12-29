module

import LeanGeometry.KahlerRicciFlow.HeatRestriction
import LeanGeometry.KahlerRicciFlow.DomainRealization
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set Filter LeanGeometry
open scoped Topology

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
variable {n : ℕ} {X : Type*} {s : Finset X} {K L : X → Set (Fin n → ℂ)}
  {A : Set (Fin n → ℂ)} {α : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "P" => ChartPoints s L

assert_no_sorry KAWA.exists_translated_pieces

example (hα : 0 < α)
    (hs : ∀ i : ↥s, ∀ z ∈ L i, ∀ h ∈ A, z + h ∈ K i) :
    ∃ T : ↥A → ↥(chartPieces s K α) →L[ℝ] ↥(chartPieces s L (α/2)),
      Continuous T ∧ ∀ h u (p : P), (T h u).val.1 p =
        u.val.1 ⟨p.1,⟨(p.2.val.1,p.2.val.2+h.val),p.2.property.1,
          hs _ _ p.2.property.2 h.val h.property⟩⟩ :=
  exists_translated_pieces hα hs

-- Evaluate the translated Levi entries of a single rough solution.
example [TopologicalSpace X] [ChartedSpace V X] {e : X → Chart n X} {U : X → Set V}
    (hα : 0 < α) (hs : ∀ i : ↥s, ∀ z ∈ L i, ∀ h ∈ A, z + h ∈ K i)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (u : ↥(potentialDomain s e K U α)) (i j : Fin n) :
    ∃ R I : ↥A → ↥(chartPieces s L (α/2)), Continuous R ∧ Continuous I ∧
      ∀ h (p : P),
        let M := chartLevi (fun y ↦ potentialValue u (y,p.2.val.1)) (e p.1) (p.2.val.2+h.val)
        (R h).val.1 p = (M i j).re ∧ (I h).val.1 p = (M i j).im := by
  obtain ⟨T,hT,hv⟩ := exists_translated_pieces hα hs
  let v := u.val.2.2.2.2 i j
  refine ⟨fun h ↦ T h v.1,fun h ↦ T h v.2,hT.clm_apply continuous_const,
    hT.clm_apply continuous_const,fun h p ↦ ?_⟩
  rw [hv,hv]
  exact potentialEntry_spec ho hk ⟨p.1,⟨(p.2.val.1,p.2.val.2+h.val),p.2.property.1,
    hs _ _ p.2.property.2 h.val h.property⟩⟩ u i j

end KAWA
