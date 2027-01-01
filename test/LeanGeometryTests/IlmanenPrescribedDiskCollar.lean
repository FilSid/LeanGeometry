module

import LeanGeometry.Ilmanen1995.PrescribedDiskCollar
import Mathlib.Util.AssertNoSorry

/-! # Contractible disk cores and matching a prescribed annular chart -/

namespace LeanGeometryTests.IlmanenPrescribedDiskCollar

open LeanGeometry.Ilmanen1995 Set Function Topology Metric
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] {X ψ : ℂ → M}
    (hψ : IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus)
    (hi : InjOn ψ collarAnnulus)

include hψ hi in
example (hX : IsOpenEmbedding X) (hs : MapsTo ψ collarAnnulus (range X))
    {z : ℂ} (hz : 3 / 2 < ‖z‖ ∧ ‖z‖ < 9 / 4)
    (hext : invFun X (ψ z) ∉ TauCeti.filledHull ((invFun X ∘ ψ) '' sphere 0 (3 / 2))) :
    ∃ C : CollaredRegion M, C.ψ = ψ ∧ C.U ⊆ range X ∧
      ∃ h : TauCeti.FiniteCWType ↥C.SigmaBar, @TauCeti.eulerChar ↥C.SigmaBar _ h = 1 := by
  obtain ⟨C, heq, hU, _, hc⟩ := exists_collaredRegion_of_unbounded_side hX hψ hi hs ⟨z, hz, hext⟩
  exact ⟨C, heq, hU, inferInstance, TauCeti.eulerChar_of_contractibleSpace⟩

include hψ hi in
example (hX : IsOpenEmbedding X) (hs : MapsTo ψ collarAnnulus (range X))
    {z : ℂ} (hz : 3 / 2 < ‖z‖ ∧ ‖z‖ < 9 / 4) {q : M} (hq : q ∉ range X)
    (γ : Path (ψ z) q) (hγ : Disjoint (range γ) (ψ '' sphere 0 (3 / 2))) :
    ∃ C : CollaredRegion M, C.ψ = ψ ∧ C.U ⊆ range X ∧
      IsOpen (C.SigmaBar \ ψ '' sphere 0 (3 / 2)) ∧ ContractibleSpace ↥C.SigmaBar :=
  exists_collaredRegion_of_disk_chart hX hψ hi hs
    ⟨z, hz, range γ, isPreconnected_range γ.continuous, γ.source_mem_range, hγ,
      fun h ↦ hq (h γ.target_mem_range)⟩

-- Begin with an existing disk chart. Prescribe a different local
-- diffeomorphism on the annulus and verify its exact outer values.
include hψ hi in
example (R : CollaredRegion M) (e : Diffeomorph IP IP R.uOpen CollaredRegion.modelDisk ∞)
    (hs : MapsTo ψ collarAnnulus R.U)
    {z : ℂ} (hz : 3 / 2 < ‖z‖ ∧ ‖z‖ < 9 / 4) {q : M} (hq : q ∉ R.U)
    (γ : Path (ψ z) q) (hγ : Disjoint (range γ) (ψ '' sphere 0 (3 / 2))) :
    ∃ C : CollaredRegion M, C.ψ = ψ ∧ C.U ⊆ R.U ∧
      ∃ Φ : Diffeomorph IP IP C.uOpen CollaredRegion.modelDisk ∞,
        ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
          (Φ.symm ⟨Complex.equivRealProdCLM w, by
            rw [CollaredRegion.mem_modelDisk_iff, ContinuousLinearEquiv.symm_apply_apply]
            exact hw.2⟩).val = ψ w := by
  obtain ⟨C, heq, hU, _, _, Φ, hΦ⟩ := exists_prescribed_disk_of_modelDisk (V := R.uOpen) e
    hψ hi hs ⟨z, hz, range γ, isPreconnected_range γ.continuous, γ.source_mem_range, hγ,
      fun h ↦ hq (h γ.target_mem_range)⟩
  refine ⟨C, heq, hU, Φ, fun w hw ↦ ?_⟩
  let x : C.uOpen := ⟨C.ψ w, C.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩
  have hx : (Φ x).val = Complex.equivRealProdCLM w := hΦ w hw
  simp only [← hx, Subtype.coe_eta, Diffeomorph.symm_apply_apply]
  exact congrFun heq w

assert_no_sorry exists_collaredRegion_of_unbounded_side
assert_no_sorry exists_collaredRegion_of_disk_chart
assert_no_sorry exists_prescribed_disk_of_modelDisk

end LeanGeometryTests.IlmanenPrescribedDiskCollar
