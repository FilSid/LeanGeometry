module

import LeanGeometry.Ilmanen1995.IsolatedMaterialCut
import LeanGeometry.Ilmanen1995.PrescribedSubdisk
import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskCollar
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # A prescribed annulus in a moving material cut -/

namespace LeanGeometryTests.IlmanenPrescribedSubdisk

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Set Metric MeasureTheory
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : ProperImmersedSurfaceSlice M E} {a δ : ℝ} {ψ : ℂ → M}

-- The path only has to reach the outer sphere of the original annulus.
-- Neither the selected regular radius nor its auxiliary collar is an input.
example (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) (x : M) (ha : 0 < a) (haδ : a * 2 ≤ δ)
    (hψ : IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus) (hi : InjOn ψ collarAnnulus)
    {z : ℂ} (hz : 3 / 2 < ‖z‖ ∧ ‖z‖ < 9 / 4) {q : M}
    (hq : a * 2 ≤ dist (S.position q) (S.position x)) (γ : Path (ψ z) q)
    (hγ : Disjoint (range γ) (ψ '' sphere 0 (3 / 2))) :
    let p := S.position x
    let U := connectedComponentIn (S.position ⁻¹' ball p (2 * δ)) x
    S.area.real (U ∩ (fun v ↦ ‖S.position v - p‖) ⁻¹' Ioo a (a * 2)) <
      4 * Real.pi * a ^ 2 →
    (∀ r ∈ Ioo a (a * 2), 3 / 4 * Real.pi * r ^ 2 ≤
      S.area.real (U ∩ S.position ⁻¹' ball p r)) →
    (32 : ℝ) ^ 3 * (∫ v in U ∩ S.position ⁻¹' closedBall p (a * 2),
      S.secondFundamentalSq v ∂S.area) < Real.pi / 16 →
    MapsTo ψ collarAnnulus (U ∩ S.position ⁻¹' closedBall p a) →
    ∃ C : CollaredRegion M, C.ψ = ψ ∧ C.U ⊆ U ∩ S.position ⁻¹' ball p (a * 2) ∧
      ∃ Φ : Diffeomorph IP IP C.uOpen CollaredRegion.modelDisk ∞,
        ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
          (Φ ⟨C.ψ w, C.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
            Complex.equivRealProdCLM w := by
  intro p U hm hA hE hs
  obtain ⟨r, hr, hreg, ht, hcw⟩ := exists_regular_cut_in_ball_component hS x ha haδ hm hA hE
  obtain ⟨R, hR⟩ := exists_collaredRegion_in_ball_component hS x (ha.trans hr.1)
    (by linarith [hr.2] : r < 2 * δ) hreg ht
  have : TauCeti.FiniteCWType ↥R.SigmaBar := hR.symm ▸ hcw
  have hχ : TauCeti.eulerChar ↥R.SigmaBar = 1 := by
    rw [← materialEulerCharacteristic_eq_eulerChar, hR]
    simpa only [Nat.cast_one] using ht.2.2.2.2.2.1
  obtain ⟨e, _⟩ := R.exists_diffeomorph_ball_plane_agreeing_on_outerCollar hχ
  have hinner : MapsTo ψ collarAnnulus R.SigmaBar := by
    rw [hR]
    exact hs.mono_right (inter_subset_inter_right U
      (preimage_mono (closedBall_subset_closedBall hr.1.le)))
  have houter : R.SigmaBar ⊆ U ∩ S.position ⁻¹' ball p (a * 2) := by
    rw [hR]
    exact inter_subset_inter_right U (preimage_mono (closedBall_subset_ball hr.2))
  have hn : ¬ range γ ⊆ R.SigmaBar :=
    fun h ↦ hq.not_gt (houter (h γ.target_mem_range)).2
  obtain ⟨C, heq, hU, _, _, hΦ⟩ := R.exists_prescribed_subdisk e hψ hi hinner
    ⟨z, hz, range γ, isPreconnected_range γ.continuous, γ.source_mem_range, hγ, hn⟩
  exact ⟨C, heq, hU.trans houter, hΦ⟩

assert_no_sorry CollaredRegion.exists_prescribed_subdisk

end LeanGeometryTests.IlmanenPrescribedSubdisk
