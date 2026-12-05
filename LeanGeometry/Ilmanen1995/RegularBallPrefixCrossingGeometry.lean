module

public import LeanGeometry.Ilmanen1995.RegularBallPrefixLocalGeometry
import all LeanGeometry.Ilmanen1995.RegularBallCrossingBankBasis

/-! # Original material crossings at every slit prefix -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

namespace FinalCrossingPatch

variable {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {p : M} {i k : Option (Fin D.n)} {n : ℕ∞ω}
  (P : D.FinalCrossingPatch F p i k n) (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))

local notation "e" => P.crossing.chart
local notation "R" => P.crossing.radius

set_option maxHeartbeats 600000 in
/-- The same physical crossing chart and labels work at every prefix.
The actual bank sets and the entire window are unchanged because
the crossing window is disjoint from every closed cut. -/
@[expose] public noncomputable def centeredPrefixCrossingBanks (depth : ℕ)
    (b : ℝ) (hb : 0 < b) (hbR : b < R) :
    MaterialCenteredBankFamily (F.prefixFace f depth) p (P.CrossingBankLabel f) := by
  let B : MaterialCenteredBankFamily (F.finalFace f) p (P.CrossingBankLabel f) :=
    ⟨P.crossingBanks f b hb hbR.le,P.center_mem_closure_crossingBank f hb hbR,
      fun W hW hpW ↦ P.exists_crossingBanks_connected_shrink f hb hbR.le (W := W) hW hpW⟩
  have hHalf : Ioo (-b) b ⊆ Ioo (-R) R := fun _ hz ↦
    ⟨(neg_le_neg hbR.le).trans_lt hz.1,hz.2.trans_le hbR.le⟩
  have hBox : Ioo (-b) b ×ˢ Ioo (-b) b ⊆ (e).target := by
    rw [P.crossing.target_eq]
    exact Set.prod_mono hHalf hHalf
  have hSub : B.banks.window ⊆ (e).source := by
    change (P.crossingBanks f b hb hbR.le).window ⊆ _
    rw [P.crossingBanks_window]
    rintro _ ⟨z,hz,rfl⟩
    exact (e).map_target (hBox hz)
  have hRead := F.inter_prefixFace_eq_finalFace f depth (P.disjoint_slits.mono_left hSub)
  exact B.changeFace hRead.symm

/-- The bank label retains the exact chart quadrant at every prefix. -/
public theorem centeredPrefixCrossingBanks_readout (depth : ℕ)
    (b : ℝ) (hb : 0 < b) (hbR : b < R) :
    let B := P.centeredPrefixCrossingBanks f depth b hb hbR
    B.banks.window = (e).symm '' (Ioo (-b) b ×ˢ Ioo (-b) b) ∧
    ∀ a : P.CrossingBankLabel f,
      B.banks.bank a = crossingChartSector e b a.val.1 a.val.2 := by
  intro B
  exact ⟨P.crossingBanks_window f hb hbR.le, fun a ↦ P.crossingBanks_bank f hb hbR.le a⟩

/-- Two prefixes have the same labels, window and physical banks at
the crossing. Later cuts cannot change either tangent ray there. -/
public theorem centeredPrefixCrossingBanks_readout_eq (d₁ d₂ : ℕ)
    (b : ℝ) (hb : 0 < b) (hbR : b < R) :
    let B₁ := P.centeredPrefixCrossingBanks f d₁ b hb hbR
    let B₂ := P.centeredPrefixCrossingBanks f d₂ b hb hbR
    B₁.banks.window = B₂.banks.window ∧ ∀ a : P.CrossingBankLabel f, B₁.banks.bank a = B₂.banks.bank a :=
  ⟨rfl,fun _ ↦ rfl⟩

end FinalCrossingPatch

variable [FiniteDimensional ℝ E]

/-- The native C² crossing chart for the actual minimizing family
simultaneously produces centered banks at all prefixes of the selected
face, with physical quadrant readout. -/
public theorem exists_prefixCrossingBanks (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (hC2 : ∀ l a, ContDiffOn ℝ 2 (D.score l ∘ S.inverse a) (S.charts a).target)
    {p : M} {i k : Option (Fin D.n)} (hik : i ≠ k)
    (hi : D.score i p = 0) (hk : D.score k p = 0) :
    ∃ P : D.FinalCrossingPatch F p i k 2,
      ∀ (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) (depth : ℕ),
        ∃ B : MaterialCenteredBankFamily (F.prefixFace f depth) p (P.CrossingBankLabel f),
          let b := P.crossing.radius / 2
          B.banks.window = P.crossing.chart.symm '' (Ioo (-b) b ×ˢ Ioo (-b) b) ∧
          ∀ a : P.CrossingBankLabel f,
            B.banks.bank a = crossingChartSector P.crossing.chart b a.val.1 a.val.2 := by
  let _ : Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) :=
    D.finite_material_faces hr
  obtain ⟨P⟩ := D.exists_finalCrossingPatch hr F j hCharts hMin (by decide) hC2 hik hi hk
  let b := P.crossing.radius / 2
  have hb : 0 < b := half_pos P.crossing.radius_pos
  have hbR : b < P.crossing.radius := half_lt_self P.crossing.radius_pos
  exact ⟨P,fun f depth ↦ ⟨P.centeredPrefixCrossingBanks f depth b hb hbR,
    P.centeredPrefixCrossingBanks_readout f depth b hb hbR⟩⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
