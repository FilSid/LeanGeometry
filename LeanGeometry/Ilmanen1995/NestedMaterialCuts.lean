module

public import LeanGeometry.Ilmanen1995.CoveringCutsAtDensity
import Mathlib.Tactic.Linarith

/-! # All inner balls reach the selected components, with bijections between nested scales -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology

namespace ProperImmersedSurfaceSlice

private theorem of_coverage {X : Type*} [TopologicalSpace X] {D A B : Set X}
    (hD : D ⊆ A) (hA : A ⊆ B) (h : CoversMaterialComponents D B)
    [Finite (ConnectedComponents A)] [Finite (ConnectedComponents B)]
    (he : Nat.card (ConnectedComponents A) = Nat.card (ConnectedComponents B)) :
    Bijective (continuous_inclusion hA).connectedComponentsMap := by
  classical
  let := Fintype.ofFinite (ConnectedComponents A)
  let := Fintype.ofFinite (ConnectedComponents B)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simpa only [Nat.card_eq_fintype_card] using he⟩
  obtain ⟨i,hi⟩ := h
  intro z
  obtain ⟨w,rfl⟩ := hi z
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe w
  exact ⟨ConnectedComponents.mk (inclusion hD x),rfl⟩

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {S : ProperImmersedSurfaceSlice M E} {p : E} {a b r s : ℝ} {m : ℕ}

/-- Inclusion pairs smaller and larger cuts without loss or merging once
the core of the smaller cut reaches all components of the larger one. -/
public theorem IsCoveringMaterialCut.nested (hr : S.IsCoveringMaterialCut p a r m)
    (hs : S.IsCoveringMaterialCut p b s m) (hb : b*2 ≤ a)
    (hc : CoversMaterialComponents (S.position ⁻¹' Metric.ball p b)
      (S.position ⁻¹' Metric.closedBall p r)) :
    ∃ i : S.position ⁻¹' Metric.closedBall p s ⊆ S.position ⁻¹' Metric.closedBall p r,
      Bijective (continuous_inclusion i).connectedComponentsMap := by
  have h := preimage_mono (f := S.position)
    (Metric.closedBall_subset_closedBall (x := p) (hs.1.2.le.trans (hb.trans hr.1.1.le)))
  obtain ⟨_,h₁,_,he,_⟩ := hr.2.2.1
  obtain ⟨_,h₂,_,he',_⟩ := hs.2.2.1
  exact ⟨h,of_coverage (preimage_mono ((Metric.ball_subset_ball hs.1.1.le).trans
    Metric.ball_subset_closedBall)) h hc (he'.trans he.symm)⟩

/-- At every sufficiently small scale one can select cuts, and every
eligible cut is reached by every fixed inner ball on a late tail. For
any smaller scale at most half as large, cuts exist on both scales
simultaneously and every pair has bijective component correspondence. -/
@[expose] public def HasNestedMaterialCuts (S : ℕ → ProperImmersedSurfaceSlice M E)
    (p : E) (m : ℕ) : Prop :=
  ∀ᶠ a : ℝ in 𝓝[>] 0,
    (∀ᶠ i in atTop, ∃ r, (S i).IsCoveringMaterialCut p a r m) ∧
    (∀ s ∈ Ioc (0:ℝ) a, ∀ᶠ i in atTop, ∀ r, (S i).IsCoveringMaterialCut p a r m →
      CoversMaterialComponents ((S i).position ⁻¹' Metric.ball p s)
        ((S i).position ⁻¹' Metric.closedBall p r)) ∧
    ∀ b ∈ Ioc (0:ℝ) (a/2), ∀ᶠ i in atTop,
      (∃ r, (S i).IsCoveringMaterialCut p a r m) ∧
      (∃ s, (S i).IsCoveringMaterialCut p b s m) ∧
      ∀ r s, (S i).IsCoveringMaterialCut p a r m → (S i).IsCoveringMaterialCut p b s m →
        ∃ f : (S i).position ⁻¹' Metric.closedBall p s ⊆ (S i).position ⁻¹' Metric.closedBall p r,
          Bijective (continuous_inclusion f).connectedComponentsMap

private theorem nested_of_covering {Z : ℕ → ProperImmersedSurfaceSlice M E}
    (h : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (∀ᶠ i in atTop, ∃ r, (Z i).IsCoveringMaterialCut p a r m) ∧
      ∀ s ∈ Ioc (0:ℝ) a, ∀ᶠ i in atTop, ∀ r, (Z i).IsCoveringMaterialCut p a r m →
        CoversMaterialComponents ((Z i).position ⁻¹' Metric.ball p s)
          ((Z i).position ⁻¹' Metric.closedBall p r)) :
    HasNestedMaterialCuts Z p m := by
  obtain ⟨d,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [h,Ioo_mem_nhdsGT hd] with a ha hA
  refine ⟨ha.1,ha.2,?_⟩
  intro b hb
  have hb' : b*2 ≤ a := by linarith only [hb.2]
  have hba : b ≤ a := by linarith only [hb',hb.1]
  have hB := hsub (show b ∈ Ioo 0 d from ⟨hb.1,hba.trans_lt hA.2⟩)
  filter_upwards [ha.1,hB.1,ha.2 b ⟨hb.1,hba⟩] with i hr hs hc
  exact ⟨hr,hs,fun r _ hr' hs' ↦ hr'.nested hs' hb' (hc r hr')⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
