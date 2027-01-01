module

public import LeanGeometry.Ilmanen1995.WindowCut
public import LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents
import LeanGeometry.Ilmanen1995.BoundaryComponentFenchel
import Mathlib.Tactic.Linarith

/-! # Boundary cost on each material component of a regular window cut -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set MeasureTheory Topology Metric
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [T2Space M] {S : ProperImmersedSurfaceSlice M E} {y : E} {r δ ε : ℝ} {n : ℕ}

local notation "cut" => S.position ⁻¹' closedBall y r
local notation "sph" => S.position ⁻¹' sphere y r

omit [BorelSpace M] [T2Space M] in
public theorem IsCoveringMaterialCut.component_split
    (h : S.IsCoveringMaterialCut y 1 r n) (c : ConnectedComponents ↥(cut)) :
    IsCompact (materialComponent c) ∧ ∃ Z : Set M, IsCompact Z ∧
      Disjoint (materialComponent c) Z ∧ (cut) = materialComponent c ∪ Z := by
  let _ := h.2.2.1.2.1
  let := isCompact_iff_compactSpace.mp (S.proper.isCompact_preimage (isCompact_closedBall y r))
  let U := ConnectedComponents.mk ⁻¹' {c}
  have hU : IsOpen U := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    have he : U = connectedComponent x := Set.ext fun _ ↦ ConnectedComponents.coe_eq_coe'
    rw [he]
    exact isOpen_finite_component x
  have hC : IsCompact (materialComponent c) :=
    (S.proper.isCompact_preimage (isCompact_closedBall y r)).of_isClosed_subset
      (component_closed (isClosed_closedBall.preimage S.proper.continuous) c)
      (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  refine ⟨hC,Subtype.val '' Uᶜ,hU.isClosed_compl.isCompact.image continuous_subtype_val,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,he⟩
    exact hz ((Subtype.ext he : z = x).symm ▸ hx)
  · change _ = Subtype.val '' U ∪ Subtype.val '' Uᶜ
    rw [← image_union, union_compl_self,image_univ,Subtype.range_coe]

public theorem IsCoveringMaterialCut.component_majorant_lt
    (h : S.IsCoveringMaterialCut y 1 r n) (K : S.RadialCoareaKernel y 1)
    (hFull : (sph) ⊆ ⋃ j, (K.chart j).source)
    (hi : Integrable (S.radialCurvatureMajorant y K.gradient) (K.exteriorSlice r))
    (hb : (∫ z, S.radialCurvatureMajorant y K.gradient z ∂K.exteriorSlice r) <
      2*Real.pi*n + δ)
    (c : ConnectedComponents ↥(cut)) :
    (∫ z in materialComponent c, S.radialCurvatureMajorant y K.gradient z ∂K.exteriorSlice r) <
      2*Real.pi + δ := by
  let _ := h.2.2.1.2.1
  let _ := Fintype.ofFinite (ConnectedComponents ↥(cut))
  let cost (b : ConnectedComponents ↥(cut)) :=
    ∫ z in materialComponent b, S.radialCurvatureMajorant y K.gradient z ∂K.exteriorSlice r
  have hs (b : ConnectedComponents ↥(cut)) : MeasurableSet (materialComponent b) :=
    (h.component_split b).1.measurableSet
  have hsum : (∑ b, cost b) < 2*Real.pi*n + δ := by
    unfold cost
    rw [← integral_iUnion_fintype hs (component_disjoint _) (fun _ ↦ hi.integrableOn),
      component_cover]
    exact (setIntegral_le_integral hi (Eventually.of_forall
      (S.radialCurvatureMajorant_nonneg y K.gradient))).trans_lt hb
  have hlo (b) : 2*Real.pi ≤ cost b := by
    obtain ⟨i,hi'⟩ := h.2.2.1.2.2.2.2.2.2
    obtain ⟨a,ha⟩ := hi'.2 b
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
    refine K.two_pi_le_integral_majorant_on h.1.1 hFull h.2.1 hi (hs b) x ?_
    intro z hz
    exact ⟨inclusion i z,(congrArg (continuous_inclusion i).connectedComponentsMap hz).trans ha,rfl⟩
  have hl := Finset.single_le_sum (f := fun b ↦ cost b - 2*Real.pi)
    (fun i _ ↦ sub_nonneg.mpr (hlo i)) (Finset.mem_univ c)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    h.2.2.1.2.2.2.1,nsmul_eq_mul] at hl
  change cost c < _
  linarith only [hl,hsum]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
