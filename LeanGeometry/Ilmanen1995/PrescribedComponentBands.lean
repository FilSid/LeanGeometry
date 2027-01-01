module

public import LeanGeometry.Ilmanen1995.BlowupAtlasRadialLog

/-! # Proper annular bands on individual components at a prescribed scale

Ilmanen (1995), Lemma 12. The centre need not belong to the concentration set.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set Topology

private theorem isCompact_component_preimage {X : Type*} [TopologicalSpace X]
    {V K : Set X} {x : X} (hx : x ∈ V) (U : TopologicalSpace.Opens X)
    (hU : (U : Set X) = connectedComponentIn V x)
    (hK : IsCompact K) (hKV : K ⊆ V) :
    IsCompact ((Subtype.val : U → X) ⁻¹' K) := by
  have hrel : closure (connectedComponentIn V x) ∩ V ⊆ connectedComponentIn V x := by
    have hp : IsPreconnected (closure (connectedComponentIn V x) ∩ V) :=
      isPreconnected_connectedComponentIn.subset_closure
        (subset_inter subset_closure (connectedComponentIn_subset _ _)) inter_subset_left
    exact hp.subset_connectedComponentIn
      ⟨subset_closure (mem_connectedComponentIn hx), hx⟩ inter_subset_right
  refine IsInducing.subtypeVal.isCompact_iff.mpr ?_
  suffices hh : IsCompact (K ∩ (U : Set X)) by
    convert hh using 1
    ext y
    simp [and_comm]
  rw [hU, show K ∩ connectedComponentIn V x = K ∩ closure (connectedComponentIn V x) from
    subset_antisymm (inter_subset_inter_right _ subset_closure)
      (fun y hy ↦ ⟨hy.1, hrel ⟨hy.2, hKV hy.1⟩⟩)]
  exact hK.inter_right isClosed_closure

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (H : UnconditionalShrinkerAtlasData M E S W ν θ Q) {q : E} {r : ℝ}
    (haway : ball q (r / 2) \ {q} ⊆ Qᶜ) {x : H.atlas.manifold}
    (hx : x ∈ H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}))
    (U : TopologicalSpace.Opens H.atlas.manifold)
    (hU : (U : Set H.atlas.manifold) =
      connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x)

include haway hx hU in
/-- Compactness of each closed radial band inside a material component. -/
public theorem UnconditionalShrinkerAtlasData.isCompact_component_radial_band
    (c d : ℝ) (hc : 0 < c) (hd : d < r / 2) :
    IsCompact {z : U | ‖H.atlas.immersion z.val - q‖ ∈ Icc c d} := by
  have hK : IsCompact (closedBall q d \ ball q c) :=
    (isCompact_closedBall q d).of_isClosed_subset
      (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
  have hsub : closedBall q d \ ball q c ⊆ ball q (r / 2) \ {q} := by
    rintro z ⟨hz, hzc⟩
    exact ⟨closedBall_subset_ball hd hz, fun (h : z = q) ↦ hzc (h.symm ▸ mem_ball_self hc)⟩
  have he : {z : U | ‖H.atlas.immersion z.val - q‖ ∈ Icc c d} =
      (Subtype.val : U → H.atlas.manifold) ⁻¹'
        (H.atlas.immersion ⁻¹' (closedBall q d \ ball q c)) := by
    ext
    simp [dist_eq_norm, and_comm]
  rw [he]
  exact isCompact_component_preimage hx U hU
    (H.isCompact_preimage _ hK (hsub.trans haway)) (preimage_mono hsub)

end LeanGeometry.Ilmanen1995
