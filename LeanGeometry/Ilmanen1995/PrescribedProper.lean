module

public import LeanGeometry.Ilmanen1995.PrescribedComponentBands
import LeanGeometry.Ilmanen1995.RegularBranchedLocus
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-! # Properness of an individual sheet over a punctured ball

Compact interior bands control the preimage of any compact part of the
punctured ball. This applies also to components not reaching the centre.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Function MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure E} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {Q : Set E}
    {r : ℝ} {q : E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)



/-- Properness into the punctured target, together with smoothness and full
rank in the ambient space. -/
public theorem component_proper_immersion
    (haway : ball q (r / 2) \ {q} ⊆ Qᶜ) {x : D.atlas.manifold}
    (hx : x ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}))
    (U : TopologicalSpace.Opens D.atlas.manifold)
    (hU : (U : Set D.atlas.manifold) =
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x) :
    ∃ g : U → ↥(ball q (r / 2) \ {q}), (∀ z, (g z : E) = D.atlas.immersion z.val) ∧
      IsProperMap g ∧ ContMDiff IP 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) ∧
      ∀ z, Injective (mfderiv IP 𝓘(ℝ, E) (Subtype.val ∘ g) z) := by
  let V := ball q (r / 2) \ {q}
  have hsub (z : U) : D.atlas.immersion z.val ∈ V :=
    connectedComponentIn_subset _ x (hU.le z.property)
  let g : U → V := fun z ↦ ⟨_, hsub z⟩
  have hs : ContMDiff IP IP ∞ (Subtype.val : U → D.atlas.manifold) := contMDiff_subtype_val
  have hF := D.atlas.contMDiff_immersion
  have hG : ContMDiff IP 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) := hF.comp hs
  refine ⟨g, fun _ ↦ rfl, ?_, hG, ?_⟩
  · have ho : IsOpen V := isOpen_ball.sdiff isClosed_singleton
    let _ : LocallyCompactSpace V := ho.locallyCompactSpace
    have hg : Continuous g := hG.continuous.subtype_mk hsub
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hg, ?_⟩
    intro K hK
    rcases K.eq_empty_or_nonempty with he | hne
    · rw [he, preimage_empty]
      exact isCompact_empty
    have hρ : Continuous (fun p : V ↦ ‖p.val - q‖) :=
      (continuous_subtype_val.sub continuous_const).norm
    obtain ⟨u, _, hu⟩ := hK.exists_isMinOn hne hρ.continuousOn
    obtain ⟨v, _, hv⟩ := hK.exists_isMaxOn hne hρ.continuousOn
    have hu' : 0 < ‖u.val - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr u.property.2)
    have hv' : ‖v.val - q‖ < r / 2 := by rw [← dist_eq_norm]; exact v.property.1
    refine (D.isCompact_component_radial_band haway hx U hU _ _ hu' hv').of_isClosed_subset
      (hK.isClosed.preimage hg) ?_
    intro z hz
    exact ⟨hu (show g z ∈ K from hz), hv (show g z ∈ K from hz)⟩
  · intro z
    change Injective (mfderiv IP 𝓘(ℝ, E) (D.atlas.immersion ∘ Subtype.val) z)
    rw [mfderiv_comp z (hF.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
    exact (D.atlas.injective_mfderiv_immersion _).comp
      (TauCeti.Manifold.mfderiv_subtype_val_injective (I := IP) z)

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
