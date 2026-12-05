module

public import LeanGeometry.Ilmanen1995.CornerAffineCollarPhase

/-! # Affine corner phase in the planar coordinates of the native band -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology

local notation "S¹" => AddCircle (1 : ℝ)

variable {X P : Type*} [TopologicalSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : X → ℂ} {V : Set X}

/-- The corner phase readout in the native band's real-linear plane. The
same affine scalar is constant in the actual collar direction after
transport, and its real phase is increasing through the original visit. -/
public theorem PhysicalBoundaryGraph.exists_transport_affine_phase_readout_of_const_inward
    (hp : Continuous p) (phase : S¹ ≃ₜ ↥Vᶜ) (d : ↥Vᶜ → ℂ) {x s : ℝ}
    (G : PhysicalBoundaryGraph p V (phase (x : S¹)).val)
    (hd : d =ᶠ[𝓝 (phase (x : S¹))] fun _ ↦ d (phase (x : S¹)))
    (hInward : IsStrictMaterialInward p V (phase (x : S¹)).val (d (phase (x : S¹))))
    (E : ℂ ≃L[ℝ] P) (e : OpenPartialHomeomorph P (S¹ × ℝ)) (depth : ℝ → ℝ)
    (hTrack : ∀ u ∈ e.target, e.symm u = E (p (phase u.1).val + depth u.2 • d (phase u.1)))
    (hx : ((x : S¹),s) ∈ e.target) {T : Set P} (hT : IsOpen T)
    (hxT : e.symm ((x : S¹),s) ∈ T) :
    ∃ (W : Set P) (q : P → ℝ) (L : P →ᵃ[ℝ] ℝ) (k : ℝ → ℝ),
      IsOpen W ∧ e.symm ((x : S¹),s) ∈ W ∧ W ⊆ T ∩ e.source ∧
      EqOn (fun y ↦ (q y : S¹)) (fun y ↦ (e y).1) W ∧
      q ∘ (fun t : ℝ ↦ e.symm ((t : S¹),s)) =ᶠ[𝓝 x] id ∧
      EqOn q (k ∘ L) W ∧ ContinuousOn k (L '' W) ∧ StrictMonoOn k (L '' W) ∧
      L.linear (E (d (phase (x : S¹)))) = 0 := by
  let eC := (E.toHomeomorph.transOpenPartialHomeomorph e).symm
  have hMove (u : S¹ × ℝ) (hu : u ∈ eC.source) :
      eC u = p (phase u.1).val + depth u.2 • d (phase u.1) := by
    change E.symm (e.symm u) = _
    rw [hTrack u hu, E.symm_apply_apply]
  have hX : ((x : S¹),s) ∈ eC.source := hx
  have hxTC : eC ((x : S¹),s) ∈ E ⁻¹' T := by
    change E (E.symm (e.symm ((x : S¹),s))) ∈ T
    rwa [E.apply_symm_apply]
  obtain ⟨W,q,L,k,hW,hγ,hWT,hPhase,hCore,hAff,hC,hMono,hZero⟩ :=
    G.exists_affine_phase_readout_of_const_inward hp phase d hd hInward eC depth hMove hX
      (hT.preimage E.continuous) hxTC
  let L' : P →ᵃ[ℝ] ℝ := L.comp E.symm.toLinearEquiv.toLinearMap.toAffineMap
  have hImage : L' '' (E '' W) = L '' W := by
    rw [image_image]
    apply EqOn.image_eq
    intro z _
    change L (E.symm (E z)) = L z
    rw [E.symm_apply_apply]
  refine ⟨E '' W,q ∘ E.symm,L',k,E.toHomeomorph.isOpenMap _ hW,?_,?_,?_,hCore,?_,hImage.symm ▸ hC,hImage.symm ▸ hMono,?_⟩
  · exact ⟨eC ((x : S¹),s),hγ,E.apply_symm_apply (e.symm ((x : S¹),s))⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hWT hz
  · rintro _ ⟨z,hz,rfl⟩
    change ((q (E.symm (E z)) : ℝ) : S¹) = (e (E z)).1
    rw [E.symm_apply_apply]
    exact hPhase hz
  · rintro _ ⟨z,hz,rfl⟩
    change q (E.symm (E z)) = k (L (E.symm (E z)))
    rw [E.symm_apply_apply]
    exact hAff hz
  · change L.linear (E.symm (E (d (phase (x : S¹))))) = 0
    rwa [E.symm_apply_apply]

end LeanGeometry.Ilmanen1995
