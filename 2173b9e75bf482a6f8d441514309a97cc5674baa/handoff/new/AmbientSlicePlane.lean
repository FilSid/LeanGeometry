/-!
# Ambient planes of compact embedded slices

Append to the strict client formed from FixedTimeSlice and SliceRectifiability.
The graph measure below uses the pushforward of induced area.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow

open Set MeasureTheory LeanGeometry.GMT.Varifold
open scoped Manifold ContDiff

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)

/-- An off-image value independent of the material manifold, even when it is empty. -/
theorem nonempty_hypersurface_plane (n : ℕ) :
    Nonempty (OpenGA.Grassmannian V(n+1) n) := by
  have h : Module.finrank ℝ V(n) ≤ Module.finrank ℝ V(n+1) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact Nat.le_succ n
  obtain ⟨L, hL⟩ := finrank_le_iff_exists_linearMap.mp h
  exact ⟨⟨L.range, (LinearMap.finrank_range_of_inj hL).trans finrank_euclideanSpace_fin⟩⟩

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
  {I : Set ℝ} (A : GeneralSmoothFlow n P I) {t : ℝ}

/-- At a single injective slice the material plane descends to a Borel field.
It is continuous on the carrier, with pointwise agreement at every material point.
The graph and weight identities retain the pushforward area measure. -/
theorem exists_ambient_slice_plane (ht : t ∈ I)
    (hinj : Function.Injective (fun p ↦ A.position (t, p))) :
    let F := fun p ↦ A.position (t, p)
    let M := range F
    MeasurableSet M ∧ TauCeti.CountablyRectifiable n M ∧ μHE[n] M < ⊤ ∧
      ∃ (T : P → OpenGA.Grassmannian V(n+1) n) (Q : V(n+1) → OpenGA.Grassmannian V(n+1) n),
        Continuous T ∧ Measurable Q ∧ ContinuousOn Q M ∧ Q ∘ F = T ∧
        (∀ p, (Q (F p)).plane = (mvfderiv 𝓘(ℝ, V(n)) F p).range) ∧
        (A.inducedArea t).map (fun p ↦ (F p, T p)) =
          ((A.inducedArea t).map F).map (fun x ↦ (x, Q x)) ∧
        weight ((A.inducedArea t).map (fun p ↦ (F p, T p))) = (A.inducedArea t).map F := by
  intro F M
  obtain ⟨hm, hr, ha⟩ := A.slice_carrier ht
  obtain ⟨T, hc, hplane, hw⟩ := exists_continuous_slice_plane A ht
  have hF : Continuous F := (A.immersion t ht).contMDiff.continuous
  have he := hF.isClosedEmbedding hinj
  obtain ⟨Q, hQ, heq⟩ := he.measurableEmbedding.exists_measurable_extend hc.measurable
    (fun _ ↦ nonempty_hypersurface_plane n)
  refine ⟨hm, hr, ha, T, Q, hc, hQ, ?_, heq, ?_, ?_, hw⟩
  · change ContinuousOn Q (range F)
    rw [← image_univ, he.isInducing.continuousOn_image_iff, heq]
    exact hc.continuousOn
  · intro p
    rw [show Q (F p) = T p from congrFun heq p]
    exact hplane p
  · have hgraph : Measurable (fun x ↦ (x, Q x)) := measurable_id.prodMk hQ
    rw [Measure.map_map hgraph hF.measurable, ← heq]
    rfl

assert_no_sorry nonempty_hypersurface_plane
assert_no_sorry exists_ambient_slice_plane

/-- Both endpoints, including when the interval consists of one point. -/
theorem exists_ambient_slice_plane_at_endpoints {a b : ℝ} (hab : a ≤ b)
    (G : GeneralSmoothFlow n P (Icc a b)) (ht : t = a ∨ t = b)
    (hinj : Function.Injective (fun p ↦ G.position (t, p))) :
    let F := fun p ↦ G.position (t, p)
    ∃ Q : V(n+1) → OpenGA.Grassmannian V(n+1) n,
      Measurable Q ∧ ContinuousOn Q (range F) ∧
      ∀ p, (Q (F p)).plane = (mvfderiv 𝓘(ℝ, V(n)) F p).range := by
  have h : t ∈ Icc a b := by
    rcases ht with rfl | rfl
    · exact left_mem_Icc.mpr hab
    · exact right_mem_Icc.mpr hab
  obtain ⟨_, _, _, _, Q, _, hm, hc, _, hp, _⟩ := G.exists_ambient_slice_plane h hinj
  exact ⟨Q, hm, hc, hp⟩

assert_no_sorry exists_ambient_slice_plane_at_endpoints

example [IsEmpty P] (ht : t ∈ I) :
    ∃ Q : V(n+1) → OpenGA.Grassmannian V(n+1) n,
      Measurable Q ∧ ContinuousOn Q (range fun p ↦ A.position (t, p)) := by
  obtain ⟨_, _, _, _, Q, _, hm, hc, _⟩ :=
    A.exists_ambient_slice_plane ht (fun {p} ↦ isEmptyElim p)
  exact ⟨Q, hm, hc⟩

end LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
