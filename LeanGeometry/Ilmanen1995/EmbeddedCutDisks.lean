module

public import LeanGeometry.Ilmanen1995.CollaredCoreBall
public import LeanGeometry.Ilmanen1995.LabeledMaterialCuts

/-! # Closed disk topology of each embedded labeled component -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : ProperImmersedSurfaceSlice M E}
    {p : E} {a r : ℝ} {m : ℕ} {D : Fin m → Set M}

/-- Every entire labeled component and its embedded image are closed
topological disks. The closed ball used in the cut is unchanged. -/
public theorem IsComponentLabeling.closed_disks
    (h : X.IsComponentLabeling p a r m D)
    (hX : ContMDiff IP 𝓘(ℝ, E) ∞ X.position) (j : Fin m)
    (he : IsClosedEmbedding ((D j).domRestrict X.position)) :
    Nonempty (↥(D j) ≃ₜ ↥(closedBall (0:ℂ) 2)) ∧
    Nonempty (↥(X.position '' D j) ≃ₜ ↥(closedBall (0:ℂ) 2)) := by
  obtain ⟨hc,b,hb⟩ := h
  obtain ⟨C,hC,e,hc'⟩ := hc.exists_material_disk hX (b j)
  obtain ⟨u⟩ := C.closed_disk_of_outer_coordinates e hc'
  let v := (Homeomorph.setCongr ((hb j).trans hC.symm)).trans u
  have hIm : range ((D j).domRestrict X.position) = X.position '' D j := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  exact ⟨⟨v⟩,⟨(he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hIm)).symm.trans v⟩⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
