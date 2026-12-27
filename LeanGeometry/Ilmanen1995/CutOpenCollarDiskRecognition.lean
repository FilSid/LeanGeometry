module

public import DifferentialGeometry.External.Schoenflies.PolygonalJordan
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A separation criterion for a compact planar realization

Once one lifted boundary circle separates the plane, a compact
regular-closed realization with connected interior and connected exterior
fills its inside. Consequently its whole boundary is that one circle.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Topology Bornology Schoenflies

local notation "Plane" => Schoenflies.Plane

/-- Any genuine separating curve in a bounded region with connected
complement also encloses an inside contained in that region. -/
theorem inside_subset_of_isConnected_compl {U C : Set Plane} (hU : IsBounded U)
    (hExterior : IsConnected Uᶜ) (hCurve : C ⊆ U) :
    inside C ⊆ U := by
  intro z hz
  by_contra hzU
  have hSub : Uᶜ ⊆ Cᶜ := compl_subset_compl.mpr hCurve
  have he := hExterior.isPreconnected.subset_connectedComponentIn hzU hSub
  have hOutsideBound := (hz.2.subset he)
  exact NormedSpace.unbounded_univ ℝ Plane (by simpa only [union_compl_self] using hU.union hOutsideBound)

/-- One genuine separating contour in the frontier forces the entire
compact realization to be its filled bounded side. This excludes a
second boundary circle without identifying any boundary points. -/
theorem compact_planar_eq_closed_inside_of_separating_frontier
    {K C : Set Plane} (hK : IsCompact K) (hRegular : K = closure (interior K))
    (hInt : IsConnected (interior K)) (hExt : IsConnected Kᶜ)
    (hC : IsSeparating C) (hFront : C ⊆ frontier K) :
    interior K = inside C ∧ K = closure (inside C) ∧ frontier K = C := by
  have hSub : inside C ⊆ K := inside_subset_of_isConnected_compl hK.isBounded hExt
    (fun _ hx ↦ hK.isClosed.closure_eq ▸ frontier_subset_closure (hFront hx))
  have hIn : inside C ⊆ interior K := hC.isOpen_inside.subset_interior_iff.mpr hSub
  obtain ⟨z,hz⟩ := hC.isConnected_inside.nonempty
  have hAvoid : interior K ⊆ Cᶜ := fun _ h₁ h₂ ↦ (hFront h₂).2 h₁
  have hOther : interior K ⊆ inside C :=
    hC.connectedComponentIn_eq_inside hz ▸ hInt.isPreconnected.subset_connectedComponentIn (hIn hz) hAvoid
  have hInterior : interior K = inside C := Subset.antisymm hOther hIn
  have hFrontier : frontier K = C := calc
    frontier K = K \ interior K := hK.isClosed.frontier_eq
    _ = closure (interior K) \ interior K := congrArg (fun s ↦ s \ interior K) hRegular
    _ = frontier (inside C) := by rw [hInterior,hC.isOpen_inside.frontier_eq]
    _ = C := hC.frontier_inside
  exact ⟨hInterior,hInterior ▸ hRegular,hFrontier⟩

end LeanGeometry.Ilmanen1995
