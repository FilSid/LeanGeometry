module

public import DifferentialGeometry.External.Schoenflies.PrePolygonSep
public import LeanGeometry.Ilmanen1995.UniverseLiftedCoreEuler
public import LeanGeometry.Ilmanen1995.AttachedAnnulusCore
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Intrinsic Euler characteristic of the actual polygonal core -/

namespace LeanGeometry.Ilmanen1995

open Function Geometry Set Topology
open scoped unitInterval

universe u

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => Schoenflies.Plane

set_option maxHeartbeats 600000 in
/-- The genuine finite planar triangulation counts the Euler characteristic
of the whole attached region, with any homeomorphic material realization.
The boundary is collapsed only in the annulus coordinate. -/
public theorem materialEulerCharacteristic_homotopyEquiv_of_polygon_core
    {X : Type u} [TopologicalSpace X]
    (T : SimplicialComplex ℝ Plane) [Finite T.faces]
    (b : S¹ × I → Plane) (hB : IsClosedEmbedding b)
    (hMeet : T.space ∩ range b = range (fun θ ↦ b (θ,0)))
    (q : ↥(T.space ∪ range b) ≃ₜ X) :
    Nonempty (ContinuousMap.HomotopyEquiv T.space X) ∧
      materialEulerCharacteristic X = geometricSurfaceEuler T := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨H,_,_⟩ := exists_homotopyEquiv_attached_annulus_core T.space
    (isCompact_geometricSpace T) b hB hMeet
  let J := H.trans q.toHomotopyEquiv
  have hDim (s : Finset Plane) (hs : s ∈ T.faces) : s.card ≤ 3 := by
    have h := (T.indep hs).card_le_finrank_succ
    have h₂ : Module.finrank ℝ Plane = 2 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
      simp
    rw [Fintype.card_coe] at h
    have hBound := Submodule.finrank_le (vectorSpan ℝ (Set.range (Subtype.val : ↥s → Plane)))
    rw [h₂] at hBound
    omega
  exact ⟨⟨J⟩,materialEulerCharacteristic_eq_geometricSurfaceEuler_of_core T hDim J⟩

end LeanGeometry.Ilmanen1995
