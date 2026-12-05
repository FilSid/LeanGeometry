module

public import LeanGeometry.Ilmanen1995.PhysicalPanelSideIncidence
import all LeanGeometry.Ilmanen1995.CommonSlitSubdivision
import all LeanGeometry.Ilmanen1995.InscribedPolygonCollar
import Mathlib.Tactic.Linarith

/-! # The full physical carrier of the synchronized panel children -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open AffineMap Set
open scoped unitInterval

variable {M A : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : A → I → M} (d : RegularBallSharedChordData F k path)

/-- Both refinements of a physical edge cover its entire closed material
path. This applies to the one-bank sphere edges and to the paired
interior banks, independently of the local collar parametrizations. -/
public theorem iUnion_physicalPanelEdgePath_eq_range (e : A) :
    (⋃ r : d.physicalPanelRanks e, range (d.physicalPanelEdgePath ⟨e,r⟩)) = range (path e) := by
  apply subset_antisymm
  · rintro x hx
    obtain ⟨u, t, rfl⟩ := mem_iUnion.mp hx
    exact mem_range_self (refinedUnitEdgeParameter u.1
      (unitAffine (d.nodes.physical (e,u.1) u.2.castSucc) (d.nodes.physical (e,u.1) u.2.succ) t))
  · rintro x ⟨t,rfl⟩
    have hk : 0 < k := by have h := d.fineness; omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨i,hi⟩ := unitMesh_interval_cover hk t.property
    let u : I := ⟨k*t.val-i.val,
      by linarith [(div_le_iff₀ hkR).mp hi.1],
      by linarith [(le_div_iff₀ hkR).mp hi.2]⟩
    have hu : refinedUnitEdgeParameter i u = t := by
      apply Subtype.ext
      change ((i.val : ℝ)+(k*t.val-i.val))/k = t.val
      rw [show (i.val : ℝ)+(k*t.val-i.val) = t.val*k by ring,mul_div_cancel_right₀ _ hkR.ne']
    let p := fun j ↦ (d.nodes.physical (e,i) j).val
    have hp : StrictMono p := d.nodes.increasing (e,i)
    have h0 : p 0 = 0 := congrArg Subtype.val (d.nodes.first (e,i))
    have h1 : p (Fin.last (d.nodes.count (e,i))) = 1 := congrArg Subtype.val (d.nodes.last (e,i))
    obtain ⟨j,hj⟩ := mem_closed_cell (d.nodes.pos (e,i)) hp
      (show u.val ∈ Icc (p 0) (p (Fin.last (d.nodes.count (e,i)))) by simpa only [h0,h1] using u.property)
    have hseg : u.val ∈ segment ℝ (p j.castSucc) (p j.succ) :=
      (segment_eq_Icc (hp.monotone (Fin.castSucc_le_succ j))).symm ▸ hj
    obtain ⟨s,hs,hEq⟩ := (segment_eq_image_lineMap ℝ _ _).subset hseg
    have hQ : unitAffine (d.nodes.physical (e,i) j.castSucc)
        (d.nodes.physical (e,i) j.succ) ⟨s,hs⟩ = u := Subtype.ext hEq
    refine mem_iUnion.mpr ⟨⟨i,j⟩,⟨s,hs⟩,?_⟩
    change path e (refinedUnitEdgeParameter i (unitAffine _ _ ⟨s,hs⟩)) = path e t
    rw [hQ,hu]

/-- Refining all edges in a given physical family preserves its whole
carrier, including vertices shared by multiple closed edges. -/
public theorem iUnion_physicalPanelEdgePath_eq_iUnion_ranges
    {J : Type*} (edge : J → A) :
    (⋃ e : (Σ j, d.physicalPanelRanks (edge j)), range (d.physicalPanelEdgePath ⟨edge e.1,e.2⟩)) =
      ⋃ j, range (path (edge j)) := by
  rw [iUnion_sigma]
  refine iUnion_congr fun j ↦ ?_
  exact d.iUnion_physicalPanelEdgePath_eq_range (edge j)

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
