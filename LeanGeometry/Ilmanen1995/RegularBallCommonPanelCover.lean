module

public import LeanGeometry.Ilmanen1995.RegularBallCommonPanelSeams
import all LeanGeometry.Ilmanen1995.CommonSlitSubdivision -- coverage of the closed cells of sorted nodes
import all LeanGeometry.Ilmanen1995.InscribedPolygonCollar -- coverage of a closed uniform mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Coverage by the synchronized material panels of one face -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open AffineMap Function Set Topology
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)


/-- The final panel index on one face, using the original visit, its
uniform subedge, and a child interval of the common marked subdivision. -/
@[expose] public def Panel (f : ConnectedComponents ↥U) : Type :=
  Σ i : Fin (d.length f), Σ j : Fin k, Fin (d.nodes.count (d.physicalKey ⟨f,(i,j)⟩))

/-- The piece of the original periodic phase corresponding to a final
synchronized inner chord. -/
@[expose] public noncomputable def panelArc (f : ConnectedComponents ↥U) (i : d.Panel f) : Set S¹ :=
  let v : Σ f, Fin (d.length f) × Fin k := ⟨f,(i.1,i.2.1)⟩
  let q := ((d.C f).chord i.1 i.2.1).q
  materialVisitPhase i.1 '' Icc (q (d.nodes.inner v i.2.2.castSucc).val)
    (q (d.nodes.inner v i.2.2.succ).val)

/-- The final pulled-back child arcs cover the original phase, including
the endpoints at the wrap of the periodic parameter. -/
public theorem iUnion_panelArc (f : ConnectedComponents ↥U) : (⋃ i, d.panelArc f i) = univ := by
  let n := d.length f
  let N := n*k
  have hn : 0 < n := d.positive f
  have hk : 0 < k := by have h := d.fineness; omega
  have hN : 0 < N := Nat.mul_pos hn hk
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hPeriod : ((↑) : ℝ → S¹) '' Icc (0 : ℝ) 1 = univ := by
    simpa only [zero_add] using AddCircle.coe_image_Icc_eq (a := (0 : ℝ)) (p := (1 : ℝ))
  apply eq_univ_of_forall
  intro φ
  obtain ⟨x,hx,rfl⟩ : φ ∈ ((↑) : ℝ → S¹) '' Icc (0 : ℝ) 1 :=
    hPeriod.symm ▸ mem_univ φ
  obtain ⟨l,hl⟩ := unitMesh_interval_cover hN hx
  let ij : Fin n × Fin k := finProdFinEquiv.symm l
  have hI : finProdFinEquiv ij = l := finProdFinEquiv.apply_symm_apply _
  let z : I := ⟨(N : ℝ)*x-l.val, by linarith [(div_le_iff₀ hNR).mp hl.1],
    by linarith [(le_div_iff₀ hNR).mp hl.2]⟩
  have hPhase : materialVisitPhase ij.1 (refinedUnitEdgeParameter ij.2 z).val = (x : S¹) := by
    unfold materialVisitPhase
    rw [show ((ij.1.val : ℝ)+(refinedUnitEdgeParameter ij.2 z).val)/(n : ℝ) =
      (((finProdFinEquiv ij).val : ℝ)+z.val)/((n*k : ℕ) : ℝ)
      from refinedUnitEdgeParameter_normalizedPhase ij.1 ij.2 z,hI]
    congr 1
    change ((l.val : ℝ)+((N : ℝ)*x-l.val))/(N : ℝ) = x
    field_simp
    ring
  let v : Σ f, Fin (d.length f) × Fin k := ⟨f,ij⟩
  let arc := (d.C f).chord ij.1 ij.2
  let q (j : Fin (d.nodes.count (d.physicalKey v)+1)) := arc.q (d.nodes.inner v j).val
  have hqRead (j : Fin (d.nodes.count (d.physicalKey v)+1)) :
      q j = (refinedUnitEdgeParameter ij.2 (d.nodes.localOuter v j)).val := by
    have h := arc.phase_read (d.nodes.inner v j)
    change (refinedUnitEdgeParameter ij.2 (arc.phase (d.nodes.inner v j))).val = q j at h
    rw [show arc.phase (d.nodes.inner v j) = d.nodes.localOuter v j
      from d.nodes.phase_inner v j] at h
    exact h.symm
  have hAff : StrictMono (fun t : I ↦ (refinedUnitEdgeParameter ij.2 t).val) := by
    intro a b hab
    change ((ij.2.val : ℝ)+a.val)/(k : ℝ) < ((ij.2.val : ℝ)+b.val)/(k : ℝ)
    exact div_lt_div_of_pos_right (add_lt_add_right (show a.val < b.val from hab) _) hkR
  have hq : StrictMono q := by
    intro a b hab
    rw [hqRead,hqRead]
    exact hAff (d.nodes.localOuter_increasing v hab)
  have hEnds := d.nodes.localOuter_endpoints v
  have hz : (refinedUnitEdgeParameter ij.2 z).val ∈ Icc (q 0)
      (q (Fin.last (d.nodes.count (d.physicalKey v)))) := by
    have h0 := (hqRead 0).trans
      (congrArg (fun t : I ↦ (refinedUnitEdgeParameter ij.2 t).val) hEnds.1)
    have h1 := (hqRead (Fin.last (d.nodes.count (d.physicalKey v)))).trans
      (congrArg (fun t : I ↦ (refinedUnitEdgeParameter ij.2 t).val) hEnds.2)
    rw [h0,h1]
    exact ⟨hAff.monotone (show (0 : I) ≤ z from z.property.1),
      hAff.monotone (show z ≤ (1 : I) from z.property.2)⟩
  obtain ⟨s,hs⟩ := mem_closed_cell (d.nodes.pos (d.physicalKey v)) hq hz
  exact mem_iUnion.mpr ⟨⟨ij.1,ij.2,s⟩,(refinedUnitEdgeParameter ij.2 z).val,hs,hPhase⟩

/-- The final panels cover the entire actual material annulus of this
cut face. Its true core and those panels cover the entire cut face. -/
public theorem iUnion_panelStrip (f : ConnectedComponents ↥U) :
    let track := (d.C f).track
    (⋃ i, materialAnnulusOver track.annulus (d.panelArc f i)) = range track.annulus ∧
    track.core ∪ (⋃ i, materialAnnulusOver track.annulus (d.panelArc f i)) = univ := by
  intro track
  have h := iUnion_materialAnnulusOver track.annulus (d.panelArc f) (d.iUnion_panelArc f)
  exact ⟨h,h.symm ▸ track.cover⟩

/-- The intersection with the actual core is precisely the inner phase
arc of each final panel. The zero-depth copies do not enter this seam. -/
public theorem core_inter_panelStrip (f : ConnectedComponents ↥U) (i : d.Panel f) :
    let track := (d.C f).track
    track.core ∩ materialAnnulusOver track.annulus (d.panelArc f i) =
      (fun t : S¹ ↦ track.annulus (t,1)) '' d.panelArc f i := by
  intro track
  exact core_inter_materialAnnulusOver track.embedded.injective track.meet _

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
