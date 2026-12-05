module

public import LeanGeometry.Ilmanen1995.RegularBallPanelInteriorDisjoint
import Mathlib.Tactic.Linarith

/-! # Separation of the native core interior from the closed material panels -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open Set Function Topology
open scoped unitInterval

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

local notation "X" => MaterialCutOpen (F.finalFace f)
local notation "Δ" => standardCoordinateTriangle

/-- The interior of the selected material core does not meet the closed
actual annulus. A point on their inner ring is approached along its
positive-depth fiber from the part of the annulus outside the core. -/
public theorem disjoint_interior_core_annulus :
    Disjoint (interior (d.C f).track.core) (range (d.C f).track.annulus) := by
  let T := (d.C f).track
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨θ,hθ⟩ := T.meet ▸ (show x ∈ T.core ∩ range T.annulus from ⟨interior_subset hx,hy⟩)
  rw [← hθ] at hx
  let g (u : I) := T.annulus (θ,u)
  have hG : Continuous g := T.embedded.continuous.comp (continuous_const.prodMk continuous_id)
  let V := g ⁻¹' interior T.core
  have hV : IsOpen V := isOpen_interior.preimage hG
  obtain ⟨r,hr,hSmall⟩ := Metric.isOpen_iff.mp hV (1 : I) (show (1 : I) ∈ V from hx)
  let δ := min (r/2) (1/2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  let u : I := ⟨1-δ,⟨sub_nonneg.mpr hδ₁,sub_le_self _ hδ.le⟩⟩
  have hu : u ∈ Metric.ball (1 : I) r := by
    rw [Metric.mem_ball]
    change dist (1-δ) (1 : ℝ) < r
    rw [Real.dist_eq,show (1-δ)-1 = -δ by ring,abs_neg,abs_of_pos hδ]
    exact hδr
  have hIn : T.annulus (θ,u) ∈ T.core ∩ range T.annulus :=
    ⟨interior_subset (hSmall hu),mem_range_self (θ,u)⟩
  obtain ⟨s,hs⟩ := T.meet ▸ hIn
  have he := congrArg (fun p : AddCircle (1 : ℝ) × I ↦ p.2.val) (T.embedded.injective hs)
  change (1 : ℝ) = 1-δ at he
  linarith

/-- Every actual lifted core triangle has interior disjoint from every
closed lifted panel triangle in the same cut-open face. -/
public theorem disjoint_core_panelTriangle_interiors {J : Type*}
    (LC : J → Δ → X) (LP : d.Panel f → Fin 2 → Δ → X)
    (hCore : (⋃ j, range (LC j)) = (d.C f).track.core)
    (hStrip : ∀ i, (⋃ j, range (LP i j)) =
      materialAnnulusOver (d.C f).track.annulus (d.panelArc f i))
    (j : J) (i : d.Panel f) (c : Fin 2) :
    Disjoint (interior (range (LC j))) (range (LP i c)) := by
  have hC : range (LC j) ⊆ (d.C f).track.core :=
    hCore ▸ subset_iUnion (fun j ↦ range (LC j)) j
  have hP : range (LP i c) ⊆ materialAnnulusOver (d.C f).track.annulus (d.panelArc f i) :=
    hStrip i ▸ subset_iUnion (fun n ↦ range (LP i n)) c
  have hA : materialAnnulusOver (d.C f).track.annulus (d.panelArc f i) ⊆
      range (d.C f).track.annulus := image_subset_range _ _
  exact (d.disjoint_interior_core_annulus f).mono (interior_mono hC) (hP.trans hA)

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
