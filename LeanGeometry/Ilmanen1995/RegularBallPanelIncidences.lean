module

public import LeanGeometry.Ilmanen1995.RegularBallCommonPanelCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Exact intersections of distinct synchronized material panels -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open Function Set
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "π" => ((↑) : ℝ → S¹)

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

/-- Real period coordinate of a refined node in one selected original
visit. Before reducing modulo one, all panel intervals lie in [0,1]. -/
@[expose] public noncomputable def panelNodeTime (i : Fin (d.length f)) (j : Fin k)
    (w : Fin (d.nodes.count (d.physicalKey ⟨f,(i,j)⟩)+1)) : ℝ :=
  ((i.val : ℝ)+((d.C f).chord i j).q (d.nodes.inner ⟨f,(i,j)⟩ w).val)/(d.length f : ℝ)

/-- The two material descriptions of the final subarc agree before the
circle quotient, using the actual phase of its native chord. -/
public theorem panelArc_eq_periodInterval (u : d.Panel f) :
    d.panelArc f u = π '' Icc (d.panelNodeTime f u.1 u.2.1 u.2.2.castSucc)
      (d.panelNodeTime f u.1 u.2.1 u.2.2.succ) := by
  let i := u.1
  let j := u.2.1
  let arc := (d.C f).chord i j
  let a := arc.q (d.nodes.inner ⟨f,(i,j)⟩ u.2.2.castSucc).val
  let b := arc.q (d.nodes.inner ⟨f,(i,j)⟩ u.2.2.succ).val
  have hn : (0 : ℝ) < d.length f := by exact_mod_cast d.positive f
  have hImage : (fun x : ℝ ↦ ((i.val : ℝ)+x)/(d.length f : ℝ)) '' Icc a b =
      Icc (((i.val : ℝ)+a)/(d.length f : ℝ)) (((i.val : ℝ)+b)/(d.length f : ℝ)) := by
    apply subset_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨div_le_div_of_nonneg_right (add_le_add_right hx.1 _) hn.le,
        div_le_div_of_nonneg_right (add_le_add_right hx.2 _) hn.le⟩
    · intro x hx
      refine ⟨(d.length f : ℝ)*x-i.val,⟨?_,?_⟩,?_⟩
      · linarith [(div_le_iff₀ hn).mp hx.1]
      · linarith [(le_div_iff₀ hn).mp hx.2]
      · field_simp
        ring
  calc
    d.panelArc f u = π '' ((fun x : ℝ ↦ ((i.val : ℝ)+x)/(d.length f : ℝ)) '' Icc a b) := by
      rw [image_image]
      rfl
    _ = _ := by
      rw [hImage]
      rfl

private theorem panelNodeTime_read (i : Fin (d.length f)) (j : Fin k)
    (w : Fin (d.nodes.count (d.physicalKey ⟨f,(i,j)⟩)+1)) :
    d.panelNodeTime f i j w =
      (((finProdFinEquiv (i,j)).val : ℝ)+(d.nodes.localOuter ⟨f,(i,j)⟩ w).val) /
        ((d.length f*k : ℕ) : ℝ) := by
  unfold panelNodeTime
  have hr := ((d.C f).chord i j).phase_read (d.nodes.inner ⟨f,(i,j)⟩ w)
  rw [show ((d.C f).chord i j).phase (d.nodes.inner ⟨f,(i,j)⟩ w) =
    d.nodes.localOuter ⟨f,(i,j)⟩ w from d.nodes.phase_inner ⟨f,(i,j)⟩ w] at hr
  calc
    _ = ((i.val : ℝ)+(refinedUnitEdgeParameter j (d.nodes.localOuter ⟨f,(i,j)⟩ w)).val) /
        (d.length f : ℝ) :=
      congrArg (fun x : ℝ ↦ ((i.val : ℝ)+x)/(d.length f : ℝ)) hr.symm
    _ = _ := refinedUnitEdgeParameter_normalizedPhase i j _

private theorem panelNodeTime_window (i : Fin (d.length f)) (j : Fin k)
    (w : Fin (d.nodes.count (d.physicalKey ⟨f,(i,j)⟩)+1)) :
    d.panelNodeTime f i j w ∈ Icc
      (((finProdFinEquiv (i,j)).val : ℝ)/((d.length f*k : ℕ) : ℝ))
      ((((finProdFinEquiv (i,j)).val : ℝ)+1)/((d.length f*k : ℕ) : ℝ)) := by
  rw [d.panelNodeTime_read]
  constructor
  · exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (d.nodes.localOuter ⟨f,(i,j)⟩ w).property.1) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right
      (add_le_add_right (d.nodes.localOuter ⟨f,(i,j)⟩ w).property.2 _) (Nat.cast_nonneg _)

private theorem panelNodeTime_mono (i : Fin (d.length f)) (j : Fin k) :
    Monotone (d.panelNodeTime f i j) := by
  intro u v huv
  rw [d.panelNodeTime_read,d.panelNodeTime_read]
  have h : (d.nodes.localOuter ⟨f,(i,j)⟩ u).val ≤ (d.nodes.localOuter ⟨f,(i,j)⟩ v).val :=
    (d.nodes.localOuter_increasing ⟨f,(i,j)⟩).monotone huv
  exact div_le_div_of_nonneg_right (add_le_add_right h _) (Nat.cast_nonneg _)

private theorem panelNodeTime_unit (i : Fin (d.length f)) (j : Fin k)
    (w : Fin (d.nodes.count (d.physicalKey ⟨f,(i,j)⟩)+1)) :
    d.panelNodeTime f i j w ∈ Icc (0 : ℝ) 1 := by
  have hW := d.panelNodeTime_window f i j w
  have hPos : (0 : ℝ) < ((d.length f*k : ℕ) : ℝ) :=
    by exact_mod_cast Nat.zero_lt_of_lt (finProdFinEquiv (i,j)).isLt
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hPos.le).trans hW.1,
    hW.2.trans ((div_le_one hPos).mpr (by exact_mod_cast (finProdFinEquiv (i,j)).isLt))⟩

/-- Distinct final panels have disjoint parameter interiors. The two
coarse intervals are ordered before quotienting the periodic phase.
Inside one chord the same assertion follows from its sorted refinement. -/
public theorem panelTimes_ordered (u v : d.Panel f) (hne : u ≠ v) :
    d.panelNodeTime f u.1 u.2.1 u.2.2.succ ≤ d.panelNodeTime f v.1 v.2.1 v.2.2.castSucc ∨
      d.panelNodeTime f v.1 v.2.1 v.2.2.succ ≤ d.panelNodeTime f u.1 u.2.1 u.2.2.castSucc := by
  obtain ⟨i,j,r⟩ := u
  obtain ⟨i',j',r'⟩ := v
  by_cases hij : (i,j) = (i',j')
  · obtain ⟨hi,hj⟩ := Prod.mk.inj hij
    subst i'
    subst j'
    have hrr : r ≠ r' := fun h ↦ hne (by rw [h])
    obtain hr | hr := lt_or_gt_of_ne hrr
    · exact Or.inl (d.panelNodeTime_mono f i j (Nat.succ_le_of_lt hr))
    · exact Or.inr (d.panelNodeTime_mono f i j (Nat.succ_le_of_lt hr))
  · obtain hr | hr := lt_or_gt_of_ne (finProdFinEquiv.injective.ne hij)
    · exact Or.inl ((d.panelNodeTime_window f i j r.succ).2.trans
        ((div_le_div_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)).trans
          (d.panelNodeTime_window f i' j' r'.castSucc).1))
    · exact Or.inr ((d.panelNodeTime_window f i' j' r'.succ).2.trans
        ((div_le_div_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)).trans
          (d.panelNodeTime_window f i j r.castSucc).1))

/-- Two different refined material panels meet exactly along the fibers
at their common periodic endpoints. This includes the first and last
panel at the seam of the phase circle. -/
public theorem panelStrips_inter (u v : d.Panel f) (hne : u ≠ v) :
    let A := (d.C f).track.annulus
    let left (w : d.Panel f) := d.panelNodeTime f w.1 w.2.1 w.2.2.castSucc
    let right (w : d.Panel f) := d.panelNodeTime f w.1 w.2.1 w.2.2.succ
    materialAnnulusOver A (d.panelArc f u) ∩ materialAnnulusOver A (d.panelArc f v) =
      materialAnnulusOver A
        (({(left u : S¹),(right u : S¹)} : Set S¹) ∩ {(left v : S¹),(right v : S¹)}) := by
  intro A l r
  rw [d.panelArc_eq_periodInterval f u,d.panelArc_eq_periodInterval f v]
  exact materialAnnulusOver_orderedArcs_inter (d.C f).track.embedded.injective
    (d.panelNodeTime_unit f u.1 u.2.1 u.2.2.castSucc).1
    (d.panelNodeTime_unit f u.1 u.2.1 u.2.2.succ).2
    (d.panelNodeTime_unit f v.1 v.2.1 v.2.2.castSucc).1
    (d.panelNodeTime_unit f v.1 v.2.1 v.2.2.succ).2
    (d.panelNodeTime_mono f u.1 u.2.1 (Fin.castSucc_le_succ _))
    (d.panelNodeTime_mono f v.1 v.2.1 (Fin.castSucc_le_succ _))
    (d.panelTimes_ordered f u v hne)

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
