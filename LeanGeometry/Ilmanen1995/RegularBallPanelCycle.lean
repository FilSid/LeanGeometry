module

public import LeanGeometry.Ilmanen1995.RegularBallPanelIncidences
public import LeanGeometry.Ilmanen1995.RefinedCyclicSuccessor
import all LeanGeometry.Ilmanen1995.RegularBallPanelIncidences
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The actual successive material panels of a regular cut face -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open Set Function
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

local notation "Coarse" => (Fin (d.length f) × Fin k)
local notation "N" => (d.length f * k)

private def coarsePanelNext : Equiv.Perm Coarse :=
  (finProdFinEquiv : Coarse ≃ Fin N).symm.permCongr (finRotate N)

private def childCount (ij : Coarse) : ℕ :=
  d.nodes.count (d.physicalKey ⟨f,ij⟩)

private def panelSigma : (Σ ij : Coarse, Fin (d.childCount f ij)) ≃ d.Panel f :=
  { toFun := fun x ↦ ⟨x.1.1,x.1.2,x.2⟩
    invFun := fun x ↦ ⟨(x.1,x.2.1),x.2.2⟩
    left_inv := by rintro ⟨⟨i,j⟩,t⟩; rfl
    right_inv := by rintro ⟨i,j,t⟩; rfl }

/-- Advance one child of the actual common marked subdivision,
crossing to the next original uniform chord only after its last child. -/
public def panelNext : Equiv.Perm (d.Panel f) :=
  (panelSigma d f).permCongr (refinedChordSuccessor (coarsePanelNext d f) (childCount d f)
    (fun ij ↦ d.nodes.pos (d.physicalKey ⟨f,ij⟩)))

/-- The initial visit phase of this material panel. -/
@[expose] public noncomputable def panelStart (u : d.Panel f) : S¹ :=
  (d.panelNodeTime f u.1 u.2.1 u.2.2.castSucc : ℝ)

/-- The terminal visit phase of this material panel. -/
@[expose] public noncomputable def panelFinish (u : d.Panel f) : S¹ :=
  (d.panelNodeTime f u.1 u.2.1 u.2.2.succ : ℝ)

private theorem finRotate_val_step {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · subst i
      simp
    · have hn := Fin.val_lt_last h
      rw [ite_eq_right h,ite_eq_left (by omega)]

private theorem coarsePanelNext_rank (ij : Coarse) :
    finProdFinEquiv (d.coarsePanelNext f ij) = finRotate N (finProdFinEquiv ij) := by
  let e : Coarse ≃ Fin N := finProdFinEquiv
  change e (e.symm (finRotate N (e ij))) = finRotate N (e ij)
  exact e.apply_symm_apply _

/-- The terminal phase of every panel is the initial phase of its true
successor. At the period seam the final real time is one and the initial
real time is zero, and these are the same circle phase. -/
public theorem panelFinish_eq_start_next (u : d.Panel f) :
    d.panelFinish f u = d.panelStart f (d.panelNext f u) := by
  obtain ⟨i,j,t⟩ := u
  let ij : Coarse := (i,j)
  have hn : 0 < N := Nat.mul_pos (d.positive f) (by have := d.fineness; omega)
  have hnR : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast hn
  have hNext : d.panelNext f ⟨i,j,t⟩ =
      d.panelSigma f (refinedChordSuccessor (d.coarsePanelNext f) (d.childCount f)
        (fun ij ↦ d.nodes.pos (d.physicalKey ⟨f,ij⟩)) ⟨ij,t⟩) := rfl
  let t' : Fin (d.childCount f ij) := t
  have hStep := refinedChordSuccessor_apply (d.coarsePanelNext f) (d.childCount f)
    (fun ij ↦ d.nodes.pos (d.physicalKey ⟨f,ij⟩)) ij t'
  by_cases ht : t'.val+1 < d.childCount f ij
  · rw [dite_eq_left ht] at hStep
    have hEq := hNext.trans (congrArg (d.panelSigma f) hStep)
    rw [hEq]
    change ((d.panelNodeTime f i j t.succ : ℝ) : S¹) =
      ((d.panelNodeTime f i j (Fin.castSucc ⟨t.val+1,ht⟩) : ℝ) : S¹)
    congr 2
  · rw [dite_eq_right ht] at hStep
    have hEq := hNext.trans (congrArg (d.panelSigma f) hStep)
    rw [hEq]
    let ij'  := d.coarsePanelNext f ij
    have htLast : t.succ = Fin.last (d.nodes.count (d.physicalKey ⟨f,(i,j)⟩)) := by
      apply Fin.ext
      change t.val+1 = d.nodes.count (d.physicalKey ⟨f,(i,j)⟩)
      change ¬ t.val+1 < d.nodes.count (d.physicalKey ⟨f,(i,j)⟩) at ht
      have hh := t.isLt
      omega
    change ((d.panelNodeTime f i j t.succ : ℝ) : S¹) =
      ((d.panelNodeTime f ij'.1 ij'.2 0 : ℝ) : S¹)
    rw [htLast,d.panelNodeTime_read,d.panelNodeTime_read]
    rw [(d.nodes.localOuter_endpoints ⟨f,ij⟩).2,(d.nodes.localOuter_endpoints ⟨f,ij'⟩).1]
    change (((((finProdFinEquiv ij).val : ℝ)+1)/((N : ℕ) : ℝ)) : S¹) =
      (((((finProdFinEquiv ij').val : ℝ)+0)/((N : ℕ) : ℝ)) : S¹)
    rw [add_zero,show finProdFinEquiv ij' = finRotate N (finProdFinEquiv ij) from
      d.coarsePanelNext_rank f ij,finRotate_val_step]
    by_cases hi : (finProdFinEquiv ij).val+1 < N
    · rw [ite_eq_left hi,Nat.cast_add,Nat.cast_one]
    · rw [ite_eq_right hi]
      have hi' : (finProdFinEquiv ij).val+1 = N := le_antisymm
        (Nat.succ_le_of_lt (finProdFinEquiv ij).isLt) (le_of_not_gt hi)
      have he : (((finProdFinEquiv ij).val : ℝ)+1) = ((N : ℕ) : ℝ) := by exact_mod_cast hi'
      rw [he,div_self hnR.ne',Nat.cast_zero,zero_div,AddCircle.coe_period,AddCircle.coe_zero]

private theorem panelNodeTime_strictMono (i : Fin (d.length f)) (j : Fin k) :
    StrictMono (d.panelNodeTime f i j) := by
  intro u v huv
  have hn : (0 : ℝ) < ((d.length f*k : ℕ) : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (finProdFinEquiv (i,j)).isLt
  rw [d.panelNodeTime_read,d.panelNodeTime_read]
  have h : (d.nodes.localOuter ⟨f,(i,j)⟩ u).val < (d.nodes.localOuter ⟨f,(i,j)⟩ v).val :=
    d.nodes.localOuter_increasing ⟨f,(i,j)⟩ huv
  exact div_lt_div_of_pos_right (add_lt_add_right h _) hn

private theorem panel_left_lt_right (u : d.Panel f) :
    d.panelNodeTime f u.1 u.2.1 u.2.2.castSucc <
      d.panelNodeTime f u.1 u.2.1 u.2.2.succ :=
  d.panelNodeTime_strictMono f u.1 u.2.1 Fin.castSucc_lt_succ

/-- Each panel has its own initial material visit, even when two
different visits project to the same point of the original surface. -/
public theorem panelStart_injective : Injective (d.panelStart f) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hIco (u : d.Panel f) : d.panelNodeTime f u.1 u.2.1 u.2.2.castSucc ∈ Ico (0 : ℝ) (0+1) :=
    ⟨(d.panelNodeTime_unit f u.1 u.2.1 u.2.2.castSucc).1,by
      rw [zero_add]
      exact (d.panel_left_lt_right f u).trans_le (d.panelNodeTime_unit f u.1 u.2.1 u.2.2.succ).2⟩
  intro u v he
  by_contra hn
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (hIco u) (hIco v)).mp he
  obtain h | h := d.panelTimes_ordered f u v hn
  · exact (d.panel_left_lt_right f u).not_ge (h.trans_eq heq.symm)
  · exact (d.panel_left_lt_right f v).not_ge (h.trans_eq heq)

/-- The terminal material visit determines the next panel uniquely. -/
public theorem panelFinish_eq_start_iff (u v : d.Panel f) :
    d.panelFinish f u = d.panelStart f v ↔ d.panelNext f u = v := by
  rw [d.panelFinish_eq_start_next f u]
  exact (d.panelStart_injective f).eq_iff

private theorem finRotate_noShort {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n i ≠ i ∧ finRotate n (finRotate n i) ≠ i := by
  have h₁ := finRotate_val_step i
  have h₂ := finRotate_val_step (finRotate n i)
  constructor
  · intro he
    have hv := congrArg Fin.val he
    split at h₁ <;> omega
  · intro he
    have hv := congrArg Fin.val he
    split at h₁ <;> split at h₂ <;> omega

/-- The actual polygon has at least three coarse sides, so the
synchronized panels have neither fixed points nor two-cycles. -/
public theorem panelNext_noShortCycle (u : d.Panel f) :
    d.panelNext f u ≠ u ∧ d.panelNext f (d.panelNext f u) ≠ u := by
  have hN : 3 ≤ N := by
    have hSize := (d.C f).track.size
    omega
  have hNo (ij : Coarse) : d.coarsePanelNext f ij ≠ ij ∧
      d.coarsePanelNext f (d.coarsePanelNext f ij) ≠ ij := by
    have hi := finRotate_noShort hN (finProdFinEquiv ij)
    refine ⟨fun e ↦ hi.1 ?_,fun e ↦ hi.2 ?_⟩
    · simpa only [d.coarsePanelNext_rank f] using congrArg finProdFinEquiv e
    · simpa only [d.coarsePanelNext_rank f] using congrArg finProdFinEquiv e
  let w := (d.panelSigma f).symm u
  have hw := refinedChordSuccessor_no_short_cycle (d.coarsePanelNext f) (d.childCount f)
    (fun ij ↦ d.nodes.pos (d.physicalKey ⟨f,ij⟩)) hNo w
  refine ⟨fun e ↦ hw.1 ?_,fun e ↦ hw.2 ?_⟩
  · simpa [panelNext,w] using congrArg (d.panelSigma f).symm e
  · simpa [panelNext,w] using congrArg (d.panelSigma f).symm e

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
