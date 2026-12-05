module

public import LeanGeometry.Ilmanen1995.EmbeddedPeriodicEdgeGraph
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Marking every phase seam before subdividing an actual periodic edge -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set

/-- For a trace with integer period, marking all integer phase vertices
ensures each closed refined parameter interval lies in one closed unit
phase. The marked condition is on physical material vertices. -/
public theorem exists_unitPhase_of_marked_periodic_edge {M : Type*} {N m : ℕ}
    (γ : ℝ → M) (hPer : Periodic γ (N : ℝ)) (hInj : InjOn γ (Ioc 0 (N : ℝ)))
    (p : Fin (m+1) → ℝ) (hP : StrictMono p) (hFirst : p 0 = 0)
    (hLast : p (Fin.last m) = N)
    (hMark : ∀ i : Fin N, γ (i.val : ℝ) ∈ range (γ ∘ p)) (d : Fin m) :
    ∃ i : Fin N, Icc (p d.castSucc) (p d.succ) ⊆ Icc (i.val : ℝ) ((i.val : ℝ)+1) := by
  let a := p d.castSucc
  let b := p d.succ
  have ha : 0 ≤ a := hFirst ▸ hP.monotone (Fin.zero_le d.castSucc)
  have hab : a < b := hP Fin.castSucc_lt_succ
  have hb : b ≤ (N : ℝ) := hLast ▸ hP.monotone (Fin.le_last d.succ)
  let i : Fin N := ⟨⌊a⌋₊,(Nat.floor_lt ha).mpr (hab.trans_le hb)⟩
  have hia : (i.val : ℝ) ≤ a := Nat.floor_le ha
  have hNext : b ≤ (i.val : ℝ) + 1 := by
    by_contra! h
    have hs₀ : a < (i.val : ℝ)+1 := Nat.lt_floor_add_one a
    have hs₁ : (i.val : ℝ)+1 < (N : ℝ) := h.trans_le hb
    let k : Fin N := ⟨i.val+1,by exact_mod_cast hs₁⟩
    have hk : (k.val : ℝ) = (i.val : ℝ)+1 := by simp [k]
    obtain ⟨j,hj⟩ := hMark k
    change γ (p j) = γ (k.val : ℝ) at hj
    have hK : (k.val : ℝ) ∈ Ioc 0 (N : ℝ) := by
      rw [hk]
      exact ⟨ha.trans_lt hs₀,hs₁.le⟩
    have hj₀ : 0 < p j := by
      by_contra! hjle
      have hge : 0 ≤ p j := hFirst ▸ hP.monotone (Fin.zero_le j)
      have hEq : p j = 0 := hjle.antisymm hge
      have hRep : γ (N : ℝ) = γ 0 := by simpa only [zero_add] using hPer 0
      have hN : (N : ℝ) ∈ Ioc 0 (N : ℝ) := ⟨hK.1.trans_le hK.2,le_rfl⟩
      exact hs₁.ne (hk.symm.trans ((hInj hN hK (hRep.trans (hEq ▸ hj))).symm))
    have hJ : p j ∈ Ioc 0 (N : ℝ) := ⟨hj₀,hLast ▸ hP.monotone (Fin.le_last j)⟩
    have he : p j = (i.val : ℝ)+1 := (hInj hJ hK hj).trans hk
    have hL : d.castSucc < j := hP.lt_iff_lt.mp (he.symm ▸ hs₀)
    have hR : j < d.succ := hP.lt_iff_lt.mp (he.symm ▸ h)
    have hl' : d.val < j.val := hL
    have hr' : j.val < d.val+1 := hR
    omega
  exact ⟨i,fun _ hx ↦ ⟨hia.trans hx.1,hx.2.trans hNext⟩⟩

/-- A closed normalized subedge read in a single phase has the exact
phase parameter obtained by subtracting that phase index. -/
public theorem periodic_edge_parameter_eq_closed_unitPhase {M : Type*} (γ : ℝ → M)
    {i : ℕ} {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ Icc (i : ℝ) ((i : ℝ)+1))
    (η : ℝ → M) (hη : ∀ t ∈ Icc (0 : ℝ) 1, γ ((i : ℝ)+t) = η t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    γ (lineMap a b t) = η (lineMap a b t-(i : ℝ)) := by
  have hx : lineMap a b t ∈ Icc (i : ℝ) ((i : ℝ)+1) := hI (by
    rw [← segment_eq_Icc hab]
    exact lineMap_mem_segment ℝ a b ht)
  have h := hη (lineMap a b t-(i : ℝ)) ⟨sub_nonneg.mpr hx.1,sub_le_iff_le_add'.mpr hx.2⟩
  rwa [add_sub_cancel] at h

end LeanGeometry.Ilmanen1995
