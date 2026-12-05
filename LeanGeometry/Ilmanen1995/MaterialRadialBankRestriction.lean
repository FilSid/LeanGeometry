module

public import LeanGeometry.Ilmanen1995.MaterialSlitBankBasisGerms
import Mathlib.Data.Finset.Sort

/-! # Actual radial banks after retaining a subset of the incision rays -/

namespace LeanGeometry.Ilmanen1995

open Metric Set

local notation "Phase" => AddCircle (1 : ℝ)

/-- Retain a finite subset of the incident rays that includes the chosen
origin ray of the angular coordinate. Sorting that subset produces a
genuine cyclic partition, with discarded rays in the new sectors. -/
public theorem exists_ordered_retained_slit_ray_phases {m : ℕ}
    {nodes : Fin (m+1) → ℝ} (hMon : StrictMono nodes)
    (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1)
    (s : Finset (Fin m)) (hzero : ∃ i ∈ s, i.val = 0) :
    ∃ (q : ℕ) (v : Fin (q+1) → ℝ), 0 < q ∧ StrictMono v ∧ v 0 = 0 ∧
      v (Fin.last q) = 1 ∧ slitNodalRayPhases v =
        {θ : Phase | ∃ i ∈ s, (nodes i.castSucc : Phase) = θ} := by
  obtain ⟨i₀,hi₀,hival⟩ := hzero
  let q := s.card
  have hq : 0 < q := Finset.card_pos.mpr ⟨i₀,hi₀⟩
  let b := s.orderIsoOfFin (k := q) rfl
  let w (i : Fin q) := nodes (b i).val.castSucc
  let v : Fin (q+1) → ℝ := @Fin.snoc q (fun _ ↦ ℝ) w 1
  have hLess (i : Fin q) : w i < 1 :=
    hEnd ▸ hMon (show (b i).val.castSucc < Fin.last m from (b i).val.isLt)
  have hW : StrictMono w := fun i j hij ↦ hMon (b.strictMono hij)
  have hV : StrictMono v := by
    intro i j hij
    induction j using Fin.lastCases with
    | cast j =>
        induction i using Fin.lastCases with
        | cast i => simpa only [v,Fin.snoc_castSucc] using hW hij
        | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | last =>
        induction i using Fin.lastCases with
        | cast i => simpa only [v,Fin.snoc_castSucc,Fin.snoc_last] using hLess i
        | last => exact (lt_irrefl _ hij).elim
  let j₀ : Fin q := ⟨0,hq⟩
  have hFirst : (b j₀).val = i₀ := by
    have hb : b j₀ ≤ (⟨i₀,hi₀⟩ : s) := by
      rw [← b.apply_symm_apply ⟨i₀,hi₀⟩]
      exact b.monotone (show j₀ ≤ b.symm ⟨i₀,hi₀⟩ from Nat.zero_le _)
    apply Fin.ext
    exact le_antisymm ((show (b j₀).val.val ≤ i₀.val from hb)) (hival ▸ Nat.zero_le _)
  refine ⟨q,v,hq,hV,?_,Fin.snoc_last _ _,?_⟩
  · change v j₀.castSucc = 0
    simp only [v,Fin.snoc_castSucc,w,hFirst]
    exact (show i₀.castSucc = 0 from Fin.ext hival) ▸ hStart
  · ext θ
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨(b i).val,(b i).property,by simpa only [v,Fin.snoc_castSucc,w] using hi⟩
    · rintro ⟨i,hi,he⟩
      refine ⟨b.symm ⟨i,hi⟩,?_⟩
      simpa only [v,Fin.snoc_castSucc,w,b.apply_symm_apply] using he

/-- A chart of the actual coarse face obtained by removing just the
retained rays gives the centered coarse bank family. The chart and its
physical center are kept fixed. -/
public theorem exists_centered_banks_of_retained_radial_slit_phases
    {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} {x : M} {m : ℕ}
    (e : OpenPartialHomeomorph ℂ M) (base : Circle) {r : ℝ} (hr : 0 < r)
    (hSource : closedBall (0 : ℂ) r ⊆ e.source) (hCenter : e 0 = x)
    (nodes : Fin (m+1) → ℝ) (hMon : StrictMono nodes) (hStart : nodes 0 = 0)
    (hEnd : nodes (Fin.last m) = 1) (s : Finset (Fin m)) (hzero : ∃ i ∈ s, i.val = 0)
    (hWindow : (e '' ball (0 : ℂ) r) ∩ A = e '' (ball (0 : ℂ) r \
      slitRadialRays base r {θ : Phase | ∃ i ∈ s, (nodes i.castSucc : Phase) = θ})) :
    ∃ q : ℕ, 0 < q ∧ Nonempty (MaterialCenteredBankFamily A x (Fin q)) := by
  obtain ⟨q,v,hq,hV,h₀,h₁,hPhases⟩ := exists_ordered_retained_slit_ray_phases hMon hStart hEnd s hzero
  have hCover : (⋃ i : Fin q, e '' slitOpenRadialSector base r (v i.castSucc) (v i.succ)) =
      (e '' ball (0 : ℂ) r) ∩ A := by
    rw [hWindow,← hPhases,← iUnion_slitOpenRadialSector_eq_ball_sdiff hq v hV h₀ h₁ base hr,image_iUnion]
  let basis : MaterialSlitRadialBankBasis A x q := ⟨e,r,hr,hSource,hCenter,hq,base,v,hV,h₀,h₁,hCover⟩
  exact ⟨q,hq,⟨basis.centeredFamily⟩⟩

end LeanGeometry.Ilmanen1995
