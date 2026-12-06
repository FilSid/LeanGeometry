module

public import LeanGeometry.Ilmanen1995.MaterialPanelTriangleLift
public import LeanGeometry.Ilmanen1995.ActualPolygonChordTracks
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The material lift over a true subchord of the common polygon -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology Schoenflies
open scoped ContDiff unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ
local notation "Q" => Schoenflies.Plane
local notation "J" => Icc (0 : ℝ) 1

private theorem continuous_materialVisitPhase {n : ℕ} (i : Fin n) :
    Continuous (materialVisitPhase i) :=
  (AddCircle.continuous_mk' _).comp ((continuous_const.add continuous_id).div_const _)

private theorem materialVisitPhase_injOn_short {n : ℕ} (i : Fin n) {l r : ℝ}
    (hWidth : r-l < 1) : InjOn (materialVisitPhase i) (Icc l r) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let L := ((i.val : ℝ)+l)/(n : ℝ)
  have hBounds (x : ℝ) (hx : x ∈ Icc l r) :
      ((i.val : ℝ)+x)/(n : ℝ) ∈ Ico L (L+1) := by
    refine ⟨div_le_div_of_nonneg_right (add_le_add_right hx.1 _) hnR.le,?_⟩
    calc
      ((i.val : ℝ)+x)/(n : ℝ) < ((i.val : ℝ)+l+(n : ℝ))/(n : ℝ) :=
        (div_lt_div_iff_of_pos_right hnR).mpr (by linarith [hx.2])
      _ = L+1 := by rw [add_div,div_self hnR.ne']
  intro x hx y hy h
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hBounds x hx) (hBounds y hy)).mp h
  have he' := (div_left_inj₀ hnR.ne').mp he
  exact add_left_cancel he'

/-- One core-refined subchord of the actual phase polygon has a material
panel with the exact strip of its original visit. The native chord height
and the native annulus height are identified by the same signed chart. -/
public theorem PiecewiseCollarPolygon.exists_materialSubchord_panelHomeomorph
    {X : Type*} [TopologicalSpace X] [T2Space X] {n m k : ℕ}
    {a η δ R h : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hk : 2 ≤ k)
    {e : OpenPartialHomeomorph Q (S¹ × ℝ)}
    (mesh : PiecewiseCollarPolygon e R h m)
    (hTarget : e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a)
    (A : S¹ × I → X) (hA : IsClosedEmbedding A) (p : X → Q)
    (hAPos : ∀ (v : S¹) (u : I), 0 < u →
      p (A (v,u)) = e.symm (v,a-u.val*(a-mesh.height v)))
    (i : Fin n) (j : Fin k) {q D : ℝ → ℝ}
    (hReg : ∀ t ∈ J, ContDiffAt ℝ 2 q t ∧ ContDiffAt ℝ 2 D t ∧ 0 < deriv q t)
    (hVals : ∀ t ∈ J, q t ∈ Icc ((j.val : ℝ)/(k : ℝ)) (((j.val : ℝ)+1)/(k : ℝ)) ∧
      0 < D t ∧ D t < min δ η ∧ D t = η*(a-mesh.height (materialVisitPhase i (q t))))
    (P : Plane → ℂ)
    (hP : ContinuousOn P (Ioo (-δ) (1+δ) ×ˢ Ioo (-δ) δ))
    (hZero : ∀ x ∈ J, p (A (materialVisitPhase i x,0)) =
      complexToSchoenfliesPlane (P (x,0)))
    (hForward : ∀ x ∈ J, ∀ s : ℝ, (materialVisitPhase i x,a-s/η) ∈ e.target →
      complexToSchoenfliesPlane (P (x,s)) = e.symm (materialVisitPhase i x,a-s/η))
    {u₀ u₁ : ℝ} (h₀ : u₀ ∈ J) (h₁ : u₁ ∈ J) (hOrder : u₀ ≤ u₁) :
    let Z : Set Plane := {z | ∃ t ∈ Icc u₀ u₁, z.1 = q t ∧ z.2 ∈ Icc 0 (D t)}
    InjOn P Z →
    ∃ H : ↥(P '' Z) ≃ₜ ↥(materialAnnulusOver A (materialVisitPhase i '' Icc (q u₀) (q u₁))),
      (∀ z, p (H z).val = complexToSchoenfliesPlane z.val) ∧
      ∀ (z : ↥(P '' Z)) t, t ∈ Icc u₀ u₁ → ∀ u : I,
        z.val = P (q t,u.val*D t) ↔ (H z).val = A (materialVisitPhase i (q t),u) := by
  intro Z hI
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < (k : ℝ) := by linarith
  let l := (j.val : ℝ)/(k : ℝ)
  let r := ((j.val : ℝ)+1)/(k : ℝ)
  have hJ : Icc l r ⊆ J := by
    have hl : 0 ≤ l := div_nonneg (Nat.cast_nonneg _) hkPos.le
    have hr : r ≤ 1 := (div_le_one₀ hkPos).mpr (by exact_mod_cast j.isLt)
    exact Icc_subset_Icc hl hr
  have hWidth : r-l < 1 := by
    change ((j.val : ℝ)+1)/(k : ℝ)-(j.val : ℝ)/(k : ℝ) < 1
    rw [← sub_div,add_sub_cancel_left]
    exact (div_lt_one hkPos).mpr (by linarith)
  have hU : Icc u₀ u₁ ⊆ J := Icc_subset_Icc h₀.1 h₁.2
  have hDom : Icc (q u₀) (q u₁) ⊆ Icc l r :=
    Icc_subset_Icc (hVals _ h₀).1.1 (hVals _ h₁).1.2
  have hq : ContinuousOn q (Icc u₀ u₁) :=
    fun t ht ↦ (hReg t (hU ht)).1.continuousAt.continuousWithinAt
  have hD : ContinuousOn D (Icc u₀ u₁) :=
    fun t ht ↦ (hReg t (hU ht)).2.1.continuousAt.continuousWithinAt
  have hMono : StrictMonoOn q (Icc u₀ u₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hq
      (fun t ht ↦ (hReg t (hU (interior_subset ht))).2.2)
  refine exists_materialPanel_projectionHomeomorph_of_signed_depth A hA p e hη hTarget
    mesh.height hAPos (materialVisitPhase i) (continuous_materialVisitPhase i)
    ((materialVisitPhase_injOn_short i hWidth).mono hDom) hOrder hq hD hMono rfl rfl
    (fun t ht ↦ ⟨(hVals _ (hU ht)).2.1,
      (hVals _ (hU ht)).2.2.1.trans_le (min_le_right ..),(hVals _ (hU ht)).2.2.2⟩)
    P hP (fun x hx ↦ hZero x (hJ (hDom hx)))
    (fun x hx ↦ hForward x (hJ (hDom hx))) ?_ hI
  rintro ⟨x,s⟩ ⟨t,ht,he,hs⟩
  change x = q t at he
  have hx : x ∈ J := he.symm ▸ hJ (hVals _ (hU ht)).1
  have hsδ := (hVals _ (hU ht)).2.2.1.trans_le (min_le_left ..)
  exact ⟨⟨(neg_neg_of_pos hδ).trans_le hx.1,hx.2.trans_lt (lt_add_of_pos_right _ hδ)⟩,
    ⟨(neg_neg_of_pos hδ).trans_le hs.1,hs.2.trans_lt hsδ⟩⟩

end LeanGeometry.Ilmanen1995
