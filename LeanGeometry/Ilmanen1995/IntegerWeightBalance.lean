module

public import LeanGeometry.Ilmanen1995.ComponentDensityLower
import Mathlib.Tactic.Linarith

/-! # A gap of less than one in total upper density forces unit weights -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ComponentWeights

private theorem weights {ι : Type*} {l : Filter ι} [l.NeBot]
    {m n k : ℕ} {f : ι → Fin m → ℝ} {w : Fin m → ℝ} {δ : ℝ}
    (hs : Tendsto (fun t ↦ ∑ j, f t j) l (𝓝 (n:ℝ)))
    (hw : ∑ j, w j = (k:ℝ))
    (hl : ∀ j, ∀ u < w j, ∀ᶠ t in l, u < f t j)
    (hu : ∀ᶠ t in l, ∀ j, f t j ≤ w j + δ)
    (hδ : (m:ℝ)*δ < 1) :
    n = k ∧ ∀ j, Tendsto (fun t ↦ f t j) l (𝓝 (w j)) := by
  let g := fun t j ↦ min (f t j) (w j)
  have hg (j) : Tendsto (fun t ↦ g t j) l (𝓝 (w j)) := by
    refine tendsto_order.mpr ⟨fun u h ↦ ?_,fun v h ↦ ?_⟩
    · filter_upwards [hl j u h] with t ht
      exact lt_min ht h
    exact .of_forall fun _ ↦ (min_le_right ..).trans_lt h
  have htot : Tendsto (fun t ↦ ∑ j, g t j) l (𝓝 (k:ℝ)) := by
    rw [← hw]
    exact tendsto_finsetSum _ fun j _ ↦ hg j
  have hkn : (k:ℝ) ≤ n := le_of_tendsto_of_tendsto htot hs
    (.of_forall fun _ ↦ Finset.sum_le_sum (fun j _ ↦ min_le_left _ _))
  have hnk : (n:ℝ) ≤ (k:ℝ) + m*δ := by
    apply le_of_tendsto hs
    filter_upwards [hu] with t ht
    simpa only [Finset.sum_add_distrib,hw,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ ht j)
  have he : n = k := by
    have h₁ : k ≤ n := by exact_mod_cast hkn
    have h₂ : n < k+1 := by exact_mod_cast (show (n:ℝ) < k+1 by linarith)
    omega
  refine ⟨he,fun j ↦ ?_⟩
  have hh : Tendsto (fun t ↦ ∑ j, (f t j - g t j)) l (𝓝 0) := by
    simpa only [Finset.sum_sub_distrib,he,sub_self] using hs.sub htot
  have hsub : Tendsto (fun t ↦ f t j - g t j) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ ↦ sub_nonneg.mpr (min_le_left ..)) (fun t ↦ ?_)
    exact Finset.single_le_sum (f := fun i ↦ f t i - g t i)
      (fun _ _ ↦ sub_nonneg.mpr (min_le_left ..)) (Finset.mem_univ j)
  simpa only [sub_add_cancel,zero_add] using hsub.add (hg j)

private theorem count {ι : Type*} {l : Filter ι} [l.NeBot]
    {m n : ℕ} {f : ι → Fin m → ℝ} {δ : ℝ} (P : Fin m → Prop)
    (hs : Tendsto (fun t ↦ ∑ j, f t j) l (𝓝 (n:ℝ)))
    (hl : ∀ j, P j → ∀ u < 1, ∀ᶠ t in l, u < f t j)
    (hu : ∀ j, P j → ∀ᶠ t in l, f t j ≤ 1 + δ)
    (hz : ∀ j, ¬P j → ∀ᶠ t in l, f t j = 0)
    (hd : 0 ≤ δ) (hδ : (m:ℝ)*δ < 1) :
    n = Nat.card { j // P j } ∧ ∀ j, P j → Tendsto (fun t ↦ f t j) l (𝓝 1) := by
  classical
  let w := fun j ↦ if P j then (1:ℝ) else 0
  have hw : ∑ j, w j = (Nat.card { j // P j } : ℝ) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact Finset.sum_boole P _
  have hlow (j) : ∀ u < w j, ∀ᶠ t in l, u < f t j := by
    by_cases h : P j
    · simpa only [w,ite_eq_left h] using hl j h
    intro u he
    filter_upwards [hz j h] with t ht
    simpa only [ht,w,ite_eq_right h] using he
  have hhigh : ∀ᶠ t in l, ∀ j, f t j ≤ w j + δ := by
    apply eventually_all.mpr
    intro j
    by_cases h : P j
    · simpa only [w,ite_eq_left h] using hu j h
    filter_upwards [hz j h] with t ht
    simpa only [ht,w,ite_eq_right h,zero_add]
  obtain ⟨he,hg⟩ := weights hs hw hlow hhigh hδ
  exact ⟨he,fun j hj ↦ by simpa only [w,ite_eq_left hj] using hg j⟩

end ComponentWeights

end LeanGeometry.Ilmanen1995
