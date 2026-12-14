module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Data.Rat.Encodable
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith

/-! # Simultaneous sequential limits for monotone time observables -/

public section

open Filter Function Set
open scoped Topology NNReal

namespace LeanGeometry.Ilmanen1995

private theorem exists_tendsto_subseq_real_of_mem_Icc
    {ι : Type*} [Countable ι] (f : ℕ → ι → ℝ) (a b : ι → ℝ)
    (h : ∀ n i, f n i ∈ Icc (a i) (b i)) :
    ∃ (g : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, Tendsto (fun n ↦ f (φ n) i) atTop (𝓝 (g i)) := by
  have hC : IsCompact {u : ι → ℝ | ∀ i, u i ∈ Icc (a i) (b i)} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  obtain ⟨g, -, φ, hφ, hg⟩ := hC.tendsto_subseq (x := f) h
  exact ⟨g, φ, hφ, tendsto_pi_nhds.mp hg⟩

/-- Helly's selection principle for countably many monotone real-valued time
observables, with uniform bounds at each fixed time. The same subsequence
converges at every real time, including the possible discontinuity times of
the limiting observables. -/
theorem exists_tendsto_subseq_monotone_observables
    {ι : Type*} [Countable ι] (f : ℕ → ι → ℝ → ℝ)
    (hmono : ∀ n i, Monotone (f n i)) (C : ι → ℝ → ℝ≥0)
    (hbound : ∀ n i t, |f n i t| ≤ C i t) :
    ∃ (g : ι → ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Monotone (g i)) ∧
      ∀ i t, Tendsto (fun n ↦ f (φ n) i t) atTop (𝓝 (g i t)) := by
  classical
  obtain ⟨q, φ, hφ, hq⟩ := exists_tendsto_subseq_real_of_mem_Icc
    (fun n (i : ι × ℚ) ↦ f n i.1 i.2) (fun i ↦ -(C i.1 i.2 : ℝ)) (fun i ↦ C i.1 i.2)
    (fun n i ↦ abs_le.mp (hbound n i.1 i.2))
  let seq (i : ι) (t : ℝ) (n : ℕ) := f (φ n) i t
  let low (i : ι) (t : ℝ) := liminf (seq i t) atTop
  let high (i : ι) (t : ℝ) := limsup (seq i t) atTop
  have hAbove (i : ι) (t : ℝ) : atTop.IsBoundedUnder (· ≤ ·) (seq i t) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ (abs_le.mp (hbound (φ n) i t)).2)
  have hBelow (i : ι) (t : ℝ) : atTop.IsBoundedUnder (· ≥ ·) (seq i t) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦ (abs_le.mp (hbound (φ n) i t)).1)
  have hSep (i : ι) {a b : ℝ} (hab : a < b) : high i a ≤ low i b := by
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    have hrat : Tendsto (seq i (r : ℝ)) atTop (𝓝 (q (i, r))) := hq (i, r)
    calc
      high i a ≤ high i r :=
        limsup_le_limsup (Eventually.of_forall fun n ↦ hmono (φ n) i har.le)
          (hBelow i a).isCoboundedUnder_flip (hAbove i r)
      _ = low i r := hrat.limsup_eq.trans hrat.liminf_eq.symm
      _ ≤ low i b :=
        liminf_le_liminf (Eventually.of_forall fun n ↦ hmono (φ n) i hrb.le)
          (hBelow i r) (hAbove i b).isCoboundedUnder_flip
  let Bad (i : ι) := {t : ℝ | low i t < high i t}
  have hBad (i : ι) : (Bad i).Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen
      (s := fun t ↦ Ioo (low i t) (high i t)) ?_
      (fun _ _ ↦ isOpen_Ioo) (fun _ h ↦ nonempty_Ioo.mpr h)
    intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hab with h | h
    · exact lt_asymm hz₁.2 ((hSep i h).trans_lt hz₂.1)
    · exact lt_asymm hz₂.2 ((hSep i h).trans_lt hz₁.1)
  let (i : ι) : Countable (Bad i) := hBad i
  obtain ⟨v, ψ, hψ, hv⟩ := exists_tendsto_subseq_real_of_mem_Icc
    (fun n (x : Σ i, Bad i) ↦ seq x.1 x.2 n)
    (fun (x : Σ i, Bad i) ↦ -(C x.1 x.2 : ℝ))
    (fun (x : Σ i, Bad i) ↦ C x.1 x.2)
    (fun n x ↦ abs_le.mp (hbound (φ n) x.1 x.2))
  have hconv (i : ι) (t : ℝ) :
      ∃ v : ℝ, Tendsto (fun n ↦ f ((φ ∘ ψ) n) i t) atTop (𝓝 v) := by
    by_cases ht : t ∈ Bad i
    · exact ⟨v ⟨i, t, ht⟩, hv ⟨i, t, ht⟩⟩
    · have hneq : ¬low i t < high i t := ht
      have heq : high i t = low i t :=
        le_antisymm (le_of_not_gt hneq) (liminf_le_limsup (hAbove i t) (hBelow i t))
      have hlim : Tendsto (seq i t) atTop (𝓝 (low i t)) :=
        tendsto_of_liminf_eq_limsup rfl heq (hAbove i t) (hBelow i t)
      exact ⟨low i t, hlim.comp hψ.tendsto_atTop⟩
  choose g hg using hconv
  refine ⟨g, φ ∘ ψ, hφ.comp hψ, ?_, hg⟩
  intro i a b hab
  exact le_of_tendsto_of_tendsto (hg i a) (hg i b)
    (Eventually.of_forall fun n ↦ hmono ((φ ∘ ψ) n) i hab)


/-- A uniform one-sided slope bound suffices for simultaneous pointwise
subsequential convergence of countably many time observables. This is the
scalar extraction step for observables after a local Brakke upper-variation
estimate. The limit satisfies the same upper slope bound. -/
theorem exists_tendsto_subseq_observables_of_upper_slope
    {ι : Type*} [Countable ι] (f : ℕ → ι → ℝ → ℝ) (L : ι → ℝ)
    (hSlope : ∀ n i (a b : ℝ), a ≤ b → f n i b - f n i a ≤ L i * (b - a))
    (C : ι → ℝ → ℝ≥0) (hbound : ∀ n i t, |f n i t| ≤ C i t) :
    ∃ (g : ι → ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i (a b : ℝ), a ≤ b → g i b - g i a ≤ L i * (b - a)) ∧
      ∀ i t, Tendsto (fun n ↦ f (φ n) i t) atTop (𝓝 (g i t)) := by
  let A (n : ℕ) (i : ι) (t : ℝ) := L i * t - f n i t
  have hA (n : ℕ) (i : ι) : Monotone (A n i) := by
    intro a b hab
    have h := hSlope n i a b hab
    rw [mul_sub] at h
    dsimp [A]
    linarith
  let B (i : ι) (t : ℝ) : ℝ≥0 := ⟨|L i * t| + C i t, add_nonneg (abs_nonneg _) (C i t).property⟩
  have hB (n : ℕ) (i : ι) (t : ℝ) : |A n i t| ≤ B i t :=
    (abs_sub _ _).trans (add_le_add le_rfl (hbound n i t))
  obtain ⟨G, φ, hφ, hG, h⟩ := exists_tendsto_subseq_monotone_observables A hA B hB
  refine ⟨fun i t ↦ L i * t - G i t, φ, hφ, ?_, ?_⟩
  · intro i a b hab
    have h := hG i hab
    rw [mul_sub]
    linarith
  · intro i t
    have hlim := (tendsto_const_nhds (x := L i * t)).sub (h i t)
    simpa only [A, sub_sub_cancel] using hlim

end LeanGeometry.Ilmanen1995
