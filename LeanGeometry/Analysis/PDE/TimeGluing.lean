module

public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extending solutions through time by freezing the coefficients

For the linear equation of KAWA §3.3, the diagonal operators freeze all
coefficients at one time. Openness of invertibility gives local solvability
of short slices. A causal correction keeps the equation valid on the
previous time interval. Connectedness then gives one solution on the whole
closed cylinder, without a choice of mesh or a common inverse bound.
-/

public section
namespace LeanGeometry
open Set Filter
open scoped Topology

variable {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "J" => (Icc (0 : ℝ) 1)
local notation "t₀" => (⟨0, by simp⟩ : ↥J)
local notation "t₁" => (⟨1, by simp⟩ : ↥J)

private theorem all_times_of_slice_extension (T : ↥J × ↥J → E →L[ℝ] F)
    (hT : Continuous T) (hd : ∀ a, Function.Bijective (T (a,a)))
    (s : Set ↥J) (hz : t₀ ∈ s)
    (he : ∀ a b, Function.Surjective (T (a,b)) → a ∈ s → b ∈ s) :
    s = univ := by
  have h (a : ↥J) : (T (a,a)).IsInvertible := by
    exact ⟨ContinuousLinearEquiv.ofBijective (T (a,a))
      (LinearMap.ker_eq_bot.mpr (hd a).1) (LinearMap.range_eq_top.mpr (hd a).2), rfl⟩
  refine IsClopen.eq_univ ⟨isOpen_compl_iff.mp ?_, ?_⟩ ⟨t₀,hz⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro b hb
    have ht : Tendsto (fun a ↦ T (a,b)) (𝓝 b) (𝓝 (T (b,b))) :=
      (hT.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto
    exact (ht.eventually (h b).eventually_nhds).mono fun a ha ha' ↦
      hb (he a b ha.bijective.2 ha')
  · apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have ht : Tendsto (fun b ↦ T (a,b)) (𝓝 a) (𝓝 (T (a,a))) :=
      (hT.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto
    exact (ht.eventually (h a).eventually_nhds).mono fun b hb ↦ he a b hb.bijective.2 ha

/-- Suppose that the operator on each time slice agrees with the full
operator there and that corrections with zero data up to its left end
do not alter the full equation through that end. For an operator-norm
continuous family, bijectivity on the diagonal gives surjectivity for
the full time interval. -/
theorem surjective_of_time_slices
    (τ : P → ℝ) (hτ : ∀ p, τ p ∈ J)
    (f : P → F →ₗ[ℝ] ℝ) (hf : ∀ y : F, (∀ p, f p y = 0) → y = 0)
    (T : ↥J × ↥J → E →L[ℝ] F) (hT : Continuous T)
    (hd : ∀ a, Function.Bijective (T (a,a)))
    (he : ∀ a b : ↥J, ∀ u p, a.val ≤ τ p → τ p ≤ b.val →
      f p (T (a,b) u) = f p (T (t₀,t₁) u))
    (hc : ∀ a b : ↥J, ∀ u, (∀ p, τ p ≤ a.val → f p (T (a,b) u) = 0) →
      ∀ p, τ p ≤ a.val → f p (T (t₀,t₁) u) = 0) :
    Function.Surjective (T (t₀,t₁)) := by
  intro y
  let A := T (t₀,t₁)
  let s : Set ↥J := {a | ∃ u, ∀ p, τ p ≤ a.val → f p (A u) = f p y}
  have hz : t₀ ∈ s := by
    obtain ⟨u,hu⟩ := (hd t₀).2 y
    exact ⟨u,fun p hp ↦ (he t₀ t₀ u p (hτ p).1 hp).symm.trans (congrArg (f p) hu)⟩
  have hstep (a b : ↥J) (hs : Function.Surjective (T (a,b))) (ha : a ∈ s) : b ∈ s := by
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hs (y - A u)
    have hbefore : ∀ p, τ p ≤ a.val → f p (A v) = 0 := by
      apply hc a b v
      intro p hp
      rw [hv, map_sub, hu p hp, sub_self]
    refine ⟨u+v,fun p hp ↦ ?_⟩
    rw [map_add, map_add]
    rcases le_total (τ p) a.val with h | h
    · rw [hu p h, hbefore p h, add_zero]
    · have heq : f p (A v) = f p (y - A u) :=
        (he a b v p h hp).symm.trans (congrArg (f p) hv)
      rw [heq, map_sub, add_sub_cancel]
  have hfinal : t₁ ∈ s := (all_times_of_slice_extension T hT hd s hz hstep).symm ▸ mem_univ _
  obtain ⟨u,hu⟩ := hfinal
  refine ⟨u,sub_eq_zero.mp (hf _ (fun p ↦ ?_))⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (hu p (hτ p).2)

end LeanGeometry
