module

public import LeanGeometry.Ilmanen1995.ExcisedSliceBuffers
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exhaustion by independently chosen excised slices

For the monotone choice on pp. 24–25 of Ilmanen (1995), Theorem 1(iii), separate
successive intervals before choosing any regular levels. The resulting cuts eventually
contain every compact subset of the complement of the concentration set.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] {Q : Set E}

private structure ExcisedSliceStage (Q : Set E) (cap : E → ℝ) (n : ℕ) where
  a : ℝ
  b : ℝ
  δ : ℝ
  F : Set E
  buffer : ExcisedSliceBuffer Q cap F a b δ
  lower : (n : ℝ) ≤ a
  upper : δ ≤ 1 / ((n : ℝ) + 1)

/-- Successive outer intervals are separated, as are the upper halves of the
inner intervals. The chart caps are imposed only at the relevant centers. -/
public theorem exists_excisedSliceBuffer_sequence
    (hfin : ∀ R : ℝ, 0 ≤ R → (Q ∩ closedBall 0 R).Finite)
    {cap : E → ℝ} (hcap : ∀ q ∈ Q, 0 < cap q) :
    ∃ (a b δ : ℕ → ℝ) (F : ℕ → Set E),
      (∀ n, ExcisedSliceBuffer Q cap (F n) (a n) (b n) (δ n)) ∧
      (∀ n, b n < a (n + 1)) ∧ (∀ n, δ (n + 1) < δ n / 2) ∧
      Tendsto a atTop atTop ∧ Tendsto δ atTop (𝓝 0) := by
  have step (n : ℕ) (L η : ℝ) (hη : 0 < η) :
      ∃ s : ExcisedSliceStage Q cap n, L < s.a ∧ s.δ < η / 2 := by
    obtain ⟨a,b,δ,F,ha,hδ,h⟩ := exists_excisedSliceBuffer hfin hcap (max L n)
      (show 0 < min η (1 / ((n : ℝ) + 1)) by positivity)
    obtain ⟨hL,hn⟩ := max_lt_iff.mp ha
    obtain ⟨hη',hδ'⟩ := lt_min_iff.mp hδ
    refine ⟨⟨a,b,δ,F,h,hn.le,?_⟩,hL,?_⟩
    · linarith only [hδ',h.width_pos]
    · change δ < η / 2
      linarith only [hη',h.width_pos]
  let s : ∀ n, ExcisedSliceStage Q cap n := Nat.rec (step 0 0 1 zero_lt_one).choose
    (fun n t ↦ (step (n + 1) t.b t.δ t.buffer.width_pos).choose)
  have hs (n : ℕ) : (s n).b < (s (n + 1)).a ∧ (s (n + 1)).δ < (s n).δ / 2 :=
    (step (n + 1) (s n).b (s n).δ (s n).buffer.width_pos).choose_spec
  exact ⟨fun n ↦ (s n).a, fun n ↦ (s n).b, fun n ↦ (s n).δ, fun n ↦ (s n).F,
    fun n ↦ (s n).buffer, fun n ↦ (hs n).1, fun n ↦ (hs n).2,
    tendsto_atTop_mono (fun n ↦ (s n).lower) tendsto_natCast_atTop_atTop,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (s n).buffer.width_pos.le)
      (fun n ↦ (s n).upper)⟩

/-- Any subsequent choices within the separated intervals give the required monotone
radii and exhaust the complement on compact sets, even when `Q` is infinite. -/
public theorem excisedSlice_exhaustion {a b δ R : ℕ → ℝ} {r : ℕ → E → ℝ}
    (hclosed : IsClosed Q) (hAB : ∀ n, b n < a (n + 1))
    (hstep : ∀ n, δ (n + 1) < δ n / 2)
    (ha : Tendsto a atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hR : ∀ n, R n ∈ Ioo (a n) (b n))
    (hr : ∀ n, ∀ q ∈ Q, r n q ∈ Ioo (δ n / 2) (δ n)) :
    StrictMono R ∧ Tendsto R atTop atTop ∧
      (∀ q ∈ Q, StrictAnti (fun n ↦ r n q) ∧ Tendsto (fun n ↦ r n q) atTop (𝓝 0)) ∧
      ∀ K : Set E, IsCompact K → K ⊆ Qᶜ →
        ∀ᶠ n in atTop, K ⊆ ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q) := by
  have htop := tendsto_atTop_mono (fun n ↦ (hR n).1.le) ha
  refine ⟨strictMono_nat_of_lt_succ fun n ↦
    (hR n).2.trans ((hAB n).trans (hR (n + 1)).1), htop, ?_, ?_⟩
  · intro q hq
    refine ⟨strictAnti_nat_of_succ_lt fun n ↦
      (hr (n + 1) q hq).2.trans ((hstep n).trans (hr n q hq).1), ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ ?_
      (fun n ↦ (hr n q hq).2.le)
    intro n
    change 0 ≤ r n q
    linarith only [(hr n q hq).1, (hr n q hq).2]
  · intro K hK hKQ
    obtain ⟨L,hL⟩ := hK.isBounded.subset_ball (0 : E)
    obtain ⟨d,hd,hsep⟩ := hK.exists_cthickening_subset_open hclosed.isOpen_compl hKQ
    filter_upwards [htop.eventually (eventually_ge_atTop L), hδ.eventually (gt_mem_nhds hd)]
      with n hn hd'
    intro x hx
    refine ⟨ball_subset_ball hn (hL hx), ?_⟩
    intro h
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp h
    have hle : r n q ≤ d := ((hr n q hq).2.trans hd').le
    exact hsep (closedBall_subset_cthickening hx d
      (closedBall_subset_closedBall hle (mem_closedBall_comm.mp hxq))) hq

end LeanGeometry.Ilmanen1995
