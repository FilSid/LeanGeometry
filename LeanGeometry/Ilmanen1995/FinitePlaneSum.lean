module

public import LeanGeometry.Ilmanen1995.RadialTangentDisks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From integer plane disks to a single finite sum of marked planes -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

private theorem markedBall_one_injective (Q : SurfacePlane E) {m n : ℕ}
    (h : (m : ℝ≥0∞) • Q.markedArea.restrict (Q.markedBall 1) =
      (n : ℝ≥0∞) • Q.markedArea.restrict (Q.markedBall 1)) : m = n := by
  have he := congrArg (fun μ : Measure (SurfaceVarifoldPoint E) ↦ μ univ) h
  simp only [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    Q.markedArea_markedBall zero_le_one,one_pow,mul_one] at he
  exact Nat.cast_injective (R := ℝ≥0∞) ((ENNReal.mul_left_inj
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top).mp he)

/-- The unit disk fixes the coefficient on every larger disk. A countable
exhaustion therefore identifies the entire fixed-mark component. -/
public theorem SurfacePlane.exists_nat_markedArea_of_markedBalls
    (Q : SurfacePlane E) {V : Measure (SurfaceVarifoldPoint E)}
    (h : ∀ R > 0, ∃ n : ℕ, V.restrict (Q.markedBall R) =
      (n : ℝ≥0∞) • Q.markedArea.restrict (Q.markedBall R)) :
    ∃ n : ℕ, V.restrict {q | q.2 = Q} = (n : ℝ≥0∞) • Q.markedArea := by
  obtain ⟨n,hn⟩ := h 1 zero_lt_one
  have he (R : ℝ) (hR : 1 ≤ R) : V.restrict (Q.markedBall R) =
      ((n : ℝ≥0∞) • Q.markedArea).restrict (Q.markedBall R) := by
    obtain ⟨m,hm⟩ := h R (zero_lt_one.trans_le hR)
    have hs : Q.markedBall 1 ⊆ Q.markedBall R := fun _ hx ↦ ⟨hx.1.trans hR,hx.2⟩
    rw [← Measure.restrict_smul] at hm
    have h1 := Measure.restrict_congr_mono hs hm
    rw [Measure.restrict_smul,hn] at h1
    rw [markedBall_one_injective Q h1]
    exact hm
  have hu : {q : SurfaceVarifoldPoint E | q.2 = Q} =
      ⋃ k : ℕ, Q.markedBall ((k:ℝ)+1) := by
    ext q
    constructor
    · intro hq
      obtain ⟨k,hk⟩ := exists_nat_gt ‖q.1‖
      exact mem_iUnion.mpr ⟨k,hk.le.trans (le_add_of_nonneg_right zero_le_one),hq⟩
    · intro hq
      obtain ⟨_,hk⟩ := mem_iUnion.mp hq
      exact hk.2
  have hh : V.restrict {q | q.2 = Q} = ((n : ℝ≥0∞) • Q.markedArea).restrict {q | q.2 = Q} := by
    rw [hu,Measure.restrict_iUnion_congr]
    exact fun _ ↦ he _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hf : Measurable (fun z : E ↦ (z,Q)) := measurable_id.prodMk measurable_const
  have hm : MeasurableSet {q : SurfaceVarifoldPoint E | q.2 = Q} :=
    measurable_snd (measurableSet_singleton _)
  refine ⟨n,hh.trans ?_⟩
  rw [Measure.restrict_smul,markedArea,Measure.restrict_map hf hm]
  simp

private theorem finite_positive_marks {V : Measure (SurfaceVarifoldPoint E)}
    (n : SurfacePlane E → ℕ)
    (hn : ∀ Q, V.restrict {q | q.2 = Q} = (n Q : ℝ≥0∞) • Q.markedArea)
    (hfin : ∀ R > 0, ∃ F : Set (SurfacePlane E), F.Finite ∧
      ∀ᵐ q ∂V, ‖q.1‖ ≤ R → q.2 ∈ F) :
    {Q | 0 < n Q}.Finite ∧ ∀ᵐ q ∂V, 0 < n q.2 := by
  constructor
  · obtain ⟨F,hF,ha⟩ := hfin 1 zero_lt_one
    apply hF.subset
    intro Q hQ
    by_contra h
    have hnull : V (Q.markedBall 1) = 0 := by
      suffices hz : ∀ᵐ q ∂V, q ∉ Q.markedBall 1 by
        simpa only [not_not,ofPred_mem_eq] using ae_iff.mp hz
      filter_upwards [ha] with q hq hq'
      exact h (hq'.2 ▸ hq hq'.1)
    have h' := congrArg (fun μ : Measure (SurfaceVarifoldPoint E) ↦ μ (Q.markedBall 1)) (hn Q)
    simp only [Measure.restrict_apply (Q.isCompact_markedBall 1).measurableSet,
      inter_eq_left.mpr (show Q.markedBall 1 ⊆ {q | q.2 = Q} from fun _ hh ↦ hh.2),
      hnull,smul_apply,smul_eq_mul,Q.markedArea_markedBall zero_le_one,one_pow,mul_one] at h'
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (show 0 < n Q from hQ)))
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne') h'.symm
  · have h' (k : ℕ) : ∀ᵐ q ∂V, ‖q.1‖ ≤ (k:ℝ)+1 → 0 < n q.2 := by
      obtain ⟨F,hF,ha⟩ := hfin ((k:ℝ)+1) (by positivity)
      have hz : ∀ᵐ q ∂V, ∀ Q ∈ F, n Q = 0 → q.2 ≠ Q := by
        apply (ae_ball_iff hF.countable).mpr
        intro Q _
        by_cases hQ : n Q = 0
        · have hz : V {q | q.2 = Q} = 0 := Measure.restrict_eq_zero.mp (by rw [hn Q,hQ]; simp)
          have hne : ∀ᵐ q ∂V, q.2 ≠ Q := ae_iff.mpr (by simpa only [ne_eq,not_not] using hz)
          exact hne.mono fun _ h _ ↦ h
        exact .of_forall fun _ h ↦ (hQ h).elim
      filter_upwards [ha,hz] with q hq hh h
      exact Nat.pos_of_ne_zero fun h0 ↦ hh _ (hq h) h0 rfl
    filter_upwards [ae_all_iff.mpr h'] with q hq
    obtain ⟨k,hk⟩ := exists_nat_gt ‖q.1‖
    exact hq k (hk.le.trans (le_add_of_nonneg_right zero_le_one))

/-- Local marked disks and a locally finite family of directions give
a single global sum with distinct marks and positive integer weights.
Zero directions are excluded from the finite sum. -/
public theorem eq_sum_markedArea_of_markedBalls {V : Measure (SurfaceVarifoldPoint E)}
    (hfin : ∀ R > 0, ∃ F : Set (SurfacePlane E), F.Finite ∧
      ∀ᵐ q ∂V, ‖q.1‖ ≤ R → q.2 ∈ F)
    (h : ∀ Q : SurfacePlane E, ∀ R > 0, ∃ n : ℕ, V.restrict (Q.markedBall R) =
      (n : ℝ≥0∞) • Q.markedArea.restrict (Q.markedBall R)) :
    ∃ (F : Finset (SurfacePlane E)) (n : SurfacePlane E → ℕ),
      (∀ Q, 0 < n Q ↔ Q ∈ F) ∧ V = ∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.markedArea := by
  classical
  choose n hn using fun Q : SurfacePlane E ↦ Q.exists_nat_markedArea_of_markedBalls (h Q)
  obtain ⟨hf,ha⟩ := finite_positive_marks n hn hfin
  let F := hf.toFinset
  have he (Q : SurfacePlane E) : 0 < n Q ↔ Q ∈ F := hf.mem_toFinset.symm
  let s (Q : SurfacePlane E) := {q : SurfaceVarifoldPoint E | q.2 = Q}
  have hd : (F : Set (SurfacePlane E)).Pairwise (Disjoint on s) := by
    intro Q _ P _ h
    exact disjoint_left.mpr fun q hq hp ↦ h ((show q.2 = Q from hq).symm.trans hp)
  have hm (Q : SurfacePlane E) : MeasurableSet (s Q) := measurable_snd (measurableSet_singleton _)
  have hfull : ∀ᵐ q ∂V, q ∈ ⋃ Q ∈ F, s Q :=
    ha.mono fun q hq ↦ mem_iUnion₂.mpr ⟨q.2,(he _).mp hq,rfl⟩
  refine ⟨F,n,he,?_⟩
  calc
    V = V.restrict (⋃ Q ∈ F, s Q) := (Measure.restrict_eq_self_of_ae_mem hfull).symm
    _ = Measure.sum fun Q : F ↦ V.restrict (s Q) := Measure.restrict_biUnion_finset hd hm
    _ = ∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.markedArea := by
      rw [Measure.sum_fintype]
      simp only [s,hn]
      exact F.sum_attach (fun Q ↦ (n Q : ℝ≥0∞) • Q.markedArea)

end LeanGeometry.Ilmanen1995
