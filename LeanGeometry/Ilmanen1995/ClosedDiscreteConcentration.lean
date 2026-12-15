module

public import LeanGeometry.Ilmanen1995.LocalHausdorffConvergence
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
public import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import LeanGeometry.Ilmanen1995.IntegralFlatLimit
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Discrete concentration on the actual support and uniform local control -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

/-- Curvature cannot concentrate away from the position limit. -/
public theorem support_curvature_subset_of_localHausdorff
    (S : ℕ → ProperImmersedSurfaceSlice M E) {Λ : Measure E} [Λ.Regular]
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    {N : Set E} (hN : IsClosed N)
    (ht : TendstoLocallyHausdorff (fun i ↦ range (S i).position) N) :
    Λ.support ⊆ N := by
  intro x hx
  rw [← hN.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hpos := Metric.nhds_basis_ball.mem_measureSupport.mp hx (ε/2) (half_pos hε)
  obtain ⟨i,hi,hclose,_⟩ := ((hΛ.eventually_lt_measure_open Metric.isOpen_ball hpos).and
    (ht _ (isCompact_closedBall x (ε/2)) _ (half_pos hε))).exists
  rw [ProperImmersedSurfaceSlice.curvatureEnergyMeasure,Measure.map_apply
    (S i).proper.continuous.measurable Metric.isOpen_ball.measurableSet] at hi
  obtain ⟨m,hm⟩ := nonempty_of_measure_ne_zero hi.ne'
  have hm' : (S i).position m ∈ Metric.ball x (ε/2) := hm
  obtain ⟨z,hz,hz'⟩ := Metric.mem_thickening_iff.mp
    (hclose ⟨Metric.ball_subset_closedBall hm',m,rfl⟩)
  refine ⟨z,hz,?_⟩
  linarith [dist_triangle x ((S i).position m) z,Metric.mem_ball.mp hm',
    dist_comm x ((S i).position m)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem closed_discrete_of_ball_finite {Q : Set E}
    (hf : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall 0 R).Finite) :
    IsClosed Q ∧ IsDiscrete Q := by
  rw [← compl_mem_codiscrete_iff,Filter.codiscrete,
    codiscreteWithin_iff_locallyFiniteComplementWithin]
  intro z _
  refine ⟨Metric.closedBall 0 (‖z‖+1),Metric.closedBall_mem_nhds_of_mem
    (by simp [Metric.mem_ball]),?_⟩
  simpa [inter_comm] using hf (‖z‖+1) (by positivity)

/-- The concentration set for a given tolerance, with the same squared
threshold for the atoms and for the estimate on closed balls. The radius
in (22) can be chosen uniformly on compact subsets of the complement. -/
@[expose] public def HasCurvatureConcentrationSet
    (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E) (N Q : Set E)
    (ε : ℝ) (B : ℝ → ℝ) : Prop :=
  Q = {x | ENNReal.ofReal (ε^2) ≤ Λ {x}} ∧ Λ.support ⊆ N ∧ Q ⊆ N ∧
    IsClosed Q ∧ IsDiscrete Q ∧
    (∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall 0 R).Finite ∧
      ((Q ∩ Metric.closedBall 0 R).ncard : ℝ) * ε^2 ≤ B R) ∧
    ∀ R : ℝ, 0 < R → ∀ K : Set E, IsCompact K → K ⊆ Metric.ball 0 R \ Q →
      ∃ r : ℝ, 0 < r ∧ r ≤ ε/R ∧ ∃ b : ℝ≥0∞, b < ENNReal.ofReal (ε^2) ∧
        (∀ x ∈ K, Metric.closedBall x r ⊆ Metric.ball 0 R \ Q ∧ Λ (Metric.closedBall x r) < b) ∧
        ∀ᶠ j in atTop, ∀ x ∈ K, (S j).curvatureEnergyMeasure (Metric.closedBall x r) < b

/-- The atom budget and Hausdorff convergence give (22) off one closed
discrete set. This does not identify the branch values of a parametrization. -/
public theorem exists_curvatureConcentrationSet_of_localHausdorff
    (S : ℕ → ProperImmersedSurfaceSlice M E) {Λ : Measure E} [Λ.Regular]
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    {N : Set E} (hN : IsClosed N)
    (ht : TendstoLocallyHausdorff (fun i ↦ range (S i).position) N)
    (B : ℝ → ℝ)
    (hB : ∀ R e : ℝ, 0 ≤ R → 0 < e →
      (largeAtomSet Λ (Metric.closedBall 0 R) (ENNReal.ofReal e)).Finite ∧
      ((largeAtomSet Λ (Metric.closedBall 0 R) (ENNReal.ofReal e)).ncard : ℝ)*e ≤ B R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q, HasCurvatureConcentrationSet S Λ N Q ε B := by
  let Q := {x | ENNReal.ofReal (ε^2) ≤ Λ {x}}
  have hsup := support_curvature_subset_of_localHausdorff S hΛ hN ht
  have hp := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  have hsub : Q ⊆ N := by
    intro x hx
    refine hsup ((Measure.mem_support_iff_forall x).mpr fun U hU ↦ ?_)
    exact (hp.trans_le hx).trans_le
      (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  have hq (R : ℝ) (hR : 0 ≤ R) : (Q ∩ Metric.closedBall 0 R).Finite ∧
      ((Q ∩ Metric.closedBall 0 R).ncard : ℝ) * ε^2 ≤ B R := by
    rw [inter_comm]
    exact hB R _ hR (sq_pos_of_pos hε)
  obtain ⟨hc,hd⟩ := closed_discrete_of_ball_finite (Q := Q) fun R hR ↦ (hq R hR).1
  refine ⟨Q,rfl,hsup,hsub,hc,hd,hq,?_⟩
  intro R hR K hk hK
  let (i : ℕ) : IsFiniteMeasureOnCompacts (S i).curvatureEnergyMeasure :=
    (S i).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  obtain ⟨s,hs,b,hb,hl,hu⟩ := exists_uniform_closedBall_joint_slack_of_no_large_atom
    hΛ hk hp (fun x hx ↦ lt_of_not_ge (hK hx).2)
  obtain ⟨d,hd,hD⟩ := hk.exists_cthickening_subset_open (Metric.isOpen_ball.sdiff hc) hK
  let r := min s (min d (ε/R))
  have hle (x : E) : Metric.closedBall x r ⊆ Metric.closedBall x s :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨r,by unfold r; positivity,le_trans (min_le_right _ _) (min_le_right _ _),b,hb,
    fun x hx ↦ ⟨?_,(measure_mono (hle x)).trans_lt (hl x hx)⟩,?_⟩
  · exact (Metric.closedBall_subset_closedBall
      ((min_le_right _ _).trans (min_le_left _ _))).trans
      ((Metric.closedBall_subset_cthickening hx d).trans hD)
  · filter_upwards [hu] with i hi using
      fun x hx ↦ (measure_mono (hle x)).trans_lt (hi x hx)

omit [BorelSpace E] [BorelSpace M] in
/-- The count in Theorem 1(i) for concentration points. For a fixed
positive tolerance depending only on ambient dimension and the initial
area bound, the same is true of the prefactor. Here G bounds twice the
capped genus. The identification of branch values is a separate issue. -/
public theorem HasCurvatureConcentrationSet.ncard_ball
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} {N Q : Set E}
    {G : ℕ} {C ε : ℝ}
    (h : HasCurvatureConcentrationSet S Λ N Q ε
      (fun r ↦ (4*Real.pi*(G:ℝ)+96*C)+(18*C)*r^2))
    (hC : 0 ≤ C) (hε : 0 < ε) {R : ℝ} (hR : 0 < R) :
    let g : ℝ := (G : ℝ) / 2
    ((Q ∩ Metric.ball 0 R).ncard : ℝ) ≤
      ((96*C + 1)/ε^2) * (R^2 + 1 + 16*Real.pi*g) := by
  intro g
  obtain ⟨hf,hb⟩ := h.2.2.2.2.2.1 R hR.le
  have hs : Q ∩ Metric.ball 0 R ⊆ Q ∩ Metric.closedBall 0 R :=
    inter_subset_inter_right _ Metric.ball_subset_closedBall
  refine le_trans (Nat.cast_le.mpr (ncard_le_ncard hs hf)) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hε)]
  refine hb.trans ?_
  dsimp only [g]
  nlinarith only [sq_nonneg R,mul_nonneg hC (sq_nonneg R),
    mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) G),
    mul_nonneg hC (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) G))]

end LeanGeometry.Ilmanen1995
