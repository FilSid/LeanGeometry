module

public import LeanGeometry.Ilmanen1995.MarkedPlaneDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integer plane disks for isolated marks of a radial limit -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

variable {ι : Type*} {l : Filter ι}

private theorem isolated_mark_calibration {V : Measure (SurfaceVarifoldPoint E)}
    {F : Set (SurfacePlane E)} (hf : F.Finite) (hF : ∀ᵐ q ∂V, ‖q.1‖ ≤ 5 → q.2 ∈ F)
    (hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1)
    (hs : surfaceVarifoldMass V (Metric.sphere 0 1) = 0)
    (Q : SurfacePlane E) {P : Submodule ℝ E} (hp : P.starProjection = Q.val) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧
      projectionUnitCylinder P ρ =ᵐ[V] Q.markedBall 1 ∧
      (∀ ε > 0, ε ≤ ρ → V (projectionUnitCore P ε) = V (Q.markedBall 1)) ∧
      ∀ δ > 0, V (projectionTransition P ρ δ) = 0 := by
  have hu : (F \ {Q})ᶜ ∈ 𝓝 Q :=
    (hf.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let ρ := min (d/2) (1/8)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hmark : ∀ᵐ q ∂V, ‖q.1‖ ≤ 5 → ‖q.2.val - P.starProjection‖ ≤ ρ → q.2 = Q := by
    filter_upwards [hF] with q hq h h'
    rw [hp] at h'
    have hlt := h'.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hd))
    have hin : q.2 ∈ Metric.ball Q d := by
      rw [Metric.mem_ball]
      change dist q.2.val Q.val < d
      rwa [dist_eq_norm]
    exact by_contra fun hn ↦ hsub hin ⟨hq h,hn⟩
  have he : ∀ᵐ q ∂V, q.2 = Q → ‖P.orthogonalProjectionOnto q.1‖ = ‖q.1‖ := by
    filter_upwards [hrad] with q hq h
    change ‖P.starProjection q.1‖ = _
    rw [hp,← h,hq]
  have hne : ∀ᵐ q ∂V, ‖q.1‖ ≠ 1 := by
    rw [surfaceVarifoldMass,Measure.map_apply measurable_fst Metric.isClosed_sphere.measurableSet] at hs
    apply ae_iff.mpr
    convert hs using 2
    ext q
    simp
  refine ⟨ρ,hρ,min_le_right _ _,?_,?_,?_⟩
  · filter_upwards [hmark,he] with q hq hi
    constructor
    · rintro ⟨h1,h2,h3⟩
      have he' := hq h1 h2
      exact ⟨(hi he').symm.trans_le h3,he'⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h1.trans (by norm_num),by simpa [hp,h2] using hρ.le,(hi h2).trans_le h1⟩
  · intro ε hε hε'
    apply measure_congr
    filter_upwards [hmark,hne] with q hq hn
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1.le,hq (h1.le.trans (by norm_num)) (h2.le.trans hε')⟩
    · rintro ⟨h1,h2⟩
      exact ⟨lt_of_le_of_ne h1 hn,by simpa [hp,h2] using hε⟩
  · intro δ hδ
    suffices h : ∀ᵐ q ∂V, q ∉ projectionTransition P ρ δ by
      simpa only [not_not,ofPred_mem_eq] using ae_iff.mp h
    filter_upwards [hmark,he] with q hq hi h
    obtain ⟨h1,h2,h3,h4⟩ := h
    have he' := hq h1 h2
    have h5 : 4 ≤ ‖q.1‖ := h4.resolve_right (by simp [he',hp,hδ])
    exact (by norm_num : (3:ℝ) < 4).not_ge (h5.trans ((hi he').symm.trans_le h3))

/-- The component on an isolated mark is an integer number of full
plane disks, as a measure on the joint space. This includes the case
of a missing mark, with multiplicity zero. -/
public theorem exists_nat_restrict_markedBall_of_finite_marks [l.NeBot]
    (S : ι → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) l V)
    {D : ℝ} (hD : ∀ᶠ i in l, (S i).curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5) ≤ D)
    {F : Set (SurfacePlane E)} (hf : F.Finite) (hF : ∀ᵐ q ∂V, ‖q.1‖ ≤ 5 → q.2 ∈ F)
    (hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1)
    (hs : surfaceVarifoldMass V (Metric.sphere 0 1) = 0)
    (Q : SurfacePlane E) :
    ∃ n : ℕ, V.restrict (Q.markedBall 1) = (n : ℝ≥0∞) • Q.markedArea.restrict (Q.markedBall 1) := by
  obtain ⟨P,hD',hP⟩ := Q.property
  let basis : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hD')
  let e : P ≃ₗᵢ[ℝ] ℂ := basis.repr.trans Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨ρ,hρ,hρ',he,hcore,hz⟩ := isolated_mark_calibration hf hF hrad hs Q hP
  let b := V.real (Q.markedBall 1) / Real.pi
  have hb : 0 ≤ b := div_nonneg measureReal_nonneg Real.pi_pos.le
  have hcal : V (Q.markedBall 1) = ENNReal.ofReal (Real.pi*b) := by
    unfold b
    rw [mul_div_cancel₀ _ Real.pi_pos.ne',measureReal_def,ENNReal.ofReal_toReal
      (Q.isCompact_markedBall 1).measure_lt_top.ne]
  obtain ⟨⟨n,hn⟩,hm⟩ := exists_nat_of_calibrated_projection S h3 hV hD P e hρ hρ' hb
    ((measure_congr he).trans hcal) (fun _ h h' ↦ (hcore _ h h').trans hcal) hz
  rw [Measure.restrict_congr_set he,hn,ENNReal.ofReal_natCast] at hm
  exact ⟨n,Q.restrict_markedBall_eq_of_map_projection hP e hrad hm⟩

end LeanGeometry.Ilmanen1995
