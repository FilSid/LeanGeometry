module

public import LeanGeometry.Ilmanen1995.UniformGraphDisks
public import LeanGeometry.Ilmanen1995.EmbeddedMaterialPart
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import all LeanGeometry.Ilmanen1995.LocalMultiplicityCriterion
import all LeanGeometry.Ilmanen1995.ComponentAreaLower
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Embedded approximating portions for the marked disks of (23)

A material label is fixed before taking the limit. Near the center, the
near-unit limiting mass and small mean curvature exclude every double
point of that portion for all sufficiently late indices.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : E} {a : ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {A : ℕ → Set M}
    {V : Measure (SurfaceVarifoldPoint E)}

private theorem eventual_mass [V.Regular] (ha : 0 < a)
    (hv : VagueMeasureTendsto (fun i ↦ (S i).partVarifold (A i)) atTop V)
    (hm : ∀ r ∈ Ioc (0:ℝ) (4*a),
      (surfaceVarifoldMass V).real (ball p r) ≤ Real.pi * (1 + 1/10^14) * r^2) :
    ∀ᶠ i in atTop, (S i).area.real (A i ∩ (S i).position ⁻¹' ball p a) ≤
      Real.pi * (1+1/1000) * a^2 := by
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass V
  let : ∀ i, IsFiniteMeasureOnCompacts (surfaceVarifoldMass ((S i).partVarifold (A i))) :=
    fun i ↦ by
      let : IsFiniteMeasureOnCompacts ((S i).partVarifold (A i)) := part_finite
      exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let r := (1+1/10000)*a
  have hr : a < r := by unfold r; linarith
  have hbound : surfaceVarifoldMass V (closedBall p a) <
      ENNReal.ofReal (Real.pi * (1+1/1000) * a^2) := by
    rw [← ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    refine (measureReal_mono (closedBall_subset_ball hr) measure_ball_lt_top.ne).trans_lt
      ((hm r ⟨ha.trans hr, by unfold r; linarith⟩).trans_lt ?_)
    unfold r
    linarith only [mul_pos Real.pi_pos (sq_pos_of_pos ha)]
  filter_upwards [hv.surfaceVarifoldMass.eventually_measure_compact_lt
    (isCompact_closedBall p a) hbound] with i hi
  have hb := ENNReal.toReal_lt_of_lt_ofReal
    ((measure_mono (ball_subset_closedBall (x := p) (ε := a))).trans_lt hi)
  rw [mass_part _ _ measurableSet_ball] at hb
  exact hb.le

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

private theorem embedded_of_small_energy {X : ProperImmersedSurfaceSlice M E}
    {D : Set M} (ha : 0 < a) (hc : IsClosed D)
    (ho : IsOpen (D ∩ X.position ⁻¹' ball p (4*a)))
    (hm : X.area.real (D ∩ X.position ⁻¹' ball p a) ≤ Real.pi * (1+1/1000) * a^2)
    (he : (∫ x in X.position ⁻¹' ball p a, ‖X.meanCurvature x‖^2 ∂X.area) ≤ (1/1000:ℝ)^2) :
    X.IsEmbeddedMaterialPart D p (a*(1/1000)) (Real.pi*(1+1/100)) := by
  let U := D ∩ X.position ⁻¹' ball p (4*a)
  have hK : IsCompact (U ∩ X.position ⁻¹' closedBall p a) := by
    unfold U
    rw [inter_assoc, inter_eq_self_of_subset_right (preimage_mono (closedBall_subset_ball
      (by linarith : a < 4*a))), inter_comm]
    exact (X.proper.isCompact_preimage (isCompact_closedBall _ _)).inter_right hc
  have hsub {z : E} (hz : z ∈ closedBall p (a*(1/1000))) {r : ℝ} (hr : r ≤ a) :
      ball z r ⊆ ball p (4*a) := by
    intro y hy
    exact mem_ball.mpr (by linarith [dist_triangle y z p, mem_ball.mp hy, mem_closedBall.mp hz])
  have harea : X.area.real (U ∩ X.position ⁻¹' ball p a) ≤ Real.pi * (1+1/1000) * a^2 := by
    unfold U
    rwa [inter_assoc, inter_eq_self_of_subset_right (preimage_mono
      (ball_subset_ball (by linarith : a ≤ 4*a)))]
  have hcrit (z) (hz : z ∈ closedBall p (a*(1/1000))) :=
    interior_criterion (S := X) (b := Real.pi*(1+1/100)) ho hK ha
      (by norm_num : (0:ℝ) < 1/1000) (by norm_num)
      (c := Real.pi*(1+1/1000)) (by norm_num; linarith [Real.pi_gt_three])
      harea ((mean_bound_inside inter_subset_right).trans he) hz
  have hi : D ∩ X.position ⁻¹' closedBall p (a*(1/1000)) ⊆ U :=
    inter_subset_inter_right _ (preimage_mono (closedBall_subset_ball (by linarith)))
  have hinj : InjOn X.position (D ∩ X.position ⁻¹' closedBall p (a*(1/1000))) := by
    intro x hx y hy hxy
    by_contra hn
    have h₂ := card_ge_two_of_collision (hi hx) (hi hy) hn hxy.symm
    linarith only [(hcrit _ hx.2).1, mul_le_mul_of_nonneg_left h₂ Real.pi_nonneg, Real.pi_pos]
  let := isCompact_iff_compactSpace.mp
    ((X.proper.isCompact_preimage (isCompact_closedBall p (a*(1/1000)))).inter_left hc)
  refine ⟨(X.proper.continuous.comp continuous_subtype_val).isClosedEmbedding hinj.injective, ?_⟩
  intro z hz r hr
  have hb := (hcrit _ hz).2 r hr
  change X.area.real (U ∩ X.position ⁻¹' ball z r) < _ at hb
  unfold U at hb
  rwa [inter_assoc, inter_eq_self_of_subset_right (preimage_mono
    (hsub hz (by linarith [hr.2] : r ≤ a)))] at hb

variable {F : ℝ × M → E} {ρ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {ν Λ : Measure E} {C : ℝ} {B : ℝ → ℝ}

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
private theorem eventual_energy
    (hsel : HasGaussianBlowupSelection F ρ y T k t S W ν Λ C B)
    (ha : 0 < a) (hsmall : a * (‖p‖ + a) * (|C| + 1) ≤ 1/10000) :
    ∀ᶠ n in atTop, (∫ x in (S n).position ⁻¹' ball p a,
      ‖(S n).meanCurvature x‖^2 ∂(S n).area) ≤ (1/1000:ℝ)^2 := by
  let K := ‖p‖ + a
  have hK : 0 < K := by unfold K; positivity
  have hsub : ball p a ⊆ ball 0 K := by
    intro z hz
    apply mem_ball.mpr
    unfold K
    linarith [dist_triangle z p 0,dist_zero_right p,mem_ball.mp hz]
  filter_upwards [(hsel.1.unit_defect K hK).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10000000))] with n hn
  refine ((S n).meanCurvatureBallEnergy_le_unit_defect p a K hsub).trans ?_
  have hv : (surfaceVarifoldMass (S n).varifold).real (ball p a) ≤ |C| *a^2 := by
    have hx := (hsel.1.2.2.2.1 n).2.2.2.2.2.2 p a ha
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hx.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))))
  have hu : K^2/2 * (|C| *a^2) ≤ (1/10000:ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hsmall 2)
    change K^2/2 * (|C| *a^2) ≤ (a*K*(|C|+1))^2
    have hx : |C| ≤ 2*(|C|+1)^2 := by nlinarith [abs_nonneg C]
    linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ K^2 * a^2 by positivity)]
  linarith only [hn, (mul_le_mul_of_nonneg_left hv (show 0 ≤ K^2 / 2 by positivity)).trans hu]

variable {m : ℕ} {V' : Fin m → Measure (SurfaceVarifoldPoint E)}
    {r s δ : ℝ} {θ : E → ℝ}

/-- The approximants of each chosen marked measure are embedded, with
near-unit area upper bound, on a common observation ball. All labels
work simultaneously on the same subsequence of the actual material. -/
public theorem HasUniformSheetEstimates.embedded_limits
    (h : HasUniformSheetEstimates S W θ p r s δ V')
    (hsel : HasGaussianBlowupSelection F ρ y T k t S W ν Λ C B)
    (hsmall : s * (‖p‖ + s) * (|C| + 1) ≤ 1/10000) :
    ∃ (φ : ℕ → ℕ) (D : ℕ → Fin m → Set M), StrictMono φ ∧
      (∀ n j, IsClosed (D n j) ∧ IsOpen (D n j ∩ (S (φ n)).position ⁻¹' ball p s)) ∧
      (∀ j, VagueMeasureTendsto (fun n ↦ (S (φ n)).partVarifold (D n j)) atTop (V' j)) ∧
      ∀ᶠ n in atTop, ∀ j, (S (φ n)).IsEmbeddedMaterialPart (D n j) p
        (s/4000) (Real.pi*(1+1/100)) := by
  obtain ⟨φ,D,hφ,hD,hv⟩ := h.2.1
  refine ⟨φ,D,hφ,hD,hv,?_⟩
  let a := s/4
  have hs := h.1.1
  have ha : 0 < a := by unfold a; positivity
  have he : 4*a = s := by unfold a; ring
  have ha' : a ≤ s := by linarith
  have henergy := eventual_energy (p := p) hsel ha
    ((mul_le_mul_of_nonneg_right (mul_le_mul ha' (add_le_add_right ha' _) (by positivity) hs.le)
      (by positivity : 0 ≤ |C|+1)).trans hsmall)
  apply eventually_all.mpr
  intro j
  let : (V' j).Regular := h.1.2.1.1 j
  have hm := eventual_mass (p := p) (S := S ∘ φ) (A := fun n ↦ D n j) ha (hv j)
    (by rw [he]; exact (h.1.2.2.1 j).1 p (mem_ball_self hs))
  filter_upwards [hm,hφ.tendsto_atTop.eventually henergy] with n hn hn'
  rw [show s/4000 = a*(1/1000) by unfold a; ring]
  exact embedded_of_small_energy ha (hD n j).1 (he.symm ▸ (hD n j).2) hn hn'

end LeanGeometry.Ilmanen1995
