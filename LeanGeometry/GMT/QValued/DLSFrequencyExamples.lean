module

public import LeanGeometry.GMT.QValued.DLSFrequencyGrowth
public import LeanGeometry.GMT.QValued.Lift
import LeanGeometry.GMT.QValued.DLSHarmonicCounterexample
import LeanGeometry.GMT.QValued.LipschitzSobolev

/-! # Constant and linear tests for the DLS frequency formulas -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology InnerProductSpace
open scoped Topology ENNReal
attribute [local instance] matchingMetric
local notation "X" => Source 2
local notation "B" => (TopologicalSpace.Opens.mk (ball (0:X) 2) isOpen_ball)
local notation "A" => volume.real (ball (0:X) 1)

private theorem area_pos : 0 < A :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

private theorem height_const (r : ℝ) (g : X → Sym X 1) (c : ℝ)
    (h : ∀ θ : sphere (0:X) 1, matchingDist (g (r • (θ:X))) (Sym.replicate 1 0) ^ 2 = c) :
    dlsHeight g 0 r = r * (2 * A * c) := by
  simp only [dlsHeight,dlsSurfaceIntegral,zero_add,h,integral_const,
    Measure.toSphere_real_apply_univ,smul_eq_mul]
  simp [Source]

/-- Strict positivity in Theorem 3.15 fails even on the nonvanishing
alternative. A constant one-sheet map has H > 0 and I = 0 everywhere. -/
theorem dls_theorem_3_15_counterexample :
    ∃ f : X → Sym X 1, IsDirMinimizing B f ∧ Continuous f ∧
      (∀ y, f y ≠ Sym.replicate 1 0) ∧
      ∀ r ∈ Ioo (0:ℝ) 2, 0 < dlsHeight f 0 r ∧ dlsFrequency f 0 r = 0 := by
  let p : X := EuclideanSpace.single 0 1
  let f : X → Sym X 1 := fun _ => Sym.replicate 1 p
  have hp : ‖p‖ = 1 := by simp [p]
  have hm : IsDirMinimizing B f := dls_constant_minimizing (Ω := B) isBounded_ball (Sym.replicate 1 p)
  refine ⟨f,hm,continuous_const,?_,?_⟩
  · intro y hy
    have hd := matchingDist_one_replicate p 0
    change Sym.replicate 1 p = _ at hy
    rw [hy,matchingDist_self,dist_zero_right,hp] at hd
    exact zero_ne_one hd
  intro r hr
  have hH := height_const r f 1 (fun _ => by
    simp [f,matchingDist_one_replicate,hp])
  have hd (y : X) : HasApproxQFDerivAt f (fun _ => p) (fun _ => 0) y := by
    apply HasQFDerivAt.approx
    exact hasQFDerivAt_iff_selection.mpr ⟨fun _ _ _ => rfl,fun _ _ => p,
      fun _ => by apply Subtype.ext; simp [f,unorderedTuple,Sym.replicate],
      rfl,fun _ => hasFDerivAt_const _ _⟩
  constructor
  · rw [hH]
    exact mul_pos hr.1 (mul_pos (mul_pos (by norm_num) area_pos) one_pos)
  · rw [dlsFrequency,dls_ball_energy_eq hm.sobolev
      (Eventually.of_forall hd) (ball_subset_ball hr.2.le)]
    simp [dlsSheetEnergy]

/-- One-sheet identity map on the plane. -/
@[expose] def dlsPlaneId (y : X) : Sym X 1 := Sym.replicate 1 y

theorem dlsPlaneId_minimizing (R : ℝ) :
    IsDirMinimizing (⟨ball (0:X) R,isOpen_ball⟩ : Opens X) dlsPlaneId := by
  have hf := (memMetricSobolev_of_lipschitz (ball (0:X) R) isOpen_ball isBounded_ball
    (u := dlsPlaneId) (K := 1) (fun y z => by simp [dlsPlaneId,matchingDist_one_replicate])
    2 (by norm_num)).1
  have h := IsDLSLipschitzDomain.ball (n := 1) (0:X) R
  obtain ⟨w,hw⟩ := dls_one_lift_exists h isBounded_ball hf
  refine (hw.harmonic_iff h isBounded_ball).mpr ⟨id,?_,?_⟩
  · intro x _
    refine ⟨contDiffAt_id,Eventually.of_forall fun y => ?_⟩
    have hd : fderiv ℝ (id : X → X) = fun _ => ContinuousLinearMap.id ℝ X :=
      funext fun z => (hasFDerivAt_id z).fderiv
    simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_two_apply,hd]
  · filter_upwards with y
    apply dist_eq_zero.mp
    rw [← matchingDist_one_replicate]
    exact (congrArg (fun t => matchingDist t (dlsPlaneId y))
      (dls_singleton_eq (dlsPlaneId y))).trans (matchingDist_self _)

theorem dlsPlaneId_derivative (y : X) :
    HasApproxQFDerivAt dlsPlaneId (fun _ => y) (fun _ => ContinuousLinearMap.id ℝ X) y := by
  apply HasQFDerivAt.approx
  exact hasQFDerivAt_iff_selection.mpr ⟨fun _ _ _ => rfl,fun z _ => z,
    fun _ => by apply Subtype.ext; simp [dlsPlaneId,unorderedTuple,Sym.replicate],
    rfl,fun _ => hasFDerivAt_id _⟩

theorem dlsPlaneId_energy {r : ℝ} (hr : 0 ≤ r) :
    dlsBallEnergy dlsPlaneId 0 r = 2 * r^2 * A := by
  rw [dls_ball_energy_eq (dlsPlaneId_minimizing r).sobolev
    (Eventually.of_forall dlsPlaneId_derivative) (Subset.refl _)]
  have he : dlsSheetEnergy (fun _ : Fin 1 => ContinuousLinearMap.id ℝ X) = 2 := by
    simp [dlsSheetEnergy]
  simp only [he,setIntegral_const,smul_eq_mul,Measure.real,
    Measure.addHaar_ball volume (0:X) hr,ENNReal.toReal_mul,
    show Module.finrank ℝ X = 2 by simp [Source],ENNReal.toReal_ofReal (sq_nonneg _)]
  ring

theorem dlsPlaneId_frequency {r : ℝ} (hr : 0 < r) :
    dlsFrequency dlsPlaneId 0 r = 1 := by
  have hH := height_const r dlsPlaneId (r^2) (fun θ => by
    rw [dlsPlaneId,matchingDist_one_replicate,dist_zero_right,norm_smul,
      norm_eq_of_mem_sphere θ,Real.norm_of_nonneg hr.le,mul_one])
  rw [dlsFrequency,hH,dlsPlaneId_energy hr.le]
  have ha := area_pos
  field_simp


/-- The factor in the printed (3.22) is wrong at almost every radius
for the identity minimizer. See dls_planar_equipartition. -/
theorem dls_formula_3_22_counterexample :
    IsDirMinimizing B dlsPlaneId ∧
    ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) 2),
      deriv (dlsBallEnergy dlsPlaneId 0) r ≠
        dlsTangentialEnergy 0 r (fun _ (_ : Fin 1) => ContinuousLinearMap.id ℝ X) / 2 := by
  have h := dlsPlaneId_minimizing 2
  have hd := (Eventually.of_forall dlsPlaneId_derivative :
    ∀ᵐ y ∂volume.restrict (ball (0:X) 2), HasApproxQFDerivAt dlsPlaneId
      (fun _ => y) (fun _ => ContinuousLinearMap.id ℝ X) y)
  have hs : ball (0:X) 2 ⊆ (B : Set X) := Subset.rfl
  refine ⟨h,?_⟩
  filter_upwards [dls_planar_equipartition isBounded_ball h hd (by norm_num) hs,
    (dls_ball_energy_ac h.sobolev hd (by norm_num) hs).2,ae_restrict_mem measurableSet_Ioo]
    with r ht he hr
  have hp : 0 < deriv (dlsBallEnergy dlsPlaneId 0) r := by
    rw [he.deriv]
    have hM : dlsSheetEnergy (fun _ : Fin 1 => ContinuousLinearMap.id ℝ X) = 2 := by
      simp [dlsSheetEnergy]
    simp only [dlsSurfaceIntegral,hM,integral_const,Measure.toSphere_real_apply_univ,
      smul_eq_mul,show Module.finrank ℝ X = 2 by simp [Source]]
    have ha := area_pos
    have hr' := hr.1
    positivity
  intro heq
  linarith [ht.deriv]

/-- At outer radius 2 the printed scaling in (3.41) omits a factor
of 2⁻¹ for this degree-one minimizer. -/
theorem dls_formula_3_41_counterexample :
    IsDirMinimizing B dlsPlaneId ∧ Continuous dlsPlaneId ∧
    (∀ r ∈ Ioo (0:ℝ) 2, dlsFrequency dlsPlaneId 0 r = 1) ∧
      ∃ y ∈ ball (0:X) 2, y ≠ 0 ∧ dlsPlaneId y ≠
        dilate (‖y‖ ^ (1:ℝ)) (dlsPlaneId ((2 / ‖y‖) • y)) := by
  let p : X := EuclideanSpace.single 0 1
  have hp : ‖p‖ = 1 := by simp [p]
  have hc : Isometry dlsPlaneId := Isometry.of_dist_eq fun _ _ => matchingDist_one_replicate _ _
  refine ⟨dlsPlaneId_minimizing _,hc.continuous,fun _ hr => dlsPlaneId_frequency hr.1,
    p,by simp [mem_ball,hp],norm_ne_zero_iff.mp (by rw [hp]; norm_num),?_⟩
  rw [hp,Real.one_rpow,dilate_one,div_one]
  intro heq
  have ha := congrArg norm (hc.injective heq)
  rw [norm_smul,hp,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ha
  norm_num at ha

/-- The printed right-hand side of (3.42) evaluates the frequency
and the denominator at the fixed left endpoint r = 1. On (1,2) the
derivative for the planar identity is 2/s, as in erratum (12). -/
theorem dls_formula_3_42_counterexample :
    IsDirMinimizing B dlsPlaneId ∧ Continuous dlsPlaneId ∧
    (∀ s ∈ Ioo (0:ℝ) 2, 0 < dlsHeight dlsPlaneId 0 s) ∧
    ∀ s ∈ Ioo (1:ℝ) 2,
      deriv (fun z => Real.log (dlsNormalizedHeight dlsPlaneId 0 z)) s ≠
        2 * dlsFrequency dlsPlaneId 0 1 / 1 := by
  have hc : Isometry dlsPlaneId := Isometry.of_dist_eq fun _ _ => matchingDist_one_replicate _ _
  have hp (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 2) : 0 < dlsHeight dlsPlaneId 0 r := by
    rw [height_const r dlsPlaneId (r^2) (fun θ => by
      rw [dlsPlaneId,matchingDist_one_replicate,dist_zero_right,norm_smul,
        norm_eq_of_mem_sphere θ,Real.norm_of_nonneg hr.1.le,mul_one])]
    exact mul_pos hr.1 (mul_pos (mul_pos two_pos area_pos) (sq_pos_of_pos hr.1))
  refine ⟨dlsPlaneId_minimizing _,hc.continuous,hp,fun s hs => ?_⟩
  have hu : s ∈ Ioo (0:ℝ) 2 := ⟨zero_lt_one.trans hs.1,hs.2⟩
  rw [(dls_log_height_derivative isBounded_ball (dlsPlaneId_minimizing 2)
    hc.continuous.continuousOn Subset.rfl hu (hp s hu)).deriv,
    dlsPlaneId_frequency hu.1,dlsPlaneId_frequency one_pos,mul_one,div_one]
  exact ne_of_lt ((div_lt_iff₀ hu.1).mpr (by linarith [hs.1]))

end LeanGeometry.QValued
