module

public import LeanGeometry.GMT.QValued.DLSBarycenter
import LeanGeometry.GMT.QValued.DLSComplexColumns
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.LipschitzSobolev
import LeanGeometry.GMT.QValued.HirschRetraction
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! # Global finite energy in DLS Lemma 3.23(b)

On the disk of radius one centered at 1 the function z ↦ z⁻³ is
harmonic, but even its norm fails to be integrable. Translating
the zero minimizer by this function loses Sobolev membership.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti Metric InnerProductSpace
open scoped Topology
attribute [local instance] matchingMetric

set_option maxHeartbeats 530000 in
/-- Every constant configuration is a minimizer of energy zero. -/
theorem dls_constant_minimizing {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (Source m)} (hb : IsBounded (Ω : Set (Source m))) (T : Sym E Q) :
    IsDirMinimizing Ω (fun _ => T) := by
  obtain ⟨hf,h0⟩ := memMetricSobolev_of_lipschitz (Ω : Set (Source m)) Ω.isOpen hb (u := fun _ => T)
    (K := 0) (fun _ _ => by simp [matchingDist_self]) 2 (by norm_num)
  simp only [NNReal.coe_zero] at h0
  have hl : IsLeastSobolevBound (Ω : Set (Source m)) 2 (fun _ => T) (fun _ _ => 0) :=
    ⟨h0,fun _ hc j => (hc.1 j).2⟩
  refine ⟨0,⟨hf,fun _ _ => 0,hl,?_⟩,fun _ _ hv _ => hv.nonneg⟩
  simp

local notation "X" => Source 2
private def point : X := dlsPlane 1
private def disk : Opens X := ⟨ball point 1,isOpen_ball⟩
private def pole (x : X) := dlsPlane ((dlsPlane.symm x)⁻¹ ^ 3)

private theorem point_norm : ‖point‖ = 1 := by simp [point]

private theorem off_zero {x : X} (hx : x ∈ disk) : x ≠ 0 := by
  rintro rfl
  change (0:X) ∈ ball point 1 at hx
  simp [point_norm] at hx

private theorem pole_harmonic : HarmonicOnNhd pole (disk : Set X) := by
  intro x hx
  have he : dlsPlane.symm x ≠ 0 := (map_ne_zero_iff _ dlsPlane.symm.injective).mpr (off_zero hx)
  have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹ ^ 3) (dlsPlane.symm x) :=
    (analyticAt_id.inv he).pow _
  exact ((harmonicAt_comp_linearIsometryEquiv_right_iff dlsPlane.symm).mpr hi.harmonicAt).comp_CLM
    dlsPlane.toContinuousLinearEquiv.toContinuousLinearMap

private theorem subdisk {r : ℝ} (hr' : r ≤ 1) :
    ball (r • point) r ⊆ (disk : Set X) := by
  intro x hx
  change dist x point < 1
  have he : dist (r • point) point = 1 - r := by
    rw [dist_eq_norm,show r • point - point = (r - 1) • point by rw [sub_smul,one_smul],norm_smul,point_norm,mul_one,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hr')]
    ring
  exact (dist_triangle x (r • point) point).trans_lt (by linarith [mem_ball.mp hx])

private theorem pole_not_integrable : ¬ IntegrableOn (fun x => ‖pole x‖) (disk : Set X) := by
  intro hi
  let A := ∫ x in (disk : Set X), ‖pole x‖
  let V := volume.real (ball (0:X) 1)
  have hp : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  have hle (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : V ≤ 8 * A * r := by
    let B := ball (r • point) r
    have hB := subdisk hr'
    have hlow (x : X) (hx : x ∈ B) : 1 ≤ (2*r)^3 * ‖pole x‖ := by
      have ha : ‖x‖ ≤ 2*r := by
        have hm := dist_triangle x (r • point) 0
        rw [dist_zero_right,dist_zero_right,norm_smul,point_norm,Real.norm_eq_abs,
          abs_of_pos hr] at hm
        linarith [mem_ball.mp hx]
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr (off_zero (hB hx))
      rw [pole,dlsPlane.norm_map,norm_pow,norm_inv,dlsPlane.symm.norm_map,inv_pow,
        ← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_left₀ hn.le ha _
    have hvol : volume.real B = r^2 * V := by
      have hn : Module.finrank ℝ X = 2 := by simp [Source]
      rw [show B = ball (r • point) r from rfl,Measure.addHaar_real_ball_of_pos _ _ hr,hn]
    have ht : r^2 * V ≤ (2*r)^3 * A := by
      calc
        _ = ∫ _ in B, (1:ℝ) := by rw [setIntegral_const,smul_eq_mul,mul_one,hvol]
        _ ≤ ∫ x in B, (2*r)^3 * ‖pole x‖ := by
          apply integral_mono_ae (integrableOn_const measure_ball_ne_top)
            ((hi.mono_set hB).const_mul _)
          exact (ae_restrict_mem measurableSet_ball).mono hlow
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
            (.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hB)) (by positivity)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    linarith
  have ht := (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)) : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul (8*A)
  have hzero : V ≤ 8 * A * 0 := ge_of_tendsto ht (by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
    exact hle r hr.1 hr.2.le)
  rw [mul_zero] at hzero
  exact (not_le.mpr hp) hzero


/-- A harmonic translation of the zero minimizer need not even define
a global Sobolev competitor, already on a connected smooth disk. -/
theorem dls_lemma_3_23_b_counterexample :
    ∃ (Ω : Opens X) (f : X → Sym X 1) (ζ : X → X), IsBounded (Ω : Set X) ∧
      IsConnected (Ω : Set X) ∧ IsDLSLipschitzDomain (n := 1) Ω ∧ IsDirMinimizing Ω f ∧
      HarmonicOnNhd ζ (Ω : Set X) ∧
      ¬ MemMetricSobolev Ω 2 (fun x => (f x).map (· + ζ x)) := by
  let T := Sym.replicate 1 (0:X)
  have hb : IsBounded (disk : Set X) := isBounded_ball
  refine ⟨disk,fun _ => T,pole,hb,
    (convex_ball point 1).isConnected (nonempty_ball.mpr zero_lt_one),
    IsDLSLipschitzDomain.ball (n := 1) point 1,dls_constant_minimizing hb T,pole_harmonic,?_⟩
  intro hf
  let : IsFiniteMeasure (volume.restrict (disk : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hh := (hf.probe_memLp T).integrable hf.1
  apply pole_not_integrable
  refine hh.congr (Eventually.of_forall fun x => ?_)
  have he : T.map (· + pole x) = Sym.replicate 1 (pole x) := by
    apply Subtype.ext
    change Multiset.map (· + pole x) (Sym.replicate 1 (0:X)).val =
      (Sym.replicate 1 (pole x)).val
    rw [Sym.val_replicate,Sym.val_replicate,Multiset.map_replicate,zero_add]
  change matchingDist (T.map (· + pole x)) T = _
  rw [he,matchingDist_one_replicate,dist_zero_right]

end LeanGeometry.QValued
