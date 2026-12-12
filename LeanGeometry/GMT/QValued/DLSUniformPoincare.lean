module

public import LeanGeometry.GMT.QValued.DLSUniformCenter
import LeanGeometry.GMT.QValued.DLSPoincareScalar
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSTheorem08

/-! # Unit-ball Poincaré with constants independent of the target dimension -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n Q : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "B" => (Opens.mk (ball (0:X) 1) isOpen_ball)
local notation "U" => ball (0:X) 1
local notation "ν" => volume.restrict (ball (0:X) 1)
open TauCeti

private theorem median_scalar {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {q : ℝ≥0∞} (hq : 1 ≤ q) (ht : q ≠ ∞)
    (hm : 0 < μ.real univ) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s c : ℝ) (z : Y → ℝ), 0 < s → (∀ x, 0 ≤ z x) →
      μ.real univ/2 ≤ μ.real {x | z x ≤ L*s} → MemLp (fun x => z x - c) q μ →
      (eLpNorm (fun x => z x - c) q μ).toReal ≤ K*s →
      MemLp z q μ ∧ (eLpNorm z q μ).toReal ≤ C*s := by
  have hq₀ := (zero_lt_one.trans_le hq).ne'
  let p := 1/q.toReal
  let a := (μ.real univ/2)^p
  let b := (μ.real univ)^p
  have hp : 0 ≤ p := by unfold p; positivity
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨K + (K/a + L)*b,by positivity,fun s c z hs hz hgood hmem h => ?_⟩
  let A := {x | z x ≤ L*s}
  let v := fun x => z x - c
  have he : z = v + (fun _ => c) := funext fun x => (sub_add_cancel (z x) c).symm
  have hu : MemLp z q μ := he.symm ▸ (show MemLp (v + fun _ => c) q μ from
    hmem.add (memLp_const c))
  have hnorm : ‖c‖ ≤ (K/a + L)*s := by
    rw [add_mul,← sub_le_iff_le_add]
    rcases le_or_gt (‖c‖ - L*s) 0 with hc|hc
    · exact hc.trans (by positivity)
    have hA : NullMeasurableSet A μ := nullMeasurableSet_le hu.aemeasurable aemeasurable_const
    let y := ‖c‖ - L*s
    have hle : eLpNorm (fun _ => y) q (μ.restrict A) ≤ eLpNorm v q μ := by
      refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := A)))
      apply eLpNorm_mono_ae aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem₀ hA] with x hx
      have hzx : ‖z x‖ ≤ L*s := (Real.norm_of_nonneg (hz x)).trans_le hx
      rw [Real.norm_of_nonneg hc.le]
      exact (sub_le_sub_left hzx _).trans ((norm_sub_norm_le c (z x)).trans_eq
        (norm_sub_rev _ _))
    have hle' := ENNReal.toReal_mono hmem.eLpNorm_ne_top hle
    rw [eLpNorm_const' _ hq₀ ht,Measure.restrict_apply_univ,ENNReal.toReal_mul,
      toReal_enorm,Real.norm_of_nonneg hc.le,← ENNReal.toReal_rpow] at hle'
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hgood hp) hc.le).trans
      (hle'.trans h)
  refine ⟨hu,?_⟩
  have hc : eLpNorm (fun _ => c) q μ ≠ ∞ := (memLp_const c).eLpNorm_ne_top
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmem.eLpNorm_ne_top,hc⟩)
    (eLpNorm_add_le (f:=v) (g:=fun _ => c) hq)
  rw [← he,ENNReal.toReal_add hmem.eLpNorm_ne_top hc,eLpNorm_const' _ hq₀ ht,
    ENNReal.toReal_mul,toReal_enorm,← ENNReal.toReal_rpow] at hle
  exact hle.trans ((add_le_add h (mul_le_mul_of_nonneg_right hnorm hb)).trans_eq (by ring))

/-- A subcritical or critical Lᵠ center estimate on the solid unit ball.
The constant precedes the quantifier over n. -/
theorem dls_uniform_poincare (Q : ℕ) [NeZero Q] {q : ℝ≥0} (hd : 3 ≤ d+1)
    (hq : 1 ≤ q) (hq' : (2:ℝ)⁻¹ - ((d+1:ℕ):ℝ)⁻¹ ≤ (q:ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : X → Sym (Source n) Q)
      (b : Fin (d+1) → X → ℝ) (s : ℝ), 0 < s →
      MemMetricSobolev U 2 f → IsLeastSobolevBound U 2 f b →
      (eLpNorm (dlsGradientSize b) 2 ν).toReal ≤ s →
      ∃ T, MemLp (fun y => matchingDist (f y) T) q ν ∧
        (eLpNorm (fun y => matchingDist (f y) T) q ν).toReal ≤ C*s := by
  let : IsFiniteMeasure (ν) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hV : 0 < (ν).real univ := by
    rw [measureReal_restrict_apply_univ,measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hp : (2:ℝ≥0) ≤ ↑(d+1:ℕ) := by exact_mod_cast (show 2 ≤ d+1 by omega)
  let : Fact (1 ≤ ((2:ℝ≥0):ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨K,hK,h⟩ := dls_scalar_poincare (Ω := B) isBounded_ball
    ((convex_ball (0:X) 1).isConnected (nonempty_ball.mpr one_pos))
    (IsDLSLipschitzDomain.ball (n := d) 0 1).charts hp hq (by simpa using hq')
  obtain ⟨L,hL,hl⟩ := dls_uniform_good_center (d:=d) Q
  obtain ⟨C,hC,hc⟩ := median_scalar (q := (q:ℝ≥0∞)) (by exact_mod_cast hq)
    (by simp) hV hK hL.le
  refine ⟨C,hC,fun n f b s hs hf hb he => ?_⟩
  obtain ⟨T,hT⟩ := hl n f b s hs hf hb he
  have hφ : LipschitzWith 1 (fun P => matchingDist P T) :=
    LipschitzWith.of_dist_le_mul fun P R => by
      rw [NNReal.coe_one,one_mul]
      exact dist_dist_dist_le_left P R T
  obtain ⟨w,hw,hgw⟩ := hb.1.lipschitz_w1p_estimate (Ω:=B) isBounded_ball hφ
  obtain ⟨c,hc',hc''⟩ := h w
  have he' : (fun x => W1p.value w x - c) =ᵐ[ν] fun x => matchingDist (f x) T - c :=
    hw.sub (EventuallyEq.rfl)
  refine ⟨T,hc s c _ hs (fun x => dist_nonneg (x:=f x) (y:=T)) hT
    (hc'.ae_eq he') ?_⟩
  rw [← eLpNorm_congr_ae he']
  exact hc''.trans (mul_le_mul_of_nonneg_left (hgw.trans he) hK)

end LeanGeometry.QValued
