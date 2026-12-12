module

public import LeanGeometry.GMT.QValued.DLSBoundaryDirichlet
import TauCeti.Analysis.Sobolev.W1p.Truncation
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.Linarith

/-! # Vanishing of boundary values on the variational zero-trace class

Assume only existence of scalar traces in mean. For a W¹,²₀ function w,
choose compactly supported smooth approximations φₙ with errors so small
that the sum of n |w − φₙ| belongs to W¹,². Its finite boundary averages
control the averages of |w| at every scale small enough for each fixed n.
This implication needs no operator norm estimate for the scalar trace.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set Metric TauCeti
open scoped Distributions Topology ENNReal
variable {m : ℕ} {Ω : Opens (Source m)}

private def absJet (u : W1p volume Ω 2) : W1p volume Ω 2 :=
  W1p.posPartAbove (by simp) (le_refl 0) u + W1p.posPartAbove (by simp) (le_refl 0) (-u)

private theorem absJet_value (u : W1p volume Ω 2) :
    (W1p.valueL (absJet u) : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))]
      fun x => |W1p.valueL u x| := by
  rw [W1p.valueL_apply,absJet]
  filter_upwards [W1p.value_add_ae (W1p.posPartAbove (by simp) (le_refl 0) u)
    (W1p.posPartAbove (by simp) (le_refl 0) (-u)),
    W1p.value_posPartAbove_ae (by simp) (le_refl 0) u,
    W1p.value_posPartAbove_ae (by simp) (le_refl 0) (-u),W1p.value_neg_ae u] with x h h₁ h₂ h₃
  rw [h,Pi.add_apply,h₁,h₂,h₃,Pi.neg_apply,sub_zero,sub_zero,W1p.valueL_apply]
  rcases le_total 0 (W1p.value u x) with hp | hn
  · rw [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp),add_zero,abs_of_nonneg hp]
  · rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),zero_add,abs_of_nonpos hn]

private theorem absJet_zero : absJet (0 : W1p volume Ω 2) = 0 := by
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [absJet_value (0 : W1p volume Ω 2),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Source m)))] with x hx hz
  rw [← W1p.valueL_apply,← W1p.valueL_apply,hx,map_zero,hz,Pi.zero_apply,abs_zero]

private theorem scaled_errors_dominated {w : W1p volume Ω 2}
    (hw : w ∈ w1p0Submodule volume Ω 2) :
    ∃ v : W1p volume Ω 2, ∀ n : ℕ, ∃ φ : 𝓓(Ω, ℝ), ∀ᵐ x ∂volume.restrict (Ω : Set (Source m)),
      (n : ℝ) * |W1p.valueL w x - φ x| ≤ W1p.valueL v x := by
  have hcl : w ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rwa [← coe_w1p0Submodule]
  have hcont : Continuous (absJet (Ω := Ω)) := by
    have hc := W1p.continuous_posPartAbove (mu := volume) (Omega := Ω)
      (p := 2) (by simp) (le_refl 0)
    exact hc.add (hc.comp continuous_neg)
  let u (n : ℕ) (z : W1p volume Ω 2) := (n : ℝ) • absJet (w-z)
  have hsmall (n : ℕ) : ∃ φ : 𝓓(Ω, ℝ),
      ‖u n (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ≤ (1/2 : ℝ)^n := by
    have hc : Continuous (u n) :=
      (continuous_const (y := (n : ℝ))).smul
        (hcont.comp ((continuous_const (y := w)).sub continuous_id))
    have hh : ‖u n w‖ < (1/2 : ℝ)^n := by
      simp only [u,sub_self,absJet_zero,smul_zero,norm_zero]
      positivity
    obtain ⟨_,hz,φ,rfl⟩ := mem_closure_iff.mp hcl _ (isOpen_lt hc.norm continuous_const) hh
    exact ⟨φ,le_of_lt hz⟩
  choose φ hφ using hsmall
  let z (n : ℕ) := W1p.ofTestFunctionₗ volume Ω 2 (φ n)
  let a (n : ℕ) := u n (z n)
  have ha : Summable a :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hφ
  have hae (n : ℕ) : ∀ᵐ x ∂volume.restrict (Ω : Set (Source m)),
      W1p.valueL (a n) x = (n : ℝ) * |W1p.valueL w x - φ n x| := by
    have hz : (W1p.value (z n) : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] φ n := by
      simp only [z,W1p.value_ofTestFunctionₗ]
      exact testFunctionLp_apply_ae 2 (φ n)
    filter_upwards [W1p.value_smul_ae (n : ℝ) (absJet (w-z n)),absJet_value (w-z n),
      W1p.value_sub_ae w (z n),hz] with x h h₁ h₂ h₃
    simp only [a,u,W1p.valueL_apply] at h₁ ⊢
    rw [h,Pi.smul_apply,h₁,h₂,Pi.sub_apply,h₃,smul_eq_mul]
  have hpos (n : ℕ) : 0 ≤ W1p.valueL (a n) := by
    rw [← Lp.coeFn_le]
    filter_upwards [hae n,Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Source m)))] with x hx hz
    rw [hx,hz,Pi.zero_apply]
    positivity
  refine ⟨∑' n, a n,fun n => ⟨φ n,?_⟩⟩
  have hle := le_hasSum (W1p.valueL.hasSum ha.hasSum) n (fun i _ => hpos i)
  filter_upwards [(Lp.coeFn_le _ _).mpr hle,hae n] with x hx he using he.symm.trans_le hx

/-- If real Sobolev functions admit traces in mean, every member of
W¹,²₀ has trace zero. Only the existence theorem is used. -/
theorem dls_zero_mean_trace (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) {w : W1p volume Ω 2}
    (hw : w ∈ w1p0Submodule volume Ω 2) :
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0 := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨v,hv⟩ := scaled_errors_dominated hw
  obtain ⟨b,_,hb⟩ := hex v
  have hi (u : W1p volume Ω 2) : IntegrableOn (W1p.valueL u) (Ω : Set (Source m)) :=
    (Lp.memLp _).integrable (by norm_num)
  have hlim := hb.ballAverage (dls_ae_frontier Ω) (hi v)
  filter_upwards [hlim.2,dls_ae_frontier Ω] with y hy hy'
  simp only [Pi.zero_apply,sub_zero]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun r => ha.trans_le (average_nonneg fun _ => abs_nonneg _)
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (b y / ε)
  have hlt : b y < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  obtain ⟨φ,hφ⟩ := hv n
  have hout : y ∉ tsupport φ := by
    intro h
    exact (show y ∉ interior (Ω : Set (Source m)) from hy'.2)
      (show y ∈ interior (Ω : Set (Source m)) from Ω.isOpen.interior_eq.symm ▸ φ.tsupport_subset h)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds hout)
  filter_upwards [hy.eventually (gt_mem_nhds hlt),Ioo_mem_nhdsGT hδ] with r hr hr'
  have hmul : (n : ℝ) * (⨍ x in ball y r ∩ (Ω : Set (Source m)), |W1p.valueL w x|) ≤
      ⨍ x in ball y r ∩ (Ω : Set (Source m)), W1p.valueL v x := by
    rw [setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul,mul_left_comm,← integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
    apply integral_mono_ae (((hi w).mono_set inter_subset_right).abs.const_mul _)
      ((hi v).mono_set inter_subset_right)
    filter_upwards [ae_restrict_mem (isOpen_ball.inter Ω.isOpen).measurableSet,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hφ] with x hx hx'
    have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (hsub (ball_subset_ball hr'.2.le hx.1))
    simpa only [hz,sub_zero] using hx'
  exact lt_of_mul_lt_mul_left (hmul.trans_lt hr) (Nat.cast_nonneg _)

/-- The only kernel direction still needed after scalar existence is
that vanishing boundary values imply approximation by test functions. -/
theorem scalarTraceKernel_of_zero_mem (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω)
    (hzero : ∀ w : W1p volume Ω 2,
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0 →
        w ∈ w1p0Submodule volume Ω 2) : ScalarTraceKernel Ω :=
  fun w => ⟨hzero w,dls_zero_mean_trace hΩ hex⟩

end LeanGeometry.QValued
