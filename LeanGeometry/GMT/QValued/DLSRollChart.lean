module

public import LeanGeometry.GMT.QValued.DLSRollStrip
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Pullback through a regular chart of a complex power -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔻" => ball (0:ℂ) 1
local notation "𝒰" => dlsUnitBall ℂ
local notation "μ" => volume.restrict 𝔻

variable {u w : ℂ → ℝ} {v : ℂ}


variable {A : ℂ → ℂ →L[ℝ] ℝ}

private theorem disk_jet (hu : DLSBallGradient u A) :
    ∃ w : W1p volume 𝒰 2, (W1p.value w : ℂ → ℝ) =ᵐ[μ] u ∧
      (fun z => innerSL ℝ (W1p.gradient w z)) =ᵐ[μ] A := by
  let e := Complex.orthonormalBasisOneI
  let G (z : ℂ) := ∑ i, A z (e i) • e i
  have hg : MemLp G 2 μ := by
    refine memLp_finsetSum _ ?_
    intro i _
    exact (hu.2.1 (e i)).smul (memLp_top_const (e i))
  have he (z : ℂ) : innerSL ℝ (G z) = A z := by
    ext v
    have h := congrArg (A z) (e.sum_repr' v)
    rw [map_sum] at h
    rw [innerSL_apply_apply]
    unfold G
    rw [sum_inner,← h]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_smul_left,map_smul,smul_eq_mul,mul_comm]
  have hd : HasWeakFDerivOn volume 𝒰 (hu.1.toLp u)
      (fun z => innerSL ℝ (hg.toLp G z)) := by
    refine (hu.2.2.congr_ae hu.1.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg.coeFn_toLp] with z hz
    rw [hz,he]
  refine ⟨W1p.mk _ _ hd,?_,?_⟩
  · rw [W1p.value_mk]; exact hu.1.coeFn_toLp
  · simp only [W1p.gradient_mk]
    filter_upwards [hg.coeFn_toLp] with z hz
    rw [hz,he]

theorem dlsPower_chart (hP : 0 < P) {z : ℂ} (hz : z ∈ 𝔻) (hne : z ≠ 0) :
    ∃ (U : Opens ℂ) (L c : ℝ), z ∈ (U : Set ℂ) ∧
      InjOn (fun y => y^P) (U : Set ℂ) ∧ MapsTo (fun y => y^P) (U : Set ℂ) 𝔻 ∧
      (∀ y ∈ (U : Set ℂ), ‖fderiv ℝ (fun x : ℂ => x^P) y‖ ≤ L) ∧
      0 < c ∧ ∀ y ∈ (U : Set ℂ), c ≤ |(fderiv ℝ (fun x : ℂ => x^P) y).det| := by
  let Φ (x : ℂ) := x^P
  have hΦ : ContDiff ℝ 1 Φ := by unfold Φ; fun_prop
  have hd : (P:ℂ) * z^(P-1) ≠ 0 := mul_ne_zero (by exact_mod_cast hP.ne') (pow_ne_zero _ hne)
  have hi := (hasStrictDerivAt_pow P z).eventually_left_inverse hd
  have hm : Φ z ∈ 𝔻 := by
    rw [mem_ball,dist_zero_right] at hz ⊢
    rw [show Φ z = z^P from rfl,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hP.ne'
  let L := ‖fderiv ℝ Φ z‖ + 1
  let c := ‖(P:ℂ)*z^(P-1)‖^2 / 2
  have hc : 0 < c := by unfold c; positivity
  have hl := ((hΦ.continuous_fderiv one_ne_zero).norm.continuousAt (x:=z)).eventually
    (gt_mem_nhds (show ‖fderiv ℝ Φ z‖ < L from lt_add_one _))
  have hd' : Continuous (fun x : ℂ => ‖(P:ℂ)*x^(P-1)‖^2) := by fun_prop
  have hc' := (hd'.continuousAt (x:=z)).eventually
    (lt_mem_nhds (show c < ‖(P:ℂ)*z^(P-1)‖^2 from half_lt_self (by positivity)))
  have ht := hΦ.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hm)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hi.and (hl.and hc')))
  refine ⟨⟨ball z r,isOpen_ball⟩,L,c,mem_ball_self hr,?_,fun _ hy => (hs hy).1,
    fun _ hy => (hs hy).2.2.1.le,hc,?_⟩
  · intro x hx y hy he
    change x^P = y^P at he
    exact (hs hx).2.1.symm.trans (by rw [he]; exact (hs hy).2.1)
  intro x hx
  rw [(dlsPower_hasFDerivAt P x).fderiv,dlsPowerDifferential_det,abs_of_nonneg (sq_nonneg _)]
  exact (hs hx).2.2.2.le

theorem dlsPower_local_line (hP : 0 < P) (hu : DLSBallGradient u A)
    (v : ℂ) {z : ℂ} (hz : z ∈ 𝔻) (hne : z ≠ 0) :
    ∃ U : Opens ℂ, z ∈ (U : Set ℂ) ∧ HasWeakLineDerivOn volume U
      (fun x => u (x^P)) (fun x => A (x^P) (dlsPowerDifferential P x v)) v := by
  obtain ⟨U,L,c,hm,hi,ht,hL,hc,hd⟩ := dlsPower_chart hP hz hne
  obtain ⟨w,hw,hg⟩ := disk_jet hu
  let Φ (x : ℂ) := x^P
  have hΦ : DifferentiableOn ℝ Φ (U : Set ℂ) := by unfold Φ;fun_prop
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen
    hΦ hi ht hc hd
  have hq : QuasiMeasurePreserving Φ (volume.restrict (U : Set ℂ)) μ :=
    ⟨by unfold Φ; fun_prop,Measure.absolutelyContinuous_of_le_smul hmap⟩
  let w' := W1p.compL Φ ENNReal.ofNat_ne_top hΦ hi (V:=𝒰) ht hL hc hd w
  have hw' := (W1p.value_compL_ae Φ ENNReal.ofNat_ne_top hΦ hi ht hL hc hd w).trans (hq.ae hw)
  refine ⟨U,hm,(((W1p.hasWeakFDerivOn w').hasWeakLineDerivOn v).congr_ae hw').congr_ae_deriv ?_⟩
  filter_upwards [W1p.gradient_compL_ae Φ ENNReal.ofNat_ne_top hΦ hi ht hL hc hd w,hq.ae hg]
    with x hx hx'
  change innerSL ℝ (W1p.gradient w' x) v = _
  change W1p.gradient w' x = _ at hx
  change innerSL ℝ (W1p.gradient w (x^P)) = _ at hx'
  rw [hx,innerSL_apply_apply,ContinuousLinearMap.adjoint_inner_left]
  unfold Φ
  rw [(dlsPower_hasFDerivAt P x).fderiv,← innerSL_apply_apply,hx']

end LeanGeometry.QValued
