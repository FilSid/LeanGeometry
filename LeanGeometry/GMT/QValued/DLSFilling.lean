module

public import LeanGeometry.GMT.QValued.DLSQuadraticFilling
import LeanGeometry.GMT.QValued.DLSMetricTraceAll
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSComplexFilling
import LeanGeometry.GMT.QValued.DLSJoin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# DLS Corollary 2.16

The quadratic radial damping gives the Sobolev filling directly, including
in dimension two. The Poincaré center then gives the energy-only form.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n N Q : ℕ} {a R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Y" => Source N
local notation "Z" => Sym (Source n) Q
variable {x : Source (d+1)} {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}
local notation "𝔹" => ball (0:X) 1

private theorem filling_trace {ξ : Z → Y} {ρ : Y → Z} (hξ : LipschitzWith 1 ξ)
    {K : ℝ≥0} (hρ : LipschitzWith K ρ) (hleft : Function.LeftInverse ρ ξ)
    (hg : MemSphereSobolev 2 g) (T : Z) (hu : MemMetricSobolev 𝔹 2 (ρ ∘ dlsQuadraticFill ξ T g)) :
    HasSobolevTrace ⟨𝔹,isOpen_ball⟩ (ρ ∘ dlsQuadraticFill ξ T g) (g ∘ dlsDirection 0) := by
  rw [← hasSobolevTraceAt_two]
  apply (hasSobolevTraceAt_iff_density (IsDLSLipschitzDomain.ball (n := d) 0 1)
    isBounded_ball hu).mpr
  apply dls_ae_boundary_of_spheres 0 one_pos
  filter_upwards [(IsDLSShell.ball (0:X) one_pos).radial_density one_pos (Or.inr rfl) hg]
    with θ hθ
  rw [Function.comp_apply,dls_direction_polar _ one_pos θ]
  let l := dlsInteriorDensity ⟨𝔹,isOpen_ball⟩ (0 + (1:ℝ) • θ.val)
  have ht : Tendsto (fun y : X => ‖y‖^2) l (𝓝 1) := by
    have hc : Continuous (fun y : X => ‖y‖^2) := by fun_prop
    have hh := hc.continuousAt.tendsto.mono_left
      (dlsInteriorDensity_le_nhds ⟨𝔹,isOpen_ball⟩ (0 + (1:ℝ) • θ.val))
    simpa [l] using hh
  have h₃ : Tendsto (fun _ : X => ξ T) l (𝓝 (ξ T)) := tendsto_const_nhds
  have hv := (hξ.continuous.continuousAt.tendsto.comp hθ).sub h₃
  have he := hρ.continuous.continuousAt.tendsto.comp (h₃.add (ht.smul hv))
  rw [one_smul, add_sub_cancel, hleft] at he
  exact he

private theorem fill_sum_bound {K : ℝ≥0} {P : Fin (d+1) → Y} {B : Fin (d+1) → ℝ}
    {M : ℝ} (he : ∀ j, ‖P j‖ ≤ B j + 2*M) :
    ∑ j, ((K:ℝ) * ‖P j‖)^2 ≤ 8 * (K:ℝ)^2 *
      ((∑ j, B j ^ 2) + ((d+1:ℕ):ℝ) * M^2) := by
  have h (j : Fin (d+1)) : ((K:ℝ) * ‖P j‖)^2 ≤ 8 * (K:ℝ)^2 * (B j^2 + M^2) := by
    rw [mul_pow,mul_comm 8,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (he j) 2).trans ?_
    nlinarith [sq_nonneg (B j - 2*M),sq_nonneg (B j)]
  apply (Finset.sum_le_sum fun j _ => h j).trans_eq
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

private theorem fill_integral {W : S → ℝ} (hw : Integrable W σ) :
    (∫ x in 𝔹, 8 * W (dlsDirection 0 x)) =
      8 / ((d+1:ℕ):ℝ) * ∫ θ : S, W θ ∂σ := by
  have h := IsDLSShell.ball (0:X) (R:=1) one_pos
  have hi : IntegrableOn (fun x => 8 * W (dlsDirection 0 x)) 𝔹 :=
    h.integrable_product (w := fun _ => 8)
      (((continuous_pow _).mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self) hw
  rw [h.integral_spheres hi]
  have he : (∫ t in Ioo (0:ℝ) 1, t^d) = 1 / ((d+1:ℕ):ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
      integral_pow,zero_pow (Nat.succ_ne_zero _),one_pow,sub_zero,Nat.cast_add,Nat.cast_one]
  rw [show (8:ℝ)/((d+1:ℕ):ℝ) = 8 * (1/((d+1:ℕ):ℝ)) by ring,← he,mul_assoc,
    ← integral_mul_const, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [dls_direction_polar _ ht.1,Nat.add_sub_cancel,integral_const_mul]
  ring

/-- Filling for any selected center T in the configuration space. -/
theorem dls_filling_center (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : S → Sym (Source n) Q) (G : ℝ),
      HasSphereDirichletEnergy 1 g G → ∀ T,
      ∃ (h : X → Sym (Source n) Q) (D : ℝ), HasDirichletEnergy 𝔹 h D ∧
        HasSobolevTrace ⟨𝔹,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧
        D ≤ C * G + C * ∫ θ : S, matchingDist (g θ) T ^ 2 ∂σ := by
  obtain ⟨N,K,ξ,ρ,hξ,hρ,hleft⟩ := dls_lipschitz_inverse Q n
  refine ⟨8 * (K:ℝ)^2 + 1,by positivity,fun g G hg T => ?_⟩
  obtain ⟨hg,b,hb,rfl⟩ := hg
  obtain ⟨P,hP,he⟩ := dls_quadratic_gradient hd hξ T hb.1
  have hbound := hP.retract isBounded_ball hρ
  have hmem := hbound.memMetric one_le_two
  obtain ⟨D,hD,-⟩ := hmem.existsUnique_dirichletEnergy isOpen_ball isBounded_ball
  refine ⟨_,D,hD,filling_trace hξ hρ hleft hg T hmem,(hD.le_bound_integral hbound).trans ?_⟩
  let m := ((d+1:ℕ):ℝ)
  let W (θ : S) := (K:ℝ)^2 * ((∑ j, b j θ ^ 2) + m * matchingDist (g θ) T ^ 2)
  have hi := integrable_finsetSum Finset.univ fun j _ => (hb.1.1 j).1.integrable_sq
  have hj := (hb.1.2 T).1.integrable_sq
  have hw : Integrable W σ := (hi.add (hj.const_mul m)).const_mul _
  have hwr := (dls_radial_locallyIntegrable (0:X) hw).integrableOn_isCompact
    (isCompact_closedBall 0 1)
  have hi' : IntegrableOn (fun y => 8 * W (dlsDirection 0 y)) 𝔹 :=
    Integrable.const_mul (hwr.mono_set ball_subset_closedBall) _
  refine (integral_mono_ae (integrable_finsetSum _ (fun j _ => (hbound.1 j).1.integrable_sq))
    hi' ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr he] with y hy
    exact (fill_sum_bound (K := K) (P := fun j => P j y)
      (B := fun j => b j (dlsDirection 0 y)) hy).trans_eq (mul_assoc _ _ _)
  erw [fill_integral hw]
  unfold W
  rw [integral_const_mul,integral_add hi (hj.const_mul m),integral_const_mul]
  simp only [one_pow,div_one,one_mul]
  have h₁ : 1 ≤ m := by unfold m; exact_mod_cast Nat.le_add_left 1 d
  have h₂ : 0 ≤ ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₃ : 0 ≤ ∫ θ : S, matchingDist (g θ) T ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  change 8 / m * _ ≤ _
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ h₂
    exact (mul_le_mul_of_nonneg_right (div_le_self (by norm_num : (0:ℝ) ≤ 8) h₁)
      (sq_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
  · apply mul_le_mul_of_nonneg_right _ h₃
    rw [mul_right_comm,div_mul_cancel₀ _ (by linarith : m ≠ 0)]
    exact le_add_of_nonneg_right zero_le_one

/-- DLS Corollary 2.16, with the multiple origin as the center. -/
theorem dls_corollary_2_16 (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : S → Sym (Source n) Q) (G : ℝ),
      HasSphereDirichletEnergy 1 g G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ), HasDirichletEnergy 𝔹 h D ∧
        HasSobolevTrace ⟨𝔹,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧
        D ≤ C * G + C * ∫ θ : S, matchingDist (g θ) (Sym.replicate Q 0) ^ 2 ∂σ := by
  obtain ⟨C,hC,h⟩ := dls_filling_center hd Q n
  exact ⟨C,hC,fun g G hg => h g G hg (Sym.replicate Q 0)⟩

end LeanGeometry.QValued
