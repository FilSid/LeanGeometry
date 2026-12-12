module

public import LeanGeometry.GMT.QValued.DLSCompressionSheet
public import LeanGeometry.GMT.QValued.DLSRadialNormal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Competitor energy in the small-diameter case of DLS Proposition 3.10

The tangential energy decreases to first order in δ while the radial cost
is quadratic. A spherical second-moment bound suffices.
-/

public section

noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m n Q : ℕ} [NeZero m]
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
open TopologicalSpace
open scoped RealInnerProductSpace NNReal
attribute [local instance] matchingMetric
local notation "Y" => Source n
local notation "Z" => Sym (Source n) Q
local notation "𝔹" => ball (0:X) 1
local notation "𝒰" => Opens.mk (ball (0:X) 1) isOpen_ball
local notation "μB" => volume.restrict (ball (0:X) 1)
variable {g : sphere (0:Source m) 1 → Sym (Source n) Q}
    {A : Source m → Fin Q → Source n}
    {L : Source m → Fin Q → Source m →L[ℝ] Source n}
variable {δ G : ℝ}

/-- Integration of a lifted function over the unit ball. -/
theorem dls_integral_direction {W : S → ℝ} (hW : Integrable W σ) :
    IntegrableOn (fun x => W (dlsDirection 0 x)) 𝔹 ∧
    (∫ x in 𝔹, W (dlsDirection 0 x)) = 1/(m:ℝ) * ∫ θ : S, W θ ∂σ := by
  have h := IsDLSShell.ball (0:X) one_pos
  have hi : IntegrableOn (fun x => W (dlsDirection 0 x)) 𝔹 := by
    simpa only [one_mul] using h.integrable_product (w:=fun _ => 1)
      ((show Continuous fun t : ℝ => t^(m-1) * 1 by fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) hW
  have hh : (∫ t in Ioo (0:ℝ) 1, t^(m-1)) = 1/(m:ℝ) := by
    have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
      integral_pow,zero_pow (Nat.succ_ne_zero _),one_pow,sub_zero,Nat.cast_sub hm]
    norm_num
  refine ⟨hi,?_⟩
  rw [h.integral_spheres hi,← hh,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [dls_direction_polar _ ht.1]

omit [NeZero m] in
private theorem factor_bound (hδ : δ ∈ Ioo (0:ℝ) 1) {x : X} (hx : x ∈ 𝔹)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ≤ (dist x 0)⁻¹^2 * c) :
    dlsCompressionFactor δ x ^ 2 * a ≤ (1-δ)*a + δ*c := by
  have h₁ := dls_compression_factor_range hδ x
  have h₂ : ‖x‖^2 * a ≤ c := by
    rw [dist_zero_right] at h
    by_cases hx' : ‖x‖ = 0
    · simpa only [hx',zero_pow (by decide : 2 ≠ 0),zero_mul] using hc
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖)).trans_eq
    field_simp
  refine (mul_le_mul_of_nonneg_right (pow_le_of_le_one h₁.1.le h₁.2 (by decide : 2 ≠ 0)) ha).trans ?_
  rw [dlsCompressionFactor,min_eq_left (by simpa using (mem_ball.mp hx).le),add_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hδ.1.le)

omit [NeZero m] in
private theorem sheet_bound (hδ : δ ∈ Ioo (0:ℝ) 1) (P : Y)
    {x : X} (hx : x ∈ 𝔹) {A : Fin Q → Y} {L : Fin Q → X →L[ℝ] Y}
    (hz : ∀ i, L i x = 0) {c : ℝ} (hc : 0 ≤ c)
    (h : dlsSheetEnergy L ≤ (dist x 0)⁻¹^2 * c) :
    dlsSheetEnergy (fun i => dlsCompressionLinear δ P x (A i) (L i)) ≤
      (1-δ)*dlsSheetEnergy L + δ*c +
      (4*δ^2) * matchingDist (unorderedTuple A) (Sym.replicate Q P)^2 := by
  rw [dls_compression_sheet _ _ _ _ hz]
  refine add_le_add (factor_bound hδ hx (dlsSheetEnergy_nonneg _) hc h) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (by simpa using (mem_ball.mp hx).le))) (sq_nonneg _)


/-- A first-order gain over the homogeneous competitor and a quadratic cost
proportional to the squared distance from the chosen multiple point. -/
theorem HasSphereDirichletEnergy.compression (hm : 3 ≤ m) (hG : HasSphereDirichletEnergy 1 g G)
    (P : Y) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ∃ D, HasDirichletEnergy 𝔹 (dlsCompress δ P (g ∘ dlsDirection 0)) D ∧
      D ≤ ((1-δ)*(1/((m:ℝ)-2)) + δ*(1/(m:ℝ))) * G +
        4*δ^2*(1/(m:ℝ)) * ∫ θ : S, matchingDist (g θ) (Sym.replicate Q P)^2 ∂σ := by
  have h := hG.radial_exact hm 0
  obtain ⟨c,A,L,hc,hd,hi,he⟩ := dls_proposition_2_17 (Ω:=𝒰) isBounded_ball h.1
  have hz := dls_radial_normal_zero hm hG (A:=A) (L:=L) (hd.mono fun _ hx => hx.1)
  have hv := h.1.compress P hδ
  let A' (x : X) (i : Fin Q) := P + dlsCompressionFactor δ x • (A x i-P)
  let L' (x : X) (i : Fin Q) := dlsCompressionLinear δ P x (A x i) (L x i)
  have hd' : ∀ᵐ x ∂μB, HasApproxQFDerivAt (dlsCompress δ P (g ∘ dlsDirection 0)) (A' x) (L' x) x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,hd] with x hx hx'
    exact hx'.1.compress hx hδ P
  obtain ⟨hi',he'⟩ := dls_dirichlet_of_approx (Ω:=𝒰) isBounded_ball hv hd'
  refine ⟨_,he',?_⟩
  obtain ⟨_,b,hb,hG⟩ := hG
  simp only [one_pow,div_one,one_mul] at hG
  have hrad := hb.1.radial (by omega) (IsDLSShell.ball (0:X) one_pos) (Or.inl hm)
  let T := Sym.replicate Q P
  obtain ⟨hi₁,he₁⟩ := dls_integral_direction
    (W:=fun θ => ∑ j, b j θ ^ 2) (integrable_finsetSum _ fun j _ => (hb.1.1 j).1.integrable_sq)
  obtain ⟨hi₂,he₂⟩ := dls_integral_direction (W:=fun θ => matchingDist (g θ) T ^ 2)
    (hb.1.2 T).1.integrable_sq
  have hi₀ : Integrable (fun x => (1-δ)*dlsSheetEnergy (L x)) μB := Integrable.const_mul hi _
  have hi₃ := Integrable.const_mul hi₁ δ
  have hi₄ := Integrable.const_mul hi₂ (4*δ^2)
  refine (integral_mono_ae hi' ((hi₀.fun_add hi₃).fun_add hi₄) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball,hd,hz,ae_all_iff.mpr (hc.2 _ hrad),
      ae_all_iff.mpr fun j => (hc.1.1 j).2] with x hx hx' hz' hle hpos
    change dlsSheetEnergy (L' x) ≤ (1-δ)*dlsSheetEnergy (L x) + δ*(∑ j, b j (dlsDirection 0 x)^2)
      + 4*δ^2 * matchingDist ((g ∘ dlsDirection 0) x) T^2
    rw [(hasApproxQFDerivAt_iff.mp hx'.1).1]
    apply sheet_bound hδ P hx hz' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    unfold dlsSheetEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← hx'.2 j,← mul_pow]
    exact pow_le_pow_left₀ (hpos j) (hle j) _
  · have he₀ : (∫ x in 𝔹, dlsSheetEnergy (L x)) = 1 / ((m:ℝ) - 2) * G := he.unique h
    erw [integral_add (hi₀.fun_add hi₃) hi₄,integral_add hi₀ hi₃,
      integral_const_mul,integral_const_mul,integral_const_mul,he₀,he₁,he₂,← hG]
    unfold T
    ring

end LeanGeometry.QValued
