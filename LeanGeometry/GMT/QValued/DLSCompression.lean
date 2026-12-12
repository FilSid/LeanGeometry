module

public import LeanGeometry.GMT.QValued.DLSVariationField
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compression toward a multiplicity-Q point

The factor 1−δ+δ‖x‖² in the unit ball is extended by 1 outside the ball.
The extension gives global Lipschitz estimates. Inside the ball the exact
smooth formula gives the sheet derivatives.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m n Q : ℕ}
local notation "X" => Source m
open TopologicalSpace
open scoped RealInnerProductSpace NNReal
attribute [local instance] matchingMetric
local notation "Y" => Source n
local notation "Z" => Sym (Source n) Q
local notation "𝔹" => ball (0:X) 1
local notation "𝒰" => Opens.mk (ball (0:X) 1) isOpen_ball
variable {δ : ℝ}

/-- Radial multiplier, extended by one beyond the unit sphere. -/
@[expose] def dlsCompressionFactor (δ : ℝ) (x : X) : ℝ :=
  1-δ + δ * (min ‖x‖ 1)^2

/-- Apply the homothety with center P to every sheet. -/
@[expose] def dlsCompress (δ : ℝ) (P : Y) (u : X → Z) (x : X) : Z :=
  (u x).map (fun v => P + dlsCompressionFactor δ x • (v-P))

/-- Formal derivative applied to one sheet. -/
@[expose] def dlsCompressionLinear (δ : ℝ) (P : Y) (x : X) (v : Y)
    (A : X →L[ℝ] Y) : X →L[ℝ] Y :=
  dlsCompressionFactor δ x • A + (δ • (2 • innerSL ℝ x)).smulRight (v-P)

theorem dls_compression_factor_range (hδ : δ ∈ Ioo (0:ℝ) 1) (x : X) :
    dlsCompressionFactor δ x ∈ Ioc (0:ℝ) 1 := by
  have hh := pow_le_one₀ (le_min (norm_nonneg x) zero_le_one)
    (min_le_right ‖x‖ (1:ℝ)) (n := 2)
  have ht := hδ.1
  unfold dlsCompressionFactor
  constructor
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hδ.2) (by positivity)
  · nlinarith

private theorem factor_dist (hδ : δ ∈ Ioo (0:ℝ) 1) (x y : X) :
    |dlsCompressionFactor δ x - dlsCompressionFactor δ y| ≤ 2 * dist x y := by
  let b (x : X) := min ‖x‖ (1:ℝ)
  have hl : LipschitzWith 1 b := by
    have hh : LipschitzWith 1 (fun x : X => ‖x‖) :=
      lipschitzWith_one_norm
    simpa using (hh.min (LipschitzWith.const 1))
  have h₁ : |b x - b y| ≤ dist x y := by simpa [Real.dist_eq] using hl.dist_le_mul x y
  have h₂ : |b x + b y| ≤ 2 := by
    have hb (x : X) : b x ∈ Icc (0:ℝ) 1 :=
      ⟨le_min (norm_nonneg _) zero_le_one,min_le_right _ _⟩
    exact abs_le.mpr ⟨by linarith [(hb x).1,(hb y).1],by linarith [(hb x).2,(hb y).2]⟩
  change |1-δ + δ * (b x)^2 - (1-δ + δ * (b y)^2)| ≤ _
  rw [add_sub_add_left_eq_sub,← mul_sub,sq_sub_sq,abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) ((abs_of_pos hδ.1).trans_le hδ.2.le)).trans
    (mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num))

theorem dls_compression_target_short (hδ : δ ∈ Ioo (0:ℝ) 1) (P : Y) (x : X) :
    LipschitzWith 1 (fun v : Y => P + dlsCompressionFactor δ x • (v-P)) := by
  have h := dls_compression_factor_range hδ x
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg h.1.le,dist_sub_right,NNReal.coe_one]
  exact mul_le_mul_of_nonneg_right h.2 dist_nonneg

/-- Compression preserves metric Sobolev membership for all multiplicities. -/
theorem MemMetricSobolev.compress {u : X → Z} (hu : MemMetricSobolev 𝔹 2 u)
    (P : Y) (hδ : δ ∈ Ioo (0:ℝ) 1) : MemMetricSobolev 𝔹 2 (dlsCompress δ P u) := by
  apply hu.map_of_growth (Ω:=𝒰) (K:=1) (C:=2*(1+‖P‖₊)) isBounded_ball (dls_compression_target_short hδ P)
  intro v
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
  simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,NNReal.coe_ofNat,coe_nnNorm]
  have hv : ‖v-P‖ ≤ (1+‖P‖)*(1+‖v‖) :=
    (norm_sub_le v P).trans (by nlinarith [mul_nonneg (norm_nonneg P) (norm_nonneg v)])
  exact (mul_le_mul (factor_dist hδ x y) hv (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem factor_deriv {x : X} (hx : x ∈ 𝔹) (δ : ℝ) :
    HasFDerivAt (dlsCompressionFactor δ) (δ • (2 • innerSL ℝ x)) x := by
  apply ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul δ).const_add (1-δ)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  simp only [dlsCompressionFactor,min_eq_left (show ‖y‖ ≤ 1 by simpa using (mem_ball.mp hy).le)]

/-- The approximate chain rule for the compressed map inside the unit ball. -/
theorem HasApproxQFDerivAt.compress {u : X → Z} {x : X} {b : Fin Q → Y} {L : Fin Q → X →L[ℝ] Y}
    (hu : HasApproxQFDerivAt u b L x) (hx : x ∈ 𝔹) (hδ : δ ∈ Ioo (0:ℝ) 1) (P : Y) :
    HasApproxQFDerivAt (dlsCompress δ P u)
      (fun i => P + dlsCompressionFactor δ x • (b i-P))
      (fun i => dlsCompressionLinear δ P x (b i) (L i)) x := by
  let Ψ (z : X × Y) := P + dlsCompressionFactor δ z.1 • (z.2-P)
  let B := (δ • (2 • innerSL ℝ x))
  let D (i : Fin Q) := dlsCompressionFactor δ x • ContinuousLinearMap.snd ℝ X Y +
    (B.comp (ContinuousLinearMap.fst ℝ X Y)).smulRight (b i-P)
  have hΨ (i : Fin Q) : HasFDerivAt Ψ (D i) (x,b i) := by
    have h₁ := (factor_deriv hx δ).comp (x,b i) (hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,b i)))
    have h₂ := (hasFDerivAt_snd (𝕜:=ℝ) (p:=(x,b i))).sub_const P
    exact (h₁.smul h₂).const_add P
  have hh := hu.map_iff hΨ
  have he (i : Fin Q) : (D i).comp ((ContinuousLinearMap.id ℝ X).prod (L i)) =
      dlsCompressionLinear δ P x (b i) (L i) := by ext; rfl
  simp_rw [he] at hh
  apply hh.mpr
  intro i j hij
  have hij' : b i = b j := by
    have hne := (dls_compression_factor_range hδ x).1.ne'
    have he : b i - P = b j - P := smul_right_injective Y hne (add_left_cancel hij)
    exact sub_left_inj.mp he
  rw [hij',(hasApproxQFDerivAt_iff.mp hu).2.1 i j hij']

end LeanGeometry.QValued
