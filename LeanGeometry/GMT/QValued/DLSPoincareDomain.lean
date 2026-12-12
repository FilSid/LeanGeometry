module

public import LeanGeometry.GMT.QValued.DLSExtrinsic
public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
import LeanGeometry.GMT.QValued.DLSIntrinsicPoincare
import LeanGeometry.GMT.QValued.DLSPoincareScalar
import LeanGeometry.GMT.QValued.DLSProbeSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# DLS 2.12 / 4.9 on bounded connected Lipschitz domains in Euclidean space

Distance probes and a finite net in the target give (2.11) and (4.16)
with the intrinsic gradient and a center in the Q-valued space. The first
estimate also works with arbitrary common Sobolev bounds. The last
estimate selects the least bounds from Definition 0.5 and uses the exponent p* = mp/(m-p).
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric TopologicalSpace TauCeti
open scoped NNReal ENNReal Topology
attribute [local instance] matchingMetric

variable {m Q n : ℕ} {E : Type*} [NormedAddCommGroup E] {Ω : Opens (Source m)}
    {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ} {p : ℝ≥0∞}

/-- The Euclidean size of a family of common partial bounds belongs to Lᵖ. -/
theorem IsSobolevBound.memLp_gradientSize (hf : IsSobolevBound Ω p f b) :
    MemLp (dlsGradientSize b) p (volume.restrict (Ω : Set (Source m))) := by
  let v (x : Source m) : Source m := WithLp.toLp 2 (fun j => b j x)
  have hv : MemLp v p (volume.restrict (Ω : Set (Source m))) :=
    MemLp.of_eval_piLp (fun j => (hf.1 j).1)
  have he : dlsGradientSize b = fun x => ‖v x‖ := by
    funext x
    simp [dlsGradientSize,EuclideanSpace.norm_eq,v]
  rw [he]
  exact hv.norm

/-- A nonexpanding real test of a Q-valued Sobolev map has scalar gradient
norm controlled by the Lᵖ norm of its intrinsic bounds. -/
theorem IsSobolevBound.lipschitz_w1p_estimate [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (1 ≤ p)] (hf : IsSobolevBound Ω p f b)
    (hb : Bornology.IsBounded (Ω : Set (Source m))) {φ : Sym E Q → ℝ} (hφ : LipschitzWith 1 φ) :
    ∃ w : W1p volume Ω p,
      (W1p.value w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] (fun x => φ (f x)) ∧
      ‖W1p.gradient w‖ ≤ (eLpNorm (dlsGradientSize b) p
        (volume.restrict (Ω : Set (Source m)))).toReal := by
  have hu := hf.lipschitz_test Fact.out hb hφ
  choose g hg hd he using hu.2
  obtain ⟨w,hw,hg'⟩ := dls_w1p_of_weak_partials_all (Ω := Ω) hu.1 hg hd
  rw [W1p.valueL_apply] at hw
  refine ⟨w,hw,?_⟩
  rw [← Lp.norm_toLp _ hf.memLp_gradientSize]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ae_all_iff.mpr hg',ae_all_iff.mpr he,hf.memLp_gradientSize.coeFn_toLp]
    with x hx hle hsize
  rw [hsize,Real.norm_of_nonneg (show 0 ≤ dlsGradientSize b x from Real.sqrt_nonneg _),
    EuclideanSpace.norm_eq,dlsGradientSize]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  rw [hx j,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [NNReal.coe_one,one_mul] using hle j) 2

section Domain
variable {d : ℕ} {U : Opens (Source (d+1))} {r q : ℝ≥0}
local notation "X" => Source (d+1)
local notation "μ" => volume.restrict (U : Set X)

/-- The Q-valued Poincaré–Sobolev inequality for all exponents in the
Sobolev range, with a uniform constant for all maps and all their bounds. -/
theorem dls_poincare_domain (Q n : ℕ) [NeZero Q] [NeZero n]
    (hb : Bornology.IsBounded (U : Set X)) (hc : IsConnected (U : Set X))
    (h : IsDLSLipschitzDomain U) (hr : 1 ≤ r) (hm : r ≤ ↑(d+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (r : ℝ)⁻¹ - ((d+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : X → Sym (Source n) Q) (b : Fin (d+1) → X → ℝ),
      IsSobolevBound U r f b → ∃ T, MemLp (fun x => matchingDist (f x) T) q μ ∧
      (eLpNorm (fun x => matchingDist (f x) T) q μ).toReal ≤
        C * (eLpNorm (dlsGradientSize b) r μ).toReal := by
  let : Fact (1 ≤ (r : ℝ≥0∞)) := ⟨by exact_mod_cast hr⟩
  obtain ⟨D,hD,hd⟩ := dls_scalar_poincare hb hc h.charts hm hq hsub
  obtain ⟨K,hK,hnet⟩ := dls_intrinsic_poincare_of_probes n Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine ⟨K * D,mul_nonneg hK.le hD,fun f b hf => ?_⟩
  let B := D * (eLpNorm (dlsGradientSize b) r μ).toReal
  have hp (T : Sym (Source n) Q) : MemLp (fun x => dist (f x) T) q μ ∧
      ∃ c : ℝ, lpNorm (fun x => dist (f x) T - c) q μ ≤ B := by
    obtain ⟨w,hw,hgrad⟩ := hf.lipschitz_w1p_estimate hb (LipschitzWith.dist_left T)
    obtain ⟨c,hm',hl⟩ := hd w
    have he : (fun x => W1p.value w x - c) =ᵐ[μ] fun x => dist (f x) T - c :=
      hw.mono (fun _ hx => congrArg (· - c) hx)
    refine ⟨?_,c,?_⟩
    · exact ((hm'.ae_eq he).add (memLp_const c)).ae_eq
        (.of_forall fun x => sub_add_cancel (dist (f x) T) c)
    · rw [← toReal_eLpNorm,← eLpNorm_congr_ae he]
      exact hl.trans (mul_le_mul_of_nonneg_left hgrad hD)
  obtain ⟨T,hT⟩ := hnet μ q (by exact_mod_cast hq) f (fun T => (hp T).1) B
    (mul_nonneg hD ENNReal.toReal_nonneg) (fun T => (hp T).2)
  rw [← toReal_eLpNorm] at hT
  exact ⟨T,(hp T).1,by rw [mul_assoc]; exact hT⟩


/-- The critical exponent p* = mp/(m-p), to be used for 1 ≤ p < m. -/
@[expose] def dlsSobolevExponent (m : ℕ) (p : ℝ≥0) : ℝ≥0 := m * p / (m - p)

theorem dlsSobolevExponent_spec {m : ℕ} (hr : 1 ≤ r) (hm : r < ↑m) :
    1 ≤ dlsSobolevExponent m r ∧
    (r : ℝ)⁻¹ - (m : ℝ)⁻¹ = (dlsSobolevExponent m r : ℝ)⁻¹ := by
  unfold dlsSobolevExponent
  refine ⟨(one_le_div₀ (tsub_pos_of_lt hm)).mpr
    ((tsub_le_self).trans (le_mul_of_one_le_right (by positivity) hr)),?_⟩
  have hr' : 0 < (r : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le hr)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr).trans hm
  rw [NNReal.coe_div,NNReal.coe_sub hm.le,NNReal.coe_mul,NNReal.coe_natCast,inv_div]
  field_simp

/-- Propositions 2.12 and 4.9, equations (2.11) and (4.16), on a connected
bounded Lipschitz open set in ℝᵐ with the intrinsic least partial bounds. -/
theorem dls_proposition_2_12_euclidean (Q n : ℕ) [NeZero Q] [NeZero n]
    (hb : Bornology.IsBounded (U : Set X)) (hc : IsConnected (U : Set X))
    (h : IsDLSLipschitzDomain U) (hr : 1 ≤ r) (hm : r < ↑(d+1 : ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → Sym (Source n) Q, MemMetricSobolev U r f →
      ∃ b, IsLeastSobolevBound U r f b ∧ MemLp (dlsGradientSize b) r μ ∧
        ∃ T, MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent (d+1) r) μ ∧
        (eLpNorm (fun x => matchingDist (f x) T) (dlsSobolevExponent (d+1) r) μ).toReal ≤
          C * (eLpNorm (dlsGradientSize b) r μ).toReal := by
  obtain ⟨hq,hsub⟩ := dlsSobolevExponent_spec hr hm
  obtain ⟨C,hC,he⟩ := dls_poincare_domain Q n hb hc h hr hm.le hq hsub.le
  refine ⟨C,hC,fun f hf => ?_⟩
  obtain ⟨b,hb'⟩ := hf.exists_least_bound U.isOpen hb
  exact ⟨b,hb',hb'.1.memLp_gradientSize,he f b hb'.1⟩

end Domain
end LeanGeometry.QValued
