module

public import LeanGeometry.Bridges.Kahler.EquivariantVolumeInvariantVariance
import LeanGeometry.Analysis.RescaledPotentialGrowthLaplace
import LeanGeometry.Analysis.RescaledPotentialGrowthMoments
import LeanGeometry.Bridges.Kahler.EquivariantVolumeFlow
import LeanGeometry.Bridges.Kahler.EquivariantVolumePrimitive
import LeanGeometry.Bridges.Kahler.ShrinkerLaplace
import LeanGeometry.Geometry.Kahler.RescaledPrimitive
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The variance bound for the proper limit of a shrinker potential

At each finite time the smooth observable and the potential defining
the weight differ. Monotonicity gives an integrable common bound for
the moments. Taking their limits preserves the variance inequality
without any spatial differentiability assumption on the limit.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA MeasureTheory Filter Set Real
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal

private theorem weighted_variance {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (F : X → ℝ)
    (hF : Integrable F μ) (hF₂ : Integrable (fun x ↦ F x ^ 2) μ) {v : ℝ} (hv : 0 < v)
    (h : (∫ x, (F x - (∫ y, F y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ ∫ x, F x / v ∂μ) :
    v * (μ.real univ * (∫ x, F x ^ 2 ∂μ) - (∫ x, F x ∂μ) ^ 2) ≤
      μ.real univ * ∫ x, F x ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  let : NeZero μ := ⟨hμ⟩
  have hm : 0 < μ.real univ := measureReal_univ_pos
  let m := (∫ x, F x ∂μ) / μ.real univ
  have hid : (∫ x, (F x - m) ^ 2 ∂μ) =
      (∫ x, F x ^ 2 ∂μ) - (2 * m) * (∫ x, F x ∂μ) + μ.real univ * m ^ 2 := by
    have he (x : X) : (F x - m) ^ 2 = F x ^ 2 - (2 * m) * F x + m ^ 2 := by ring
    simp only [he]
    have hi : Integrable (fun x ↦ F x ^ 2 - (2 * m) * F x) μ := hF₂.sub (hF.const_mul _)
    rw [integral_add hi (integrable_const (m ^ 2)),
      integral_sub hF₂ (hF.const_mul (2 * m)), integral_const_mul, integral_const, smul_eq_mul]
  have hmul : μ.real univ * (∫ x, (F x - m) ^ 2 ∂μ) =
      μ.real univ * (∫ x, F x ^ 2 ∂μ) - (∫ x, F x ∂μ) ^ 2 := by
    rw [hid]
    unfold m
    field_simp
    ring
  rw [integral_div] at h
  rw [← hmul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hv).mp h) hm.le

private theorem variance_with_density {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure ν] (F M : X → ℝ) (hM : Measurable M)
    (hF : Integrable F ν) (hF₂ : Integrable (fun x ↦ F x ^ 2) ν) {v : ℝ} (hv : 0 < v)
    (he : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (exp (-v * M x))))
    (h : (∫ x, (F x - (∫ y, F y ∂ν) / ν.real univ) ^ 2 ∂ν) ≤ ∫ x, F x / v ∂ν) :
    v * ((∫ x, exp (-v * M x) ∂μ) * (∫ x, F x ^ 2 * exp (-v * M x) ∂μ) -
      (∫ x, F x * exp (-v * M x) ∂μ) ^ 2) ≤
      (∫ x, exp (-v * M x) ∂μ) * ∫ x, F x * exp (-v * M x) ∂μ := by
  have hi (g : X → ℝ) : (∫ x, g x ∂ν) = ∫ x, g x * exp (-v * M x) ∂μ := by
    rw [he, integral_withDensity_eq_integral_toReal_smul
      (hM.const_mul (-v)).exp.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, mul_comm]
  have hmass := hi (fun _ ↦ 1)
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at hmass
  rw [← hmass, ← hi (fun x ↦ F x ^ 2), ← hi F]
  exact weighted_variance F hF hF₂ hv h

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "μ(" a "," h ")" =>
    riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem finite_variance (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (G : X → ℝ) (hG : IsCompact {x | G x ≤ 1})
    (hscale : ∀ t x, G (Φ t x) = exp (2 * a * t) * G x)
    {s v : ℝ} (hss : 0 ≤ s) (hv : 0 < v) (hvs : 2 * v * exp (-2 * a * s) ≤ 1)
    (U F : FunR)
    (hU : ∀ x, U x = 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (hF : ∀ x, F x = exp (-2 * a * s) * (f (Φ s x) + b)) :
    let μ := μ(w,hs.positive)
    let M (x : X) := 2 * exp (-2 * a * s) * (f x + b) + a * U x
    v * ((∫ x, exp (-v * M x) ∂μ) * (∫ x, F x ^ 2 * exp (-v * M x) ∂μ) -
      (∫ x, F x * exp (-v * M x) ∂μ) ^ 2) ≤
      (∫ x, exp (-v * M x) ∂μ) * ∫ x, F x * exp (-v * M x) ∂μ := by
  intro μ M
  let hw := hs.positive
  let S : FunC := ⟨fun x ↦ (F x : ℂ), Complex.ofRealCLM.contDiff.comp_contMDiff F.contMDiff⟩
  have hS (x : X) : S x = (F x : ℂ) := rfl
  let B : FunR := (2 * exp (-2 * a * s)) • (f + ContMDiffMap.const b) + a • U
  let ν := hw.measureOfVolume (scaleVolume hw.volume ((-v) • B))
  have hR₀ := hw.scalar_nonneg_of_ricci_nonneg hR
  obtain ⟨hfinite,hLp,hcost,-⟩ := hs.rescaled_tilt_moments hR₀ b hen Φ hγ hss hv U F S hU hF hS
  let : IsFiniteMeasure ν := hfinite
  have hh := hs.variance_rescaled_tilt_le hR b hen Φ hγ hreg G hG hscale hss hv hvs U F S hU hF hS
  have hi : Integrable (F : X → ℝ) ν := by
    simpa only [div_mul_cancel₀ _ hv.ne'] using hcost.mul_const v
  have hi₂ : Integrable (fun x ↦ F x ^ 2) ν := by
    have h := (memLp_two_iff_integrable_sq_norm S.contMDiff.continuous.aestronglyMeasurable).mp hLp
    simpa only [hS, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  have he : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (exp (-v * M x))) := by
    rw [show ν = _ from hw.measureOfVolume_scaleVolume hw.volume ((-v) • B),
      hw.measureOfVolume_volume]
    rfl
  refine variance_with_density F M B.contMDiff.continuous.measurable hi hi₂ hv he ?_
  change (∫ x, ‖(F x : ℂ) - (∫ y, (F y : ℂ) ∂ν) / (ν.real univ : ℂ)‖ ^ 2 ∂ν) ≤
    ∫ x, F x / v ∂ν at hh
  simpa only [integral_complex_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] using hh

/-- For every positive rate the moments of the homogeneous proper limit
satisfy the variance inequality used for Laplace concavity. -/
theorem variance_rescaled_limit_le (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (G : X → ℝ) (hproper : IsProperMap G)
    (hlim : ∀ x, Tendsto (fun s ↦ exp (-2 * a * s) * (f (Φ s x) + b)) atTop (𝓝 (G x)))
    (hn : ∀ x, 0 ≤ G x) (hscale : ∀ t x, G (Φ t x) = exp (2 * a * t) * G x)
    (hratio : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ x, M ≤ f x + b → |G x / (f x + b) - 1| ≤ ε)
    (v : ℝ) (hv : 0 < v) :
    let μ := μ(w,hs.positive)
    v * ((∫ x, exp (-v * G x) ∂μ) * (∫ x, G x ^ 2 * exp (-v * G x) ∂μ) -
      (∫ x, G x * exp (-v * G x) ∂μ) ^ 2) ≤
      (∫ x, exp (-v * G x) ∂μ) * ∫ x, G x * exp (-v * G x) ∂μ := by
  intro μ
  let P (x : X) := f x + b
  let ε (s : ℝ) := exp (-2 * a * s)
  let S (s : ℝ) (x : X) := ε s * P (Φ s x)
  have hi (u : ℝ) (hu : 0 < u) : Integrable (fun x ↦ exp (-u * P x)) μ :=
    (hs.integrable_exp_neg_mul_add (hs.positive.scalar_nonneg_of_ricci_nonneg hR) b hu).1
  have hI := integrable_exp_neg_of_ratio (c := 0) hproper.continuous.measurable hn hi
    (by simpa only [P, add_zero] using hratio) (v / 2) (by positivity)
  have hc : IsCompact {x | G x ≤ 1} := by
    rw [show {x | G x ≤ 1} = G ⁻¹' Icc 0 1 from Set.ext fun x ↦
      ⟨fun h ↦ ⟨hn x,h⟩,fun h ↦ h.2⟩]
    exact hproper.isCompact_preimage isCompact_Icc
  have hP : Continuous P := f.contMDiff.continuous.add continuous_const
  have hPt (x : X) : Continuous (fun t ↦ P (Φ t x)) :=
    hP.comp (Φ.continuous continuous_id continuous_const)
  have hx (t : ℝ) : Continuous (S t) :=
    continuous_const.mul (hP.comp (Φ.continuous continuous_const continuous_id))
  have ht (x : X) : Continuous (fun t ↦ S t x) :=
    (continuous_const.mul continuous_id).rexp.mul (hPt x)
  have hm (x : X) : Antitone (fun t ↦ S t x) :=
    antitone_rescaled_of_speed hs.positive Φ hγ b hen x
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr zero_lt_two) hs.scale_pos))
  have hdata (s : ℝ) : ∃ U F : FunR,
      (∀ x, U x = 2 * ε s * (∫ t in 0..s, P (Φ t x))) ∧ ∀ x, F x = S s x := by
    obtain ⟨U,F,hU,hF,-⟩ := hs.positive.exists_equivariant_primitive f Φ hγ hreg a b s
    exact ⟨U,F,hU,hF⟩
  choose U F hU hF using hdata
  let M (s : ℝ) (x : X) := 2 * ε s * P x + a * U s x
  refine rescaled_potential_variance (S := S) (M := M) hv hn hI ?_ hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs₀
    have hM : Continuous (M s) :=
      (continuous_const.mul hP).add (continuous_const.mul (U s).contMDiff.continuous)
    refine ⟨(hx s).measurable,hM.measurable,fun x ↦ ?_⟩
    have h₁ : G x ≤ S s x := (hm x).le_of_tendsto (hlim x) s
    have h₂ : S s x ≤ P x := by
      simpa only [S, ε, mul_zero, exp_zero, one_mul, Φ.map_zero_apply] using hm x hs₀
    have h₃ : (1 - ε s) * S s x ≤ a * U s x := by
      rw [hU]
      exact rescaled_potential_le_primitive hs.scale_pos hs₀ (hPt x) (hm x)
    have he : ε s * S s x ≤ ε s * P x := mul_le_mul_of_nonneg_left h₂ (exp_pos _).le
    have h₀ : 0 ≤ ε s * P x := mul_nonneg (exp_pos _).le (((hn x).trans h₁).trans h₂)
    refine ⟨h₁,?_⟩
    unfold M
    linarith only [h₃, he, h₀]
  · intro x
    have h := tendstoLocallyUniformly_rescaled_primitive hs.scale_pos hx ht hm hproper.continuous hlim
    have he (t : ℝ) : exp (2 * a * t) * S t x = P (Φ t x) := by
      unfold S ε
      rw [← mul_assoc, ← exp_add, show 2 * a * t + -2 * a * t = 0 by ring, exp_zero, one_mul]
    have h' := (h.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
    simp only [he] at h'
    have hU' : Tendsto (fun s ↦ U s x) atTop (𝓝 (G x / a)) := h'.congr (fun s ↦ (hU s x).symm)
    have hM := (((hε.const_mul 2).mul_const (P x)).add (hU'.const_mul a))
    rwa [mul_zero, zero_mul, zero_add, mul_div_cancel₀ _ hs.scale_pos.ne'] at hM
  have he := (hε.const_mul (2 * v)).eventually_lt_const (by simp : 2 * v * 0 < 1)
  filter_upwards [eventually_ge_atTop (0 : ℝ), he] with s hs₀ hvs
  have h := hs.finite_variance hR b hen Φ hγ hreg G hc hscale hs₀ hv hvs.le
    (U s) (F s) (hU s) (hF s)
  simp only [hF] at h
  exact h

end LeanGeometry.Kahler.IsKahlerRicciShrinker
