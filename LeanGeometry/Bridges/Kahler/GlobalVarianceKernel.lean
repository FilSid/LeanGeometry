module

public import LeanGeometry.Bridges.Kahler.GlobalVarianceIBP
public import LeanGeometry.Geometry.Kahler.PotentialCutoff
import LeanGeometry.Bridges.Kahler.GlobalVarianceCutoff
import LeanGeometry.Analysis.IntegralBound

/-! # The weak kernel on a manifold with a proper potential

Use squared compact cutoffs of the potential as multipliers. Their
gradient lengths are uniformly bounded, so the mixed test energies
have an integrable lower bound depending only on the L² norm.
Fatou's lemma gives finite, vanishing antiholomorphic energy.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set
open scoped ContDiff Manifold ComplexConjugate Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

omit [T2Space X] in
private theorem cutoff_gradient_bound (hw : IsPositiveForm w) (F χ : FunR)
    {a C R : ℝ} (ha : 0 ≤ a) (hR : 1 ≤ R)
    (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x) (δ : X → ℝ)
    (hd : ∀ x, 0 ≤ δ x ∧ δ x ≤ C / R ∧ (F x < R ∨ 2 * R < F x → δ x = 0))
    (hp : ∀ (p : FunR) x, hw.gradientPair χ p x = -δ x * hw.gradientPair F p x) (x : X) :
    hw.gradientSq χ x ≤ 4 * a * C ^ 2 := by
  have h := hp χ x
  rw [hw.gradientPair_self, hw.gradientPair_comm, hp, hw.gradientPair_self, ← mul_assoc,
    neg_mul_neg, ← sq] at h
  rw [h]
  by_cases hx : 2 * R < F x
  · rw [(hd x).2.2 (.inr hx), zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hR' : 0 < R := lt_of_lt_of_le zero_lt_one hR
  calc
    _ ≤ (C / R) ^ 2 * (2 * a * (2 * R)) :=
      mul_le_mul (pow_le_pow_left₀ (hd x).1 (hd x).2.1 _)
        ((hg x).trans (mul_le_mul_of_nonneg_left (le_of_not_gt hx) (by positivity)))
        (hw.gradientSq_nonneg F x) (sq_nonneg _)
    _ = 4 * a * C ^ 2 / R := by
      field_simp
      ring
    _ ≤ _ := div_le_self (by positivity) hR

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem cutoff_test (χ : FunR) (hc : HasCompactSupport (χ : X → ℝ)) (u : FunC) :
    ∃ t : FunC, HasCompactSupport (t : X → ℂ) ∧ ∀ x, t x = (χ x : ℂ) ^ 2 * u x := by
  have hχ := Complex.ofRealCLM.contDiff.comp_contMDiff χ.contMDiff
  have hm : ContDiff ℝ ∞ (fun q : ℂ × ℂ ↦ q.1 ^ 2 * q.2) :=
    (contDiff_fst.pow 2).mul contDiff_snd
  refine ⟨⟨_, hm.comp_contMDiff (hχ.prodMk_space u.contMDiff)⟩, ?_, fun x ↦ rfl⟩
  refine HasCompactSupport.of_support_subset_isCompact hc ?_
  intro x hx
  by_contra h
  apply hx
  change (χ x : ℂ) ^ 2 * u x = 0
  rw [image_eq_zero_of_notMem_tsupport h, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]

omit [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] in
private theorem barGradient_germ (hw : IsPositiveForm w) {u t : FunC} {x : X}
    (h : (u : X → ℂ) =ᶠ[𝓝 x] (t : X → ℂ)) :
    let e := achart V x
    hw.chartBarGradient u e (e.val x) = hw.chartBarGradient t e (e.val x) := by
  intro e
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz := (e.val.continuousAt_symm (e.val.map_source hx)).tendsto
  rw [e.val.left_inv hx] at hz
  rw [chartBarGradient, chartBarGradient]
  congr 1
  funext i
  rw [barCoeffs, barCoeffs, wirtingerBar, wirtingerBar, (h.comp_tendsto hz).fderiv_eq (𝕜 := ℝ)]

variable [SigmaCompactSpace X]

private theorem barEnergy_zero_of_tests (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    [IsFiniteMeasure (hw.measureOfVolume Ω)] (F : FunR) (hF : ∀ c, IsCompact {x | F x ≤ c})
    {a : ℝ} (ha : 0 ≤ a) (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (u : FunC) (hu : MemLp (u : X → ℂ) 2 (hw.measureOfVolume Ω))
    (h : ∀ t : FunC, HasCompactSupport (t : X → ℂ) →
      (∫ x, conj (u x) * hw.fiberLaplacian Ω t x ∂(hw.measureOfVolume Ω)) = 0) :
    ∀ x, hw.barEnergy u x = 0 := by
  let μ := hw.measureOfVolume Ω
  let : μ.IsOpenPosMeasure := hw.measureOfVolume_isOpenPosMeasure_of_sigmaCompact Ω
  obtain ⟨C, _, hχ⟩ := hw.exists_potential_cutoffs F hF
  choose χ δ hc _ hi _ hd hp using fun j : ℕ ↦ hχ (j + 1) (by positivity)
  choose t ht he using fun j ↦ cutoff_test (χ j) (hc j) u
  let J (j : ℕ) (x : X) := let e := achart V x
    star (barCoeffs (u ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient (t j) e (e.val x)
  have hJ (j : ℕ) : Integrable (J j) μ ∧ (∫ x, J j x ∂μ) = 0 := by
    obtain ⟨h₁, h₂⟩ := hw.integral_fiberLaplacian_mul_of_hasCompactSupport Ω u (t j) (ht j)
    exact ⟨h₁, h₂.symm.trans (h _ (ht j))⟩
  have hlim : Integrable (hw.barEnergy u) μ ∧ ∫ x, hw.barEnergy u x ∂μ ≤ 0 := by
    have hnorm := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    refine integrable_of_tendsto_of_integral_le (f := fun j x ↦ (J j x).re)
      (fun j ↦ (hJ j).1.re) (hnorm.const_mul (-(4 * a * C ^ 2 / 2))) ?_ ?_ ?_
    · intro j
      refine ae_of_all _ fun x ↦ le_trans ?_ (hw.barEnergy_cutoff_lower _ _ _ (he j) x)
      have hχ' := hw.cutoff_gradient_bound F (χ j) ha (by simp) hg (δ j) (hd j) (hp j) x
      exact mul_le_mul_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right hχ' zero_le_two))
        (sq_nonneg _)
    · intro j
      change (∫ x, RCLike.re (J j x) ∂μ) ≤ 0
      rw [integral_re (hJ j).1, (hJ j).2, RCLike.zero_re]
    · refine ae_of_all _ fun x ↦ ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (F x))] with j hj
      have heq : (u : X → ℂ) =ᶠ[𝓝 x] (t j : X → ℂ) := by
        filter_upwards [F.contMDiff.continuous.continuousAt.eventually
          (gt_mem_nhds (show F x < j + 1 from hj.trans (lt_add_one _)))] with y hy
        rw [he, hi j y hy.le, Complex.ofReal_one, one_pow, one_mul]
      dsimp only [barEnergy, J]
      rw [hw.barGradient_germ heq]
  intro x
  by_contra hn
  exact hlim.2.not_gt (integral_pos_of_integrable_nonneg_ne_zero (x := x)
    (hw.barEnergy_continuous u) hlim.1 (hw.barEnergy_nonneg u) hn)

/-- For finite volume and a proper potential with a linear squared-gradient bound,
the L² weak adjoint kernel consists of holomorphic representatives. -/
theorem exists_holomorphic_ae_of_compact_fiberLaplacian_tests (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (F : FunR) (hF : ∀ c, IsCompact {x | F x ≤ c}) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (g : X → ℂ) (hl : MemLp g 2 (hw.measureOfVolume Ω))
    (h : ∀ t : FunC, HasCompactSupport (t : X → ℂ) →
      (∫ x, conj (g x) * hw.fiberLaplacian Ω t x ∂(hw.measureOfVolume Ω)) = 0) :
    ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ) ∧ MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u := by
  obtain ⟨u, hu⟩ := hw.exists_smooth_ae_of_compact_fiberLaplacian_tests Ω g hl h
  have hz := hw.barEnergy_zero_of_tests Ω F hF ha hg u (hl.ae_eq hu) fun t ht ↦
    (integral_congr_ae (hu.mono fun x hx ↦ by rw [hx])).trans (h t ht)
  refine ⟨u, hu, fun x ↦ ?_⟩
  rw [mdifferentiableAt_iff, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ]
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  exact ⟨u.contMDiff.continuous.continuousAt,
    (hw.barEnergy_eq_zero_iff u e (e.val.map_source hx)).mp (hz _)⟩

end LeanGeometry.Kahler.IsPositiveForm
