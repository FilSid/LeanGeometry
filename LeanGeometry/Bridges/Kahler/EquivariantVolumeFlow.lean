module

public import LeanGeometry.Bridges.Kahler.EquivariantVolume
public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
public import LeanGeometry.Bridges.Kahler.GlobalMonotonicity
import LeanGeometry.Bridges.Kahler.EquivariantVolumePrimitive
import LeanGeometry.Bridges.Kahler.ShrinkerLaplace
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Analysis.Matrix.DeterminantOrder
import LeanGeometry.Geometry.Kahler.PrimitiveOrder
import LeanGeometry.Geometry.Kahler.RescaledPotential
import LeanGeometry.Geometry.Kahler.ConePositivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Finite tilted-volume identity along the shrinker flow

The varying part of the metric is the exact form obtained after subtracting
its rescaled initial form. The reference coefficient is therefore
`u + v * exp (-2 * a * s)` at time `s`.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open Filter Set KAWA Real Matrix MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
    riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

omit [T3Space X] [PreconnectedSpace X] in
private theorem chart_gradient_of_pairing {w₀ : ↥(closedForms n X)} (hw₀ : IsPositiveForm w₀)
    (F : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (q : V)
    (hq : ∀ y, fderiv ℝ (F ∘ e.val.symm) z y = w₀.val e z ![q, Complex.I • y]) :
    hw₀.chartGradient F e z = q := by
  apply (hw₀.contraction_invertible e hz).injective
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![Complex.I • (-Complex.I • v 0)] := by
    funext i
    fin_cases i
    simp [smul_smul]
  rw [hv]
  exact (hw₀.chartGradient_pairing F e hz _).trans (hq _)

omit [T3Space X] [PreconnectedSpace X] in
/-- The normalized potential decreases along the gradient flow under the
Hamilton speed bound, allowing any additive shift that satisfies the bound. -/
theorem antitone_rescaled_of_speed (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) (b : ℝ)
    (hen : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b)) (x : X) :
    Antitone (fun t : ℝ ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) := by
  have h (t : ℝ) := hw.hasDerivAt_gradient_flow Φ (fun y s ↦ (hγ y s trivial).2)
    f (hw.gradientSq f) (by
      intro e z hz
      rw [← hw.chartGradient_pairing f e hz, hw.gradientSq_apply f e hz]) x t
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * a * s) * (f (Φ s x) + b))
      (Real.exp (-2 * a * t) * (hw.gradientSq f (Φ t x) - 2 * a * (f (Φ t x) + b))) t := by
    convert ((hasDerivAt_id' t).const_mul (-2 * a)).exp.mul ((h t).add_const b) using 1
    ring
  exact antitone_of_hasDerivAt_nonpos hd fun t ↦
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hen _))

omit [T3Space X] [PreconnectedSpace X] in
private theorem primitive_flux_le (hw : IsPositiveForm w) (b : ℝ) (Φ : Flow ℝ X)
    (ha : 0 < a) (hen : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b))
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z)
    (hF : ∀ t, 0 ≤ t → ∀ x, Real.exp (-2 * a * t) * (f (Φ t x) + b) ≤ f x + b)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t, 0 ≤ t → ∀ y : V,
      Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z y (Complex.I • y) ≤
        w.val e z ![y,Complex.I • y])
    {q : ↥(closedForms n X)} (hq : IsPositiveForm q) {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s)
    (U : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hu₀ : ∀ y : V, u * w.val e z ![y,Complex.I • y] ≤ q.val e z ![y,Complex.I • y])
    (hU : ∀ y : V, fderiv ℝ (U ∘ e.val.symm) z y = 2 * Real.exp (-2 * a * s) *
      (∫ t in 0..s, fderiv ℝ (fun y ↦ f (Φ t (e.val.symm y)) + b) z y)) :
    let F : FunR := f + ContMDiffMap.const b
    |hq.gradientPair F U (e.val.symm z)| ≤ (4 * a * s / u) * (f (e.val.symm z) + b) := by
  intro F
  let x := e.val.symm z
  let Y := hq.chartGradient F e z
  let C := 2 * a * (f x + b)
  let m := w.val e z ![Y,Complex.I • Y]
  have hC : 0 ≤ C := (hw.gradientSq_nonneg f x).trans (hen x)
  have hm₀ : 0 ≤ m := by
    by_cases h : Y = 0
    · unfold m
      rw [h, (w.val e z).map_coord_zero (0 : Fin 2) rfl]
    exact (hw e z hz Y h).le
  have hdF : fderiv ℝ (F ∘ e.val.symm) z = fderiv ℝ (f ∘ e.val.symm) z := by
    change fderiv ℝ (fun y ↦ (f ∘ e.val.symm) y + b) z = _
    exact fderiv_add_const b
  have hY : u * m ≤ w.val e z ![hw.chartGradient f e z,Complex.I • Y] := by
    refine (hu₀ Y).trans_eq ?_
    rw [hq.chartGradient_pairing F e hz, hdF, ← hw.chartGradient_pairing f e hz]
  have hSq : w.val e z ![hw.chartGradient f e z,Complex.I • Y] ^ 2 ≤ C * m := by
    refine (hw.chartPairing_sq_le e hz (hw.chartGradient f e z) Y).trans ?_
    rw [← hw.gradientSq_apply f e hz]
    exact mul_le_mul_of_nonneg_right (hen x) hm₀
  have hm' : u ^ 2 * m ≤ C := by
    rcases hm₀.eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact hC
    have hss := (pow_le_pow_left₀ (mul_nonneg hu.le hm₀) hY 2).trans hSq
    apply le_of_mul_le_mul_right _ h
    rwa [show u ^ 2 * m * m = (u * m) ^ 2 by ring]
  let g (t : ℝ) := fderiv ℝ (fun y ↦ f (Φ t (e.val.symm y)) + b) z Y
  have hg (t : ℝ) (ht : t ∈ uIoc 0 s) : ‖g t‖ ≤ Real.exp (2 * a * s) * (C / u) := by
    rw [uIoc_of_le hs] at ht
    let p := achart V (Φ t x)
    have hp : Φ t x ∈ p.val.source := mem_chart_source _ _
    have he := (hw.rescaled_differential_le f ha.le (Real.exp_pos (-2 * a * t)).le hen
      (Φ.continuous continuous_const continuous_id) e p hz hp
      ((hreg t e p z hz hp).differentiableAt two_ne_zero) (hF t ht.1.le x)
      (hm e z hz t ht.1.le)).2 Y
    have he' : (Real.exp (-2 * a * t) * g t) ^ 2 ≤ C * m := by
      change _ ^ 2 ≤ C * m at he
      have hpt : DifferentiableAt ℝ (fun y ↦ f (Φ t (e.val.symm y)) + b) z := by
        let T := p.val ∘ Φ t ∘ e.val.symm
        have hT := ((hreg t e p z hz hp).differentiableAt two_ne_zero).restrictScalars (𝕜 := ℝ)
        have hf := ((smooth_in_chart f p (p.val.map_source hp)).differentiableAt (by simp)).comp z hT
        apply (hf.add (differentiableAt_const (c := b))).congr_of_eventuallyEq
        have hc : ContinuousAt (Φ t ∘ e.val.symm) z :=
          (Φ.continuous continuous_const continuous_id).continuousAt.comp (e.val.continuousAt_symm hz)
        filter_upwards [hc.eventually (p.val.open_source.eventually_mem hp)] with y hy
        exact congrArg (fun x ↦ f x + b) (p.val.left_inv hy).symm
      change (fderiv ℝ ((Real.exp (-2 * a * t)) •
        (fun y ↦ f (Φ t (e.val.symm y)) + b)) z Y) ^ 2 ≤ _ at he
      rw [(hpt.hasFDerivAt.const_smul (Real.exp (-2 * a * t))).fderiv, _root_.smul_apply,
        smul_eq_mul] at he
      exact he
    have hab := abs_le_of_sq_le_sq (he'.trans (by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hu)]
      calc
        C * m * u ^ 2 = C * (u ^ 2 * m) := by ring
        _ ≤ C * C := mul_le_mul_of_nonneg_left hm' hC
        _ = C ^ 2 := (sq C).symm)) (div_nonneg hC hu.le)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hab
    rw [Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_left hab (Real.exp_pos (2 * a * t)).le
    rw [← mul_assoc, ← Real.exp_add, show 2 * a * t + -2 * a * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg zero_le_two ha.le))) (div_nonneg hC hu.le))
  rw [hq.gradientPair_comm F U, hq.gradientPair_apply U F e hz, hU, abs_mul,
    abs_of_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hg
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at hI
  refine (mul_le_mul_of_nonneg_left hI (mul_nonneg zero_le_two (Real.exp_pos _).le)).trans_eq ?_
  rw [show 2 * Real.exp (-2 * a * s) * (Real.exp (2 * a * s) * (C / u) * s) =
      2 * (Real.exp (-2 * a * s) * Real.exp (2 * a * s)) * (C / u) * s by ring,
    ← Real.exp_add, show -2 * a * s + 2 * a * s = 0 by ring, Real.exp_zero]
  unfold C x
  ring

variable [SigmaCompactSpace X]

/-- The total tilted volume of the actual rescaled metric equals the tilted
volume at the initial metric with the coefficient dictated by the exact form
identity. The additive shift need only satisfy the Hamilton speed bound. -/
theorem integral_tilted_rescaled_volume (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ y,
      0 ≤ hs.positive.ricci.val e z ![y,Complex.I • y])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {u v s : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hss : 0 ≤ s) :
    let ε := Real.exp (-2 * a * s)
    let c := u + v * ε
    let F (x : X) := f x + b
    let ρ (x : X) :=
      let e := achart V x
      let z := e.val x
      let W := metricMatrix w e z
      let B := rescaledMetricMatrix w Φ a e z s
      Real.exp (-(u * F x + v * (ε * F (Φ s x)))) * (u • W + v • B).det.re / W.det.re
    Integrable ρ μ(w,hs.positive) ∧
      (∫ x, ρ x ∂μ(w,hs.positive)) = c ^ n * (∫ x, Real.exp (-c * F x) ∂μ(w,hs.positive)) ∧
      ∀ x, 0 ≤ ρ x ∧ ρ x ≤ (u + v) ^ n * Real.exp (-u * F x) := by
  intro ε c F ρ
  let hw := hs.positive
  let μ := μ(w,hw)
  let F₀ : FunR := f + ContMDiffMap.const b
  obtain ⟨U,Fₛ,-,hFₛ,hU⟩ := hw.exists_equivariant_primitive f Φ hγ hreg a b s
  let D : FunR := Fₛ - ε • F₀
  let P := (ε • w + ddC n X U : ↥(closedForms n X))
  let B (t : ℝ) := (c • w + t • ddC n X U : ↥(closedForms n X))
  have hε : 0 < ε := Real.exp_pos _
  have hε₁ : ε ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs.scale_pos.le) hss)
  have hc : 0 < c := add_pos_of_pos_of_nonneg hu (mul_nonneg hv hε.le)
  have hFn (x : X) : 0 ≤ F₀ x := by
    exact (mul_nonneg_iff_of_pos_left (mul_pos zero_lt_two hs.scale_pos)).mp
      ((hw.gradientSq_nonneg f x).trans (hen x))
  have hR₀ := hw.scalar_nonneg_of_ricci_nonneg hR
  obtain ⟨hi₀,hi₁⟩ := hs.integrable_exp_neg_mul_add hR₀ b hu
  have hpt (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      metricMatrix P e z = rescaledMetricMatrix w Φ a e z s :=
    metricMatrix_eq_of_eval P e fun p q ↦ ((hU e z hz).1 p q).trans
      ((rescaledMetricMatrix_eval w Φ a e z s).2 p q)
  have hform (t : ℝ) : B t = (c - t * ε) • w + t • P := by
    dsimp only [B,P]
    module
  have hwt (t : ℝ) (ht : t ∈ Icc 0 v) : u ≤ c - t * ε := by
    dsimp only [c]
    linarith only [mul_le_mul_of_nonneg_right ht.2 hε.le]
  have hreg' (t : ℝ) (e q : Chart n X) (z : V) (hz : z ∈ e.val.target)
      (hq : Φ t (e.val.symm z) ∈ q.val.source) := (hreg t e q z hz hq).1
  have hp (e : Chart n X) (z : V) (hz : z ∈ e.val.target) : (metricMatrix P e z).PosDef := by
    rw [hpt e z hz]
    exact hw.posDef_rescaledMetricMatrix Φ (fun t e q z hz hq ↦
      (hreg' t e q z hz hq).differentiableAt two_ne_zero) a e hz s
  have hm (e : Chart n X) (z : V) (hz : z ∈ e.val.target) (t : ℝ) (ht : 0 ≤ t) (y : V) :
      Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z y (Complex.I • y) ≤
        w.val e z ![y,Complex.I • y] := by
    have h := (hs.antitone_rescaled_pullbackPairing hR Φ hγ hreg e hz y).1 ht
    simpa only [mul_zero, Real.exp_zero, one_mul, pullbackPairing_zero w Φ e hz] using h
  have hB (t : ℝ) (ht : t ∈ Icc 0 v) : IsPositiveForm (B t) := by
    intro e z hz
    apply (positive_iff_posDef (metricMatrix_isHermitian (B t) e hz) (metricMatrix_eval (B t) e hz)).mpr
    rw [hform, metricMatrix_add, metricMatrix_smul, metricMatrix_smul]
    exact ((hw.posDef e hz).smul (hu.trans_le (hwt t ht))).add_posSemidef
      ((hp e z hz).posSemidef.smul ht.1)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 v) (e : Chart n X) (z : V) (hz : z ∈ e.val.target)
      (y : V) : u * w.val e z ![y,Complex.I • y] ≤ (B t).val e z ![y,Complex.I • y] := by
    have hy₀ : 0 ≤ w.val e z ![y,Complex.I • y] := by
      by_cases hy : y = 0
      · rw [hy, (w.val e z).map_coord_zero (0 : Fin 2) rfl]
      exact (hw e z hz y hy).le
    have hpy : 0 ≤ P.val e z ![y,Complex.I • y] := by
      rw [(hU e z hz).1]
      exact ((hs.antitone_rescaled_pullbackPairing hR Φ hγ hreg e hz y).2 s).1
    rw [hform]
    change u * w.val e z ![y,Complex.I • y] ≤
      (c - t * ε) * w.val e z ![y,Complex.I • y] + t * P.val e z ![y,Complex.I • y]
    exact (mul_le_mul_of_nonneg_right (hwt t ht) hy₀).trans
      (le_add_of_nonneg_right (mul_nonneg ht.1 hpy))
  have hh (t : ℝ) (ht : t ∈ Icc 0 v) (x : X) : (hB t ht).gradientPair (c • F₀ + t • D) U x =
      2 * D x := by
    let e := achart V x
    have he : x ∈ e.val.source := mem_chart_source _ _
    let z := e.val x
    have hz : z ∈ e.val.target := e.val.map_source he
    let Q := hw.chartGradient f e z
    have hgrad : (hB t ht).chartGradient (c • F₀ + t • D) e z = Q := by
      apply chart_gradient_of_pairing _ _ _ hz
      intro y
      have hd₀ : fderiv ℝ (F₀ ∘ e.val.symm) z = fderiv ℝ (f ∘ e.val.symm) z := by
        change fderiv ℝ (fun y ↦ (f ∘ e.val.symm) y + b) z = _
        exact fderiv_add_const b
      have hf₀ := ((smooth_in_chart F₀ e hz).differentiableAt (by simp)).hasFDerivAt
      have hfₛ := ((smooth_in_chart Fₛ e hz).differentiableAt (by simp)).hasFDerivAt
      change fderiv ℝ (c • (F₀ ∘ e.val.symm) + t • ((Fₛ ∘ e.val.symm) - ε • (F₀ ∘ e.val.symm)))
        z y = _
      rw [((hf₀.const_smul c).add ((hfₛ.sub (hf₀.const_smul ε)).const_smul t)).fderiv]
      simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul, hd₀,
        ← hw.chartGradient_pairing f e hz, (hU e z hz).2.1, hform]
      change c * w.val e z ![Q,Complex.I • y] + t *
        (P.val e z ![Q,Complex.I • y] - ε * w.val e z ![Q,Complex.I • y]) =
          (c - t * ε) * w.val e z ![Q,Complex.I • y] + t * P.val e z ![Q,Complex.I • y]
      ring
    rw [(hB t ht).gradientPair_comm, ← e.val.left_inv he]
    rw [(hB t ht).gradientPair_apply U (c • F₀ + t • D) e hz, hgrad]
    exact (hU e z hz).2.2.2
  have hdom (t : ℝ) (ht : t ∈ Icc 0 v) (x : X) :
      mixedDensity w (fun _ ↦ B t) x ≤ (u + v) ^ n := by
    let e := achart V x
    have he : x ∈ e.val.source := mem_chart_source _ _
    let z := e.val x
    have hz : z ∈ e.val.target := e.val.map_source he
    let G := metricMatrix w e z
    let A := metricMatrix P e z
    have hA : (G - A).PosSemidef := by
      dsimp only [A,G]
      rw [hpt e z hz]
      exact posSemidef_metricMatrix_sub_rescaled w Φ a e hz
        (fun y ↦ (hs.antitone_rescaled_pullbackPairing hR Φ hγ hreg e hz y).1) hss
    have hAB : metricMatrix (B t) e z ≤ (u + v) • G := by
      rw [← sub_nonneg, nonneg_iff_posSemidef, hform, metricMatrix_add, metricMatrix_smul,
        metricMatrix_smul]
      change ((u + v) • G - ((c - t * ε) • G + t • A)).PosSemidef
      have h : (u + v) • G - ((c - t * ε) • G + t • A) =
          ((v - t) * (1 - ε)) • G + t • (G - A) := by
        dsimp only [c]
        module
      rw [h]
      exact ((hw.posDef e hz).posSemidef.smul
        (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hε₁))).add (hA.smul ht.1)
    have hD := (Complex.le_def.mp (det_le_det_of_posDef ((hB t ht).posDef e hz) hAB)).1
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, Complex.smul_re, smul_eq_mul] at hD
    rw [mixedDensity_apply, mixedDet_const, div_le_iff₀ (hw.det_pos e hz)]
    exact hD
  have hpot (t : ℝ) (ht : t ∈ Icc 0 v) (x : X) : u * F₀ x ≤ (c • F₀ : FunR) x + t * D x := by
    have hFsn : 0 ≤ Fₛ x := by rw [hFₛ]; exact mul_nonneg hε.le (hFn (Φ s x))
    change u * F₀ x ≤ c * F₀ x + t * (Fₛ x - ε * F₀ x)
    calc
      u * F₀ x ≤ (c - t * ε) * F₀ x := mul_le_mul_of_nonneg_right (hwt t ht) (hFn x)
      _ ≤ (c - t * ε) * F₀ x + t * Fₛ x := le_add_of_nonneg_right (mul_nonneg ht.1 hFsn)
      _ = c * F₀ x + t * (Fₛ x - ε * F₀ x) := by ring
  have hFcompact (T : ℝ) : IsCompact {x | F₀ x ≤ T} := by
    rw [show {x | F₀ x ≤ T} = {x | f x ≤ T - b} from Set.ext fun x ↦ by
      change f x + b ≤ T ↔ _; exact le_sub_iff_add_le.symm]
    exact hs.isCompact_sublevel hR₀ (T - b)
  have hflux (t : ℝ) (ht : t ∈ Icc 0 v) (x : X) :
      |(hB t ht).gradientPair F₀ U x| ≤ (4 * a * s / u) * F₀ x := by
    let e := achart V x
    have he : x ∈ e.val.source := mem_chart_source _ _
    let z := e.val x
    have hz : z ∈ e.val.target := e.val.map_source he
    have hF (r : ℝ) (hr : 0 ≤ r) (y : X) :
        Real.exp (-2 * a * r) * (f (Φ r y) + b) ≤ f y + b := by
      have h := antitone_rescaled_of_speed hw Φ hγ b hen y hr
      simpa only [mul_zero, Real.exp_zero, one_mul, Φ.map_zero_apply] using h
    have hh₀ := primitive_flux_le hw b Φ hs.scale_pos hen hreg' hF hm (hB t ht) hu hss U e hz
      (hbound t ht e z hz) (hU e z hz).2.2.1
    rw [e.val.left_inv he] at hh₀
    exact hh₀
  have hmass := hw.integral_tilted_volume_eq (c • w) (c • F₀) D U F₀ hv
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.scale_pos.le) hss) hu.le)
    hFcompact hFn hi₀ hi₁ hB hh hpot hdom hflux
  let S (t : ℝ) (x : X) := Real.exp (-((c • F₀ : FunR) x + t * D x)) *
    mixedDensity w (fun _ ↦ B t) x
  have hBv : B v = u • w + v • P := by
    rw [hform, show c - v * ε = u by unfold c; ring]
  have hvρ (x : X) : S v x = ρ x := by
    let e := achart V x
    have he : x ∈ e.val.source := mem_chart_source _ _
    let z := e.val x
    have hz : z ∈ e.val.target := e.val.map_source he
    have hweight : (c • F₀ : FunR) x + v * D x = u * F x + v * (ε * F (Φ s x)) := by
      change c * F x + v * (Fₛ x - ε * F x) = _
      rw [hFₛ]
      unfold c F
      ring
    dsimp only [S,ρ]
    rw [hweight, hBv, mixedDensity_apply, mixedDet_const, metricMatrix_add, metricMatrix_smul,
      metricMatrix_smul, hpt e z hz, mul_div_assoc]
  have h₀ (x : X) : S 0 x = c ^ n * Real.exp (-c * F x) := by
    let e := achart V x
    have he : x ∈ e.val.source := mem_chart_source _ _
    let z := e.val x
    have hz : z ∈ e.val.target := e.val.map_source he
    dsimp only [S,B]
    rw [zero_mul, add_zero, zero_smul, add_zero, mixedDensity_apply, mixedDet_const,
      metricMatrix_smul, Matrix.det_smul_of_tower, Fintype.card_fin, Complex.smul_re,
      smul_eq_mul, mul_div_cancel_right₀ _ (hw.det_pos e hz).ne', mul_comm]
    change _ * rexp (-(c * F x)) = _
    rw [neg_mul]
  change (∫ x, S v x ∂μ) = ∫ x, S 0 x ∂μ at hmass
  have hSb (x : X) : 0 ≤ S v x ∧ S v x ≤ (u + v) ^ n * Real.exp (-u * F x) := by
    have hnon := hw.mixedDensity_nonneg (fun _ ↦ B v)
      (fun _ e z hz ↦ ((hB v ⟨hv,le_rfl⟩).posDef e hz).posSemidef) x
    refine ⟨mul_nonneg (Real.exp_pos _).le hnon,?_⟩
    rw [mul_comm ((u + v) ^ n)]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hdom v ⟨hv,le_rfl⟩ x) hnon (Real.exp_pos _).le
    rw [neg_mul]
    change -((c • F₀ : FunR) x + v * D x) ≤ -(u * F₀ x)
    exact neg_le_neg (hpot v ⟨hv,le_rfl⟩ x)
  have hSI : Integrable (S v) μ := by
    have hSc : Continuous (S v) :=
      ((c • F₀ : FunR).contMDiff.continuous.add (continuous_const.mul D.contMDiff.continuous)).neg.rexp.mul
        (hw.mixedDensity_continuous _)
    refine (hi₀.const_mul ((u + v) ^ n)).mono' hSc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hSb x).1]
    exact (hSb x).2
  rw [show S v = ρ from funext hvρ] at hSI
  simp only [hvρ] at hmass hSb
  simp only [h₀, integral_const_mul] at hmass
  exact ⟨hSI,hmass,hSb⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
