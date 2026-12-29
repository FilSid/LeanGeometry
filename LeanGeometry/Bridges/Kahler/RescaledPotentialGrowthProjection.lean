module

public import LeanGeometry.Bridges.Kahler.EquivariantVolumeFlow
public import LeanGeometry.Bridges.Kahler.PrimitiveChartVolume
import LeanGeometry.Analysis.RescaledPotentialGrowthDensity
import LeanGeometry.Bridges.Kahler.ShrinkerLaplace
import LeanGeometry.Geometry.Kahler.PrimitiveTransport
import Mathlib.Tactic.Ring

/-! # The limiting projection from whole-space tilted volumes

For a nonnegatively Ricci curved Kähler shrinker the tilted volume
identity and the variance estimate use the same underlying flow. One
order of normalization works almost everywhere for the ambient metric
volume. The determinant ratio is independent of the local frame, giving
the projection and its trace in every chart used for weak Levi tests.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Matrix Filter Set Real MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem det_ratio_change {W A W' A' T : Mat} (hw : W.PosDef)
    (hW : W = Tᴴ * W' * T) (hA : A = Tᴴ * A' * T) (u : ℝ) :
    (u • W + (1 - u) • A).det.re / W.det.re =
      (u • W' + (1 - u) • A').det.re / W'.det.re := by
  have hT : Complex.normSq T.det ≠ 0 := by
    intro h
    apply hw.det_pos.ne'
    rw [hW, det_mul, det_mul, det_conjTranspose, Complex.star_def]
    rw [Complex.normSq_eq_zero.mp h, mul_zero]
  have hd (C : Mat) : (Tᴴ * C * T).det.re = Complex.normSq T.det * C.det.re := by
    have he : (Tᴴ * C * T).det = (Complex.normSq T.det : ℂ) * C.det := by
      rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, Complex.normSq_eq_conj_mul_self]
      exact mul_right_comm _ _ _
    rw [he, Complex.re_ofReal_mul]
  have he : u • W + (1 - u) • A = Tᴴ * (u • W' + (1 - u) • A') * T := by
    rw [hW, hA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul]
  rw [he, hW, hd, hd, mul_div_mul_left _ _ hT]

attribute [local instance] realEuclideanModel_manifold
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "μ(" a "," h ")" =>
    riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Relative growth of the limit potential and the variance bound for its
Laplace weights imply a common complex projection rank in all charts.
The finite tilted-volume identity follows from the same shrinker data. -/
theorem exists_ae_projection_of_variance (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (G : X → ℝ) (hG : Continuous G)
    (hlim : ∀ x, Tendsto (fun s ↦ exp (-2 * a * s) * (f (Φ s x) + b)) atTop (𝓝 (G x)))
    (hn : ∀ x, 0 ≤ G x) (hGF : ∀ x, G x ≤ f x + b)
    (hratio : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ x, M ≤ f x + b → |G x / (f x + b) - 1| ≤ ε)
    (hvar : ∀ v : ℝ, 0 < v →
      let μ := μ(w,hs.positive)
      v * ((∫ x, exp (-v * G x) ∂μ) * (∫ x, G x ^ 2 * exp (-v * G x) ∂μ) -
        (∫ x, G x * exp (-v * G x) ∂μ) ^ 2) ≤
        (∫ x, exp (-v * G x) ∂μ) * ∫ x, G x * exp (-v * G x) ∂μ) :
    ∃ d : ℕ, d ≤ n ∧ ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let P := (metricMatrix w e z)⁻¹ * limUnder atTop (rescaledMetricMatrix w Φ a e z)
      P ^ 2 = P ∧ P.trace = (d : ℂ) := by
  let μ := μ(w,hs.positive)
  let F (x : X) := f x + b
  let S (s : ℝ) (x : X) := exp (-2 * a * s) * F (Φ s x)
  let E := fun x : X ↦ achart V x
  let W := fun x : X ↦ metricMatrix w (E x) ((E x).val x)
  let B := fun (s : ℝ) (x : X) ↦ rescaledMetricMatrix w Φ a (E x) ((E x).val x) s
  let L := fun e z ↦ limUnder atTop (rescaledMetricMatrix w Φ a e z)
  let A := fun x : X ↦ L (E x) ((E x).val x)
  have hm (e : Chart n X) (z : V) (hz : z ∈ e.val.target) (v : V) :
      let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t := by
    have h := hs.antitone_rescaled_pullbackPairing hR Φ hγ hreg e hz v
    exact ⟨h.1, fun t ↦ (h.2 t).1⟩
  have hE (x : X) : x ∈ (E x).val.source := mem_chart_source _ _
  have hW (x : X) : (W x).PosDef :=
    hs.positive.posDef _ ((E x).val.map_source (hE x))
  have hB (x : X) : Tendsto (fun s ↦ B s x) atTop (𝓝 (A x)) ∧
      (A x).PosSemidef ∧ (W x - A x).PosSemidef := by
    have hz := (E x).val.map_source (hE x)
    have ht := tendsto_rescaledMetricMatrix w Φ a (E x) hz (hm (E x) _ hz)
    exact ⟨ht.1,ht.2.1,ht.2.2.1⟩
  have hi (u : ℝ) (hu : 0 < u) : Integrable (fun x ↦ exp (-u * F x)) μ :=
    (hs.integrable_exp_neg_mul_add (hs.positive.scalar_nonneg_of_ricci_nonneg hR) b hu).1
  have hF : Measurable F := (f.contMDiff.continuous.add continuous_const).measurable
  have hFn (x : X) : 0 ≤ F x := (hn x).trans (hGF x)
  have hvol (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :=
    integral_tilted_density_limit (W := W) (A := A) (B := B) (S := S) (v := 1 - u)
      hs.scale_pos hu.1 hF hFn hi (fun x ↦ (hB x).1) hlim
      (fun _ hss ↦ hs.integral_tilted_rescaled_volume hR b hen Φ hγ hreg hu.1
        (sub_nonneg.mpr hu.2) hss)
  obtain ⟨d,hd,hlimD⟩ := exists_ae_det_ratio_limit (c := 0)
    hW (fun x ↦ (hB x).2.1) (fun x ↦ (hB x).2.2) hG.measurable hn hGF hi
    (by simpa only [F, add_zero] using hratio) hvol hvar
  refine ⟨d,hd,fun e ↦ ?_⟩
  filter_upwards [(hs.positive.ae_volume_iff_potentialDomain _).mp hlimD e,
    ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy hyD
  let z := (euclideanModelEquiv n).symm y
  have hz : z ∈ e.val.target := hyD.1
  have ht := tendsto_rescaledMetricMatrix w Φ a e hz (hm e z hz)
  apply projection_trace_of_det_ratio_limit (hs.positive.posDef e hz) ht.2.1 ht.2.2.1
  let x := e.val.symm z
  have hreg' (t : ℝ) (p q : Chart n X) (b : V) (hb : b ∈ p.val.target)
      (hq : Φ t (p.val.symm b) ∈ q.val.source) :
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ p.val.symm) b :=
    (hreg t p q b hb hq).1.differentiableAt two_ne_zero
  have hc := rescaledMetricMatrix_limit_change w Φ a hreg' hm e (E x) hz (hE x)
  refine hy.congr ?_
  intro u
  have he := det_ratio_change (hs.positive.posDef e hz)
    (metricMatrix_change w e (E x) hz (hE x)) hc u
  exact congrArg (fun t ↦ u ^ d * t / u ^ n) he.symm

end LeanGeometry.Kahler.IsKahlerRicciShrinker
