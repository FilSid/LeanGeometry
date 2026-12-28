module

public import LeanGeometry.Bridges.Kahler.PrimitiveDerivative
public import LeanGeometry.Bridges.Kahler.PrimitiveVerticalTest
public import LeanGeometry.Geometry.Kahler.PrimitiveVerticalPositive
import LeanGeometry.Geometry.Kahler.PrimitivePushforward
import LeanGeometry.Geometry.Kahler.PrimitiveConstantMeasure
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Common normalized vertical pushforward

On a connected open base of finite volume a single positive constant
works for every positive smooth endpoint. The background density is
identified by its distributional derivatives. All other densities have
the same compact tests by vertical transgression.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A single positive multiple of restricted Lebesgue measure is the
pushforward of every normalized vertical density on the submersion. -/
theorem exists_common_vertical_pushforward (hw : IsPositiveForm w) [Nonempty X]
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (B : Opens E) (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K))
    (hrange : ∀ x, q (u x) ∈ B) (hconn : IsConnected (B : Set E))
    (hfin : MeasureTheory.volume (B : Set E) < ⊤) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ p : FunR, IsPositiveForm (ε • w + ddC n X p) →
      letI : MeasurableSpace X := borel X
      let W := fun x ↦ (ε ^ r)⁻¹ * horizontalMixedDensity w Q (ε • w + ddC n X p) T x
      (μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (W x))).map π =
        ENNReal.ofReal c • (MeasureTheory.volume.restrict (B : Set E)) := by
  intro π Q
  have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have : μ(w,hw).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hπ : Measurable π := by
    refine ((euclideanModelEquiv d).continuous.comp (f := u) ?_).measurable
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    let e := achart V(n) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    refine ((hu e _ (e.val.map_source hx)).continuousAt.comp (e.val.continuousAt hx)).congr ?_
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    exact congrArg u (e.val.left_inv hy)
  let V₀ := horizontalMixedDensity w Q w T
  let ν := (μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (V₀ x))).map π
  obtain ⟨hv,hv₀⟩ := hw.vertical_density_pos σ T hT u hu hs w hw
  obtain ⟨ha,hk,htest⟩ := map_density_tests (ν := μ(w,hw)) hπ hrange hproper hv
    (fun x ↦ (hv₀ x).le)
  have hne : ν ≠ 0 := map_density_ne_zero hπ hv hv₀
  have hder (v : E) (η : 𝓓(B, ℝ)) : (∫ x, fderiv ℝ η x v ∂ν) = 0 := by
    have hh := htest (TestFunction.lineDerivCLM ℝ v η)
    have he (x : E) : (TestFunction.lineDerivCLM ℝ v η : 𝓓(B, ℝ)) x = fderiv ℝ η x v := by
      rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
        (η.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    simp only [he] at hh
    exact hh.2.trans (hw.integral_vertical_derivative_eq_zero σ hd S T hS hT u hu hs hproper v η)
  obtain ⟨c,hc,he⟩ :=
    measure_eq_smul_restrict_of_derivatives hconn ha hne hk hder MeasureTheory.volume hfin
  refine ⟨c,hc,?_⟩
  intro ε hε p hp W
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (B : Set E)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  have : IsFiniteMeasure (ENNReal.ofReal c • (MeasureTheory.volume.restrict (B : Set E))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  obtain ⟨hw₁,hw₂⟩ := hw.vertical_density_pos σ T hT u hu hs _ hp
  have hW : Continuous W := continuous_const.mul hw₁
  have hW' (x : X) : 0 ≤ W x := mul_nonneg (by positivity) (hw₂ x).le
  obtain ⟨hb,_,hu'⟩ := map_density_tests (ν := μ(w,hw)) hπ hrange hproper hW hW'
  refine measure_eq_of_integral_test (B := B) hb (he ▸ ha) (fun η ↦ (hu' η).1) ?_
  intro η
  rw [← he,(hu' η).2,(htest η).2]
  exact hw.integral_normalized_vertical_eq σ T hT u hu hs η
    (hproper _ η.hasCompactSupport η.tsupport_subset) hε p hp

end LeanGeometry.Kahler.IsPositiveForm
