module

public import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Linearization of the projected gradient at a zero

At a zero of a vector field, the differential of a map relating two fields
intertwines their linearizations. Apply this to the normalized gradient
and the diagonal field on the base. The Hessian identity of Xu–Zhang §3
determines the rates before choosing any flat coordinates on the base.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Matrix
open scoped Manifold ContDiff Topology

/-- At a zero of the source field, the derivative of a map relating two
fields intertwines their linearizations. Continuity of the derivative at
that point suffices, as seen by taking difference quotients along lines. -/
theorem fderiv_intertwines_of_eventually_related_of_eq_zero
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : E → E} {W : F → F} {f : E → F} {z : E}
    (hf : DifferentiableAt 𝕜 f z) (hD : ContinuousAt (fderiv 𝕜 f) z)
    (hU : DifferentiableAt 𝕜 U z) (hW : DifferentiableAt 𝕜 W (f z)) (h₀ : U z = 0)
    (hrel : ∀ᶠ x in 𝓝 z, fderiv 𝕜 f x (U x) = W (f x)) (v : E) :
    fderiv 𝕜 f z (fderiv 𝕜 U z v) = fderiv 𝕜 W (f z) (fderiv 𝕜 f z v) := by
  have ht : Tendsto (fun t : 𝕜 ↦ z + t • v) (𝓝[≠] 0) (𝓝 z) := by
    have hc : Continuous (fun t : 𝕜 ↦ z + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hu := (hU.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  have hw := ((hW.hasFDerivAt.comp z hf.hasFDerivAt).hasLineDerivAt v).tendsto_slope_zero
  have hleft := ((continuous_fst.clm_apply continuous_snd).tendsto
    (fderiv 𝕜 f z, fderiv 𝕜 U z v)).comp ((hD.tendsto.comp ht).prodMk_nhds hu)
  refine tendsto_nhds_unique_of_eventuallyEq hleft hw ?_
  filter_upwards [ht.eventually hrel] with t h
  change fderiv 𝕜 f (z + t • v) (t⁻¹ • (U (z + t • v) - U z)) =
    t⁻¹ • (W (f (z + t • v)) - W (f z))
  rw [h₀, sub_zero, map_smul, h, ← hrel.self_of_nhds, h₀, map_zero, sub_zero]

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- Homogeneous coordinates of a submersion all have unit rate for a
normalized gradient with Hessian acting as the identity modulo the kernel
of the differential. No metric on the base is needed. -/
theorem IsPositiveForm.rate_eq_of_projected_gradient (hw : IsPositiveForm w)
    (p : FunR) (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient p e z) i =
        (rate i : ℂ) * Z (e.val.symm z) i)
    (hD : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      ∀ v, D (P *ᵥ v) = D v)
    (hHess : ∀ (e : Chart n X) (y : E), S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient p e) y v =
        T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v))
    (hx : ∃ x, p x = 0) (hsq : ∀ x, hw.gradientSq p x = 2 * p x) :
    ∀ i, rate i = 1 := by
  obtain ⟨x, hx⟩ := hx
  let e := achart V(n) x
  let z := e.val x
  have hz : z ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have h₀ : hw.chartGradient p e z = 0 := by
    have hzero : hw.gradientSq p x = 0 := by rw [hsq, hx, mul_zero]
    exact Classical.byContradiction fun hn ↦ (hw e z hz _ hn).ne' hzero
  have hH (v : V(n)) : fderiv ℝ (hw.chartGradient p e) z v =
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v := by
    have ht : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
    have h := hHess e (T z) ht (T v)
    rw [chartRealCovDeriv_apply] at h
    unfold IsPositiveForm.chartRealGradient at h
    rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv] at h
    apply (T).injective
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply, h₀, map_zero, _root_.zero_apply, add_zero] using h
  let L : V(d) →L[ℂ] V(d) :=
    ContinuousLinearMap.pi fun i ↦ (rate i : ℂ) • ContinuousLinearMap.proj i
  have hrel : ∀ᶠ y in 𝓝 z, fderiv ℝ (Z ∘ e.val.symm) y (hw.chartGradient p e y) =
      L ((Z ∘ e.val.symm) y) := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [((hh e y hy).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    exact funext (hRate e y hy)
  have hd := (hh e z hz).restrict_scalars ℝ
  obtain ⟨v, hv⟩ := hsub e z hz 1
  have h := fderiv_intertwines_of_eventually_related_of_eq_zero
    (hd.differentiableAt (by simp)) (hd.continuousAt_fderiv (by simp))
    ((hw.chartGradient_smooth p e hz).differentiableAt (by simp))
    (L.restrictScalars ℝ).differentiableAt h₀ hrel v
  rw [hH, ((hh e z hz).differentiableAt (by simp)).fderiv_restrictScalars ℝ,
    (L.restrictScalars ℝ).hasFDerivAt.fderiv] at h
  change fderiv ℂ (Z ∘ e.val.symm) z _ = L (fderiv ℂ (Z ∘ e.val.symm) z v) at h
  rw [hD e z hz v, hv] at h
  intro i
  have hi : (rate i : ℂ) * 1 = 1 := congrFun h.symm i
  simpa only [mul_one, Complex.ofReal_eq_one] using hi

end LeanGeometry.Kahler
