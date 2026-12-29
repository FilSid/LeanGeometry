module

public import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
public import LeanGeometry.Geometry.Kahler.GradientField
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import LeanGeometry.Bridges.Kahler.ShrinkerRealCoordinates
import LeanGeometry.Geometry.Kahler.RealGradient

/-! # Real and Kähler drift Laplacians

Identify the weighted complex trace in the real Euclidean model with
the divergence of the Riemannian gradient minus the gradient pairing.
All comparisons are local and hold also in complex dimension zero.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

/-- A local form of the Levi-Civita chart formula. Extending each test
vector near one point suffices for the two Koszul identities. -/
theorem leviCivitaConnection_eq_chartLeviCivita
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (a : M) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) a)
    {U : (p : M) → TangentSpace I p} (hU : MDiffAt (T% U) x) :
    leviCivitaConnection g U x = chartLeviCivita g a U x := by
  refine ContinuousLinearMap.ext fun v ↦ LeviCivita.Koszul.eq_of_inner_eq g fun w ↦ ?_
  have hv := FiberBundle.mdifferentiableAt_extend I E v
  have hw := FiberBundle.mdifferentiableAt_extend I E w
  have ht : (leviCivitaConnection g).torsion = 0 :=
    funext (leviCivitaConnection_isTorsionFree g)
  have h₁ := koszul_identity_on (leviCivitaConnection_isMetricCompatible g)
    (fun ⦃_ _ _⦄ hX hY _ ↦ (CovariantDerivative.torsion_eq_zero_iff _).mp ht hX hY)
    hv hU hw (Set.mem_univ x)
  have h₂ := koszul_identity_on (chartLeviCivita_isMetricCompatibleOn g a)
    (fun ⦃_ _ _⦄ hX hY hy ↦ chartLeviCivita_torsion_free_on g a hX hY hy) hv hU hw hx
  have h := mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (h₁.trans h₂.symm)
  rwa [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at h

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "b" => chartModelBasis E
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The gradient as a section in the Euclidean real model. -/
theorem IsPositiveForm.gradientFun_eq_scaledGradientField (hw : IsPositiveForm w) (u : FunR)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    gradientFun g u x = hw.scaledGradientField 1 u x := by
  apply gradientFun_eq_of_flat
  refine LinearMap.ext fun v ↦ ?_
  change mfderiv J 𝓘(ℝ, ℝ) (smoothRealModelEquiv u) x v =
    g.inner x (hw.scaledGradientField 1 u x) v
  rw [smoothRealModelEquiv_mfderiv, hg, realMetricAt_apply, hw.scaledGradientField_apply,
    ContinuousLinearEquiv.symm_apply_apply, show (1 : FunR) x = 1 from rfl, one_smul]
  exact (hw.chartGradient_pairing u (achart V x)
    ((chartAt V x).map_source (mem_chart_source _ _)) _).symm

/-- The mixed pairing is exactly the inner product of the two real gradients. -/
theorem IsPositiveForm.gradientPair_eq_inner_gradientFun (hw : IsPositiveForm w) (f u : FunR)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    hw.gradientPair f u x = g.inner x (gradientFun g f x) (gradientFun g u x) := by
  rw [inner_gradientFun, hw.gradientFun_eq_scaledGradientField u hg]
  change _ = mfderiv J 𝓘(ℝ, ℝ) (smoothRealModelEquiv f) x (hw.scaledGradientField 1 u x)
  rw [smoothRealModelEquiv_mfderiv, hw.scaledGradientField_apply,
    ContinuousLinearEquiv.symm_apply_apply, show (1 : FunR) x = 1 from rfl, one_smul]
  rfl

private theorem christoffel_eq (hw : IsPositiveForm w) {g : SmoothRiemannianMetric J X}
    (hg : g.inner = realMetricAt w) (a : X) {x : X} (hx : x ∈ (chartAt V a).source)
    (U : E) (v : TangentSpace J x) :
    christoffelCorrection g a x U v =
      chartRealConnection w (achart V a) (extChartAt J a x) U (trivToE J a x v) := by
  have hy : S (extChartAt J a x) ∈ (chartAt V a).target := by
    change S (T (chartAt V a x)) ∈ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (chartAt V a).map_source hx
  rw [christoffelCorrection_apply]
  conv_rhs =>
    rw [← (b).sum_repr (trivToE J a x v), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs =>
    rw [map_smul, ← (b).sum_repr U, map_sum, _root_.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, _root_.smul_apply, hw.chartRealConnection_basis hg a hy,
    Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_smul, ← smul_smul]

/-- In a fixed real chart the intrinsic Levi-Civita derivative agrees with the
Kähler coordinate derivative for every field differentiable at the point. -/
theorem IsPositiveForm.leviCivitaConnection_eq_chartRealCovDeriv (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w)
    (a : X) {x : X} (hx : x ∈ (chartAt V a).source)
    {U : (p : X) → TangentSpace J p}
    (hU : MDifferentiableAt J ((J).prod 𝓘(ℝ, E)) (fun p ↦ TotalSpace.mk' E p (U p)) x)
    (v : TangentSpace J x) :
    leviCivitaConnection g U x v =
      trivFromE J a x (chartRealCovDeriv w (achart V a)
        (chartESectionRepr a U ∘ (extChartAt J a).symm) (extChartAt J a x)
        (trivToE J a x v)) := by
  have hx' : x ∈ (extChartAt J a).source := by rwa [extChartAt_source]
  have h := (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := J) a x).mpr hx'
  rw [leviCivitaConnection_eq_chartLeviCivita g a h hU,
    chartLeviCivita_apply g a U h, christoffel_eq hw hg a hx, chartRealCovDeriv_apply,
    Function.comp_apply, (extChartAt J a).left_inv hx']

private theorem gradient_germ (hw : IsPositiveForm w) (u : FunR)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    chartESectionRepr x (gradientFun g u) ∘ (extChartAt J x).symm =ᶠ[𝓝 (extChartAt J x x)]
      hw.chartRealGradient u (achart V x) := by
  have hx := mem_chart_source V x
  have hz := (chartAt V x).map_source hx
  have h := hw.scaledGradientField_model_germ 1 u x hz
  have hc (p : X) : (1 : FunR) p = 1 := rfl
  simp only [hc, one_smul] at h
  refine EventuallyEq.trans ?_ h
  filter_upwards [(isOpen_extChartAt_target (I := J) x).mem_nhds
    ((extChartAt J x).map_source (mem_extChartAt_source (I := J) x))] with y hy
  have hy' : (extChartAt J x).symm y ∈ (trivializationAt E (TangentSpace J) x).baseSet := by
    have hm := (extChartAt J x).map_target hy
    rw [extChartAt_source] at hm
    exact hm
  rw [Function.comp_apply, chartE_section_repr_eq_trivialization_snd _ _ hy',
    hw.gradientFun_eq_scaledGradientField u hg]

/-- The real Laplace-Beltrami operator with gradient drift agrees with
the Kähler drift Laplacian for an arbitrary weight and test function. -/
theorem IsPositiveForm.driftLaplacian_eq_laplacian_sub_inner (hw : IsPositiveForm w)
    (f u : FunR) {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    hw.driftLaplacian f u x = laplacian (leviCivitaConnection g) g u x -
      g.inner x (gradientFun g f x) (gradientFun g u x) := by
  let e := achart V x
  let y := extChartAt J x x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hxy : S y = e.val x := (T).symm_apply_apply (e.val x)
  have hy : S y ∈ e.val.target := hxy.symm ▸ e.val.map_source hx
  have htr := hw.chartRealCovDeriv_gradient_trace f u e hy
  rw [hxy, e.val.left_inv hx] at htr
  rw [← hw.gradientPair_eq_inner_gradientFun f u hg, eq_sub_iff_add_eq, ← htr,
    laplacian_eq, divergence_eq]
  have hd := gradientFun_mdiffAt g (f := u) (smoothRealModelEquiv u).contMDiff x
  have he := gradient_germ hw u hg x
  have hcov : (leviCivitaConnection g (gradientFun g u) x).toLinearMap =
      (chartRealCovDeriv w e (hw.chartRealGradient u e) y).toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    change leviCivitaConnection g (gradientFun g u) x v =
      chartRealCovDeriv w e (hw.chartRealGradient u e) y v
    rw [hw.leviCivitaConnection_eq_chartRealCovDeriv hg x hx hd, trivFromE_self_apply,
      centeredChartTangentEquiv_symm_apply, trivToE_self_apply, centeredChartTangentEquiv_apply,
      chartRealCovDeriv_apply, he.fderiv_eq, he.eq_of_nhds]
    rfl
  rw [hcov]
  rfl

end LeanGeometry.Kahler
