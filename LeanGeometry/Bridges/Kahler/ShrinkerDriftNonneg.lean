module

public import LeanGeometry.Bridges.Kahler.ShrinkerDriftMinimum
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSupport
import LeanGeometry.Analysis.QuadraticMinimum
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A quadratic drift inequality on a complete weighted manifold

At a negative cutoff minimum the distance may fail to be smooth.
A smooth local upper support gives the same contact for the reciprocal
cutoff, and its drift is bounded above independently of the cutoff radius.
-/

public section
namespace LeanGeometry.Riemannian

open Bundle Filter Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology

private theorem cutoff_derivatives (M t s : ℝ) (h : 0 < 1 - t * s) :
    let φ := fun z : ℝ ↦ M / (1 - t * z) ^ 2
    ContDiffAt ℝ ∞ φ s ∧ deriv φ s = 2 * M * t / (1 - t * s) ^ 3 ∧
      deriv (deriv φ) s = 6 * M * t ^ 2 / (1 - t * s) ^ 4 := by
  let φ := fun z : ℝ ↦ M / (1 - t * z) ^ 2
  have hq (z : ℝ) : HasDerivAt (fun y ↦ 1 - t * y) (-t) z := by
    simpa using ((hasDerivAt_id' z).const_mul t).const_sub 1
  have hd (z : ℝ) (hz : 0 < 1 - t * z) : deriv φ z = 2 * M * t / (1 - t * z) ^ 3 := by
    refine ((hasDerivAt_const z M).fun_div ((hq z).pow 2)
      (pow_ne_zero _ hz.ne')).deriv.trans ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  refine ⟨contDiffAt_const.div
    ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).pow 2)
    (pow_ne_zero _ h.ne'), hd s h, ?_⟩
  have he : deriv φ =ᶠ[𝓝 s] (fun z ↦ 2 * M * t / (1 - t * z) ^ 3) := by
    filter_upwards [(show Continuous (fun z : ℝ ↦ 1 - t * z) by fun_prop).continuousAt
      |>.eventually (lt_mem_nhds h)] with z hz
    exact hd z hz
  rw [he.deriv_eq]
  refine ((hasDerivAt_const s (2 * M * t)).fun_div ((hq s).pow 3)
    (pow_ne_zero _ h.ne')).deriv.trans ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

private theorem cutoff_bound {M q t C D v L : ℝ} (hM : 0 < M) (hq : 0 < q)
    (hq1 : q ≤ 1) (ht : 0 ≤ t) (hD : 0 ≤ D) (hC : L ≤ C)
    (h : (M / q ^ 2) ^ 2 ≤ D * v)
    (hv : v ≤ 2 * M * t / q ^ 3 * L + 6 * M * t ^ 2 / q ^ 4 * 1) :
    M ≤ D * (2 * t * max C 0 + 6 * t ^ 2) := by
  have h' : (M / q ^ 2) ^ 2 ≤
      D * (2 * M * t / q ^ 3 * max C 0 + 6 * M * t ^ 2 / q ^ 4 * 1) :=
    h.trans (mul_le_mul_of_nonneg_left (hv.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hC.trans (le_max_left _ _)) (by positivity)) _)) hD)
  have hh : M ≤ D * (2 * t * max C 0 * q + 6 * t ^ 2) := by
    field_simp at h'
    linarith only [h']
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_of_le_one_right (by positivity) hq1) _) hD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- With nonnegative Bakry–Émery Ricci curvature a smooth function cannot be
negative if its negative part satisfies a quadratic lower drift bound.
No bound on the function at infinity is needed. -/
theorem nonneg_of_drift_le_neg_sq (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hc : RiemannianMetricComplete g)
    (hf : ∀ x (v : TangentSpace I x), 0 ≤ ricciTensor g x v v + hessFun g f x v v)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x, u x < 0 → u x ^ 2 ≤ D * -(laplacian (leviCivitaConnection g) g u x -
      g.inner x (gradientFun g f x) (gradientFun g u x))) (o : M) : 0 ≤ u o := by
  by_contra! hn
  have hmin (x : M) (hx : u x < 0) (hm : IsLocalMin u x) : False := by
    have hp := laplacian_sub_inner_nonneg_of_isLocalMin g (gradientFun g f x) (hu x) hm
    exact (sq_pos_of_ne_zero hx.ne).not_ge ((hd x hx).trans
      (mul_nonpos_of_nonneg_of_nonpos hD (neg_nonpos.mpr hp)))
  let r := fun x ↦ (riemannianEDistOf g o x).toReal
  have hr : Continuous r := by
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    have he : Continuous (fun x ↦ riemannianEDistOf g o x) :=
      (continuous_const (y := o)).edist continuous_id
    exact ENNReal.continuousOn_toReal.comp_continuous he (riemannianEDistOf_ne_top g o)
  have hK (b : ℝ) : IsCompact {x | r x ≤ b} := by
    refine (hc.closedEBall_isCompact o b).of_isClosed_subset
      (isClosed_le hr continuous_const) ?_
    intro x hx
    exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g o x)).ge.trans
      (ENNReal.ofReal_le_ofReal hx)
  obtain ⟨δ, hδ, hmax⟩ := exists_quadratic_cutoff_max_of_not_isLocalMin hu.continuous hr
    (fun _ ↦ ENNReal.toReal_nonneg) hK ⟨o, hn⟩ hmin 3
  obtain ⟨C, hC⟩ := exists_weighted_distance_upper_support g f hc (a := 0)
    (fun x v ↦ by rw [zero_mul]; exact hf x v) o zero_lt_one
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), D * (2 * t * max C 0 + 6 * t ^ 2) < δ :=
    (show Continuous (fun t : ℝ ↦ D * (2 * t * max C 0 + 6 * t ^ 2)) by
      fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨t, ⟨x, hx, hq, hu₀, hδM, hm⟩, hlt, ht⟩ :=
    (hmax.and ((hsmall.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  change 0 < t at ht
  obtain ⟨ρ, hρ, he, hs, -, -, hg, hl⟩ := hC x (by rw [mul_one]; exact hx.le)
  change ρ x = r x at he
  have hcontact := isLocalMin_add_div_sq_of_cutoff_max ht.le hq hu₀ hm hρ.continuousAt he hs
  let m := (1 - t * r x) ^ 2 * (-u x)
  obtain ⟨hφ, hφ', hφ''⟩ := cutoff_derivatives m t (ρ x) (he.symm ▸ hq)
  have hv := laplacian_sub_inner_le_of_isLocalMin_add_comp g (gradientFun g f x)
    (hu x) hρ hφ hcontact
  rw [hφ', hφ'', he, hg] at hv
  rw [zero_mul, sub_zero] at hl
  have hr₀ : 0 ≤ r x := ENNReal.toReal_nonneg
  have hmq : m / (1 - t * r x) ^ 2 = -u x := mul_div_cancel_left₀ _ (pow_ne_zero _ hq.ne')
  apply hlt.not_ge
  refine hδM.trans (cutoff_bound (hδ.trans_le hδM) hq
    (sub_le_self _ (mul_nonneg ht.le hr₀)) ht.le hD hl ?_ hv)
  rw [hmq, neg_sq]
  exact hd x hu₀

end LeanGeometry.Riemannian
