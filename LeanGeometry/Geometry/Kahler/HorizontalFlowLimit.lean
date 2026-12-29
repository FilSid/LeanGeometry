module

public import Mathlib.Dynamics.Flow
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardEndpoint
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # The backward retraction of a radial gradient flow

The exponential length bound passes to the backward endpoint of each trajectory.
The coefficient is continuous in the initial point, so convergence is locally
uniform. In particular one can vary the initial point while sending time to
negative infinity.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Manifold Set Filter
open scoped ContDiff Topology ENNReal

private theorem locally_uniform_of_edist_le_exp_mul {Y : Type*} [PseudoEMetricSpace Y]
    {F : ℝ → Y → Y} {R : Y → Y} {k : Y → ℝ} (hk : Continuous k)
    (hd : ∀ t y, edist (R y) (F t y) ≤ ENNReal.ofReal (Real.exp t * k y)) :
    TendstoLocallyUniformly F R atBot := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x ↦ ?_
  have he : Tendsto (fun a : ℝ × Y ↦ Real.exp a.1) (atBot ×ˢ 𝓝 x) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_fst
  have h := ENNReal.tendsto_ofReal (he.mul ((hk.tendsto x).comp tendsto_snd))
  rw [zero_mul, ENNReal.ofReal_zero] at h
  rw [uniformity_basis_edist.tendsto_right_iff]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with a ha
  exact (hd a.1 a.2).trans_lt ha

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The backward limit of a gradient flow with squared speed twice the potential
is a continuous retraction onto the zero locus, constant along trajectories.
Convergence holds jointly in backward time and the initial point. -/
theorem IsPositiveForm.exists_continuous_retraction_of_gradientSq (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ) :
    ∃ R : X → X, Continuous R ∧
      (∀ x, Tendsto (fun a : ℝ × X ↦ Ψ a.1 a.2) (atBot ×ˢ 𝓝 x) (𝓝 (R x))) ∧
      (∀ x, p (R x) = 0) ∧ (∀ x, p x = 0 → R x = x) ∧ (∀ t x, R (Ψ t x) = R x) := by
  choose R hR hzero using fun x ↦ hw.exists_tendsto_atBot_of_gradientSq hc p hp (hγ x)
  obtain ⟨g, hg, _⟩ := hc
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
  have hd (t : ℝ) (x : X) :
      edist (R x) (Ψ t x) ≤ ENNReal.ofReal (Real.exp t * √(2 * p x)) := by
    apply le_of_tendsto ((hR x).edist tendsto_const_nhds)
    filter_upwards [eventually_le_atBot t] with s hs
    have h := hw.edist_le_exp_sub_of_gradientSq p g hg hp isOpen_univ ordConnected_univ
      (mem_univ _) (hγ x) (mem_univ s) (mem_univ t) hs
    rw [Ψ.map_zero_apply] at h
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (Real.sqrt_nonneg _)))
  have hu : TendstoLocallyUniformly Ψ R atBot :=
    locally_uniform_of_edist_le_exp_mul (continuous_const.mul p.2.continuous).sqrt hd
  have hcont := hu.continuous (Eventually.of_forall Ψ.continuous_toFun).frequently
  refine ⟨R, hcont, fun x ↦ ?_, hzero, fun x hx ↦ ?_, fun t x ↦ ?_⟩
  · exact ((hcont.tendsto x).comp tendsto_snd).congr_uniformity
      (tendstoLocallyUniformly_iff_forall_tendsto.mp hu x)
  · have h := hd 0 x
    rw [Ψ.map_zero_apply, hx, mul_zero, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at h
    exact edist_le_zero.mp h
  · apply tendsto_nhds_unique (hR (Ψ t x))
    exact ((hR x).comp (tendsto_atBot_add_const_right atBot t tendsto_id)).congr'
      (Eventually.of_forall fun s ↦ Ψ.map_add s t x)

end LeanGeometry.Kahler
