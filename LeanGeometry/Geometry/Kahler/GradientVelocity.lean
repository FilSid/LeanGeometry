module

public import LeanGeometry.Geometry.Kahler.RicciShrinker

/-! # Gradient trajectory velocities in the Kähler metric

The preferred chart identifies a trajectory's real tangent velocity
with the chart gradient through the real Euclidean model. The
Riemannian path length thus uses the very same squared gradient that
appears in Hamilton's identity.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

omit [IsManifold 𝓘(ℂ, V) ω X] in
/-- Chart velocity is equivalent to the manifold derivative in the real
model. Continuity ensures that nearby times stay in the preferred chart. -/
theorem hasMFDerivAt_iff_chart_velocity {γ : ℝ → X} {t : ℝ} {v : V} :
    HasMFDerivAt 𝓘(ℝ) J γ t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (euclideanModelEquiv n v : TangentSpace J (γ t))) ↔
    ContinuousAt γ t ∧ HasDerivAt (chartAt V (γ t) ∘ γ) v t := by
  let q := euclideanModelEquiv n
  let F := chartAt V (γ t) ∘ γ
  constructor
  · rintro ⟨hc,hd⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hd
    have h : HasDerivAt (q ∘ F) (q v) t := hd
    have hi := q.symm.hasFDerivAt.comp_hasDerivAt t h
    rw [← Function.comp_assoc, ContinuousLinearEquiv.symm_comp_self, Function.id_comp,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hi
    exact ⟨hc,hi⟩
  · rintro ⟨hc,hd⟩
    exact ⟨hc, (q.hasFDerivAt.comp_hasDerivAt t hd).hasFDerivAt.hasFDerivWithinAt⟩

omit [IsManifold 𝓘(ℂ, V) ω X] in
/-- The manifold derivative on the unit tangent vector of time. -/
theorem mfderiv_of_chart_velocity {γ : ℝ → X} {t : ℝ} (hc : ContinuousAt γ t) {v : V}
    (hd : HasDerivAt (chartAt V (γ t) ∘ γ) v t) :
    (mfderiv 𝓘(ℝ) J γ t 1 : E) = euclideanModelEquiv n v := by
  rw [(hasMFDerivAt_iff_chart_velocity.mpr ⟨hc,hd⟩).mfderiv]
  exact one_smul ℝ (euclideanModelEquiv n v)

/-- Exact speed of the gradient trajectory in a metric realizing the
given Kähler form. -/
theorem IsPositiveForm.eNorm_mfderiv_of_gradient_trajectory (hw : IsPositiveForm w)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w) (f : FunR) {γ : ℝ → X} {t : ℝ} (hc : ContinuousAt γ t)
    (hd : ∀ e : Chart n X, γ t ∈ e.val.source →
      HasDerivAt (e.val ∘ γ) (hw.chartGradient f e (e.val (γ t))) t) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    ‖mfderiv 𝓘(ℝ) J γ t 1‖ₑ = ENNReal.ofReal (√(hw.gradientSq f (γ t))) := by
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  let u := mfderiv 𝓘(ℝ) J γ t 1
  have hu : g.inner (γ t) u u = hw.gradientSq f (γ t) := by
    rw [hg, realMetricAt_apply]
    have h := mfderiv_of_chart_velocity hc (hd (achart V (γ t)) (mem_chart_source _ _))
    unfold u
    rw [h, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  exact congrArg (fun x : ℝ ↦ ENNReal.ofReal (√x)) hu

/-- The chart ODE gives the continuous differentiability required by
the Riemannian length formula. -/
theorem IsPositiveForm.contMDiffAt_of_gradient_trajectory (hw : IsPositiveForm w) (f : FunR) {γ : ℝ → X} {t : ℝ}
    (hc : ContinuousAt γ t)
    (hd : ∀ᶠ s in 𝓝 t, ∀ e : Chart n X, γ s ∈ e.val.source →
      HasDerivAt (e.val ∘ γ) (hw.chartGradient f e (e.val (γ s))) s) :
    ContMDiffAt 𝓘(ℝ) J 1 γ t := by
  let e := achart V (γ t)
  let q := euclideanModelEquiv n
  let F := e.val ∘ γ
  have h : ∀ᶠ s in 𝓝 t, γ s ∈ e.val.source ∧ HasDerivAt F (hw.chartGradient f e (F s)) s := by
    filter_upwards [hd, hc.eventually (e.val.open_source.eventually_mem
      (mem_chart_source V (γ t)))] with s hs he
    exact ⟨he, hs e he⟩
  rw [contMDiffAt_iff, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  refine ⟨hc, ?_⟩
  change ContDiffAt ℝ 1 (q ∘ F) t
  apply q.contDiff.contDiffAt.comp
  let L : V ≃L[ℝ] (ℝ →L[ℝ] V) := ContinuousLinearMap.toSpanSingletonCLE
  refine contDiffAt_one_iff.mpr ⟨L ∘ hw.chartGradient f e ∘ F, _, h, ?_, fun _ hs ↦ hs.2.hasFDerivAt⟩
  intro s hs
  have hG : ContinuousAt (hw.chartGradient f e) (F s) :=
    (hw.chartGradient_smooth f e (e.val.map_source hs.1)).continuousAt
  have hF := hG.comp (f := F) hs.2.continuousAt
  exact (L.continuous.continuousAt.comp hF).continuousWithinAt

end LeanGeometry.Kahler
