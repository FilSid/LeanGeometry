module

public import LeanGeometry.Bridges.Kahler.VolumeEquality
public import LeanGeometry.Bridges.Kahler.PrimitiveTensor
public import LeanGeometry.Geometry.Kahler.ProjectedLimit
import LeanGeometry.Bridges.Kahler.SmoothLimit
import LeanGeometry.Geometry.Kahler.GradientTrajectory

/-! # Smooth projected limit from the horizontal volume equality

Xu–Zhang §3, the regularity lemma and the gradient length formula.
The gradient trajectories determine one flow. Its normalized potentials
give a smooth function without a regularity assumption on the limiting
matrix. The equation for the complex Hessian is for the primitive G/a.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set MeasureTheory Real
open scoped Topology Manifold ContDiff ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- An almost everywhere projection of one trace is sufficient for
regularity. The limit matrix need not come from a given fibration. -/
theorem IsKahlerRicciShrinker.smooth_limit_of_ae_projection (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hproj : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
      let P := (metricMatrix w e z)⁻¹ * L
      P ^ 2 = P ∧ P.trace = (d : ℂ)) :
    ∃ (b : ℝ) (G p : FunR), (∀ x, p x = G x / a) ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, 0 ≤ G x) ∧ (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      ∀ e : Chart n X,
        (∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
          let z := (euclideanModelEquiv n).symm y
          limUnder atTop (rescaledMetricMatrix w Φ a e z) = metricMatrix (ddC n X p) e z) ∧
        ∀ z ∈ e.val.target,
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
          hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z := by
  obtain ⟨b, Ψ, g, hδ, _, hg, hlim, _, hlo, hscale, _, _, _, hweak⟩ :=
    hs.exists_weak_metric_limit hR
  have hflow : Ψ = Φ := Flow.ext fun t x ↦
    (hδ x).eqOn (hγ x) isOpen_univ isPreconnected_univ (mem_univ 0)
      ((Ψ.map_zero_apply x).trans (Φ.map_zero_apply x).symm) (mem_univ t)
  subst Ψ
  let L e z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
  have hL : ∀ e z, z ∈ e.val.target → (L e z).IsHermitian :=
    fun e z hz ↦ ((hweak e).2.2.1 z hz).2.1.isHermitian
  have ht (e : Chart n X) : ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      ((metricMatrix w e z)⁻¹ * L e z).trace.re = (d : ℝ) := by
    filter_upwards [hproj e] with y hy
    exact (congrArg Complex.re hy.2).trans (by simp)
  obtain ⟨p, hp, he⟩ := hs.positive.smooth_of_weak_metric_trace (hg.div_const a)
    L hL ht (fun e ↦ (hweak e).2.2.2)
  have heq : g = fun x ↦ a * p x := by
    funext x
    rw [show p x = g x / a from congrFun hp x, mul_div_cancel₀ _ hs.scale_pos.ne']
  let G : FunR := ⟨g, by
    rw [heq]
    exact contMDiff_const.mul p.contMDiff⟩
  have hfull (e : Chart n X) :=
    hs.positive.gradientSq_of_ae_projection f G p e (d := d) (a := a) (L e)
      (by
        filter_upwards [he e, hproj e] with y hy hy'
        exact ⟨hy, hy'⟩)
      (fun z hz ↦ by
        obtain ⟨_, _, _, _, hQ, hv'⟩ := (hweak e).2.2.1 z hz
        exact ⟨hQ, fun v ↦ (hv' v).1⟩)
  refine ⟨b, G, p, congrFun hp, hlim, fun x ↦ (hlo x).1, hscale, ?_, fun e ↦
    ⟨he e, fun z hz ↦ ?_⟩⟩
  · intro x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have h := (hfull e _ (e.val.map_source hx)).2.2.2
    rwa [e.val.left_inv hx] at h
  exact ⟨(hfull e z hz).1, (hfull e z hz).2.1, (hfull e z hz).2.2.1⟩

/-- The potential, its smooth primitive, the projection and gradient
length are all obtained on the flow witnessing the volume equality. -/
theorem IsKahlerRicciShrinker.smooth_limit_of_volume_eq (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {σ : Fin n ≃ Fin d ⊕ Fin r} (hv : HasHorizontalVolumeEquality w Φ a σ) :
    ∃ (b : ℝ) (G p : FunR), (∀ x, p x = G x / a) ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, 0 ≤ G x) ∧ (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      ∀ e : Chart n X,
        (∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
          let z := (euclideanModelEquiv n).symm y
          limUnder atTop (rescaledMetricMatrix w Φ a e z) = metricMatrix (ddC n X p) e z) ∧
        ∀ z ∈ e.val.target,
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
          hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z := by
  obtain ⟨Ψ, -, hδ, hd⟩ := hs.exists_gradient_flow hR
  have hflow : Ψ = Φ := Flow.ext fun t x ↦
    (hδ x).eqOn (hγ x) isOpen_univ isPreconnected_univ (mem_univ 0)
      ((Ψ.map_zero_apply x).trans (Φ.map_zero_apply x).symm) (mem_univ t)
  subst Ψ
  exact hs.smooth_limit_of_ae_projection hR Φ hγ (hs.ae_projection_of_volume_eq hR Φ hγ hd hv)

end LeanGeometry.Kahler
