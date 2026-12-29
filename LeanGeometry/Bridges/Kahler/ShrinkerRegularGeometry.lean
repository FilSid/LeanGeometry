module

public import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousProjection
public import LeanGeometry.Bridges.Kahler.HorizontalBackwardFlat
public import LeanGeometry.Geometry.Kahler.HorizontalSubmersionMetric
import LeanGeometry.Geometry.Kahler.HorizontalCoordinateRate

/-! # The horizontal metric of the original equivariant submersion

For a radial potential on the regular base the rescaled limit recovers
the base metric. The projection obtained from volume saturation then
identifies the metric horizontal spaces of the given map itself. The
trace, covariant derivative and curvature use the same limit tensor.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set MeasureTheory
open Real (exp)
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

attribute [local instance] realEuclideanModel_manifold
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- The choice of a constant added to the potential has no effect on
a limit under exponential contraction. Only pointwise convergence is needed. -/
theorem eq_of_tendsto_exp_mul_add {g : ℝ → ℝ} {a b c u v : ℝ} (ha : 0 < a)
    (hu : Tendsto (fun t ↦ exp (-a * t) * (g t + b)) atTop (𝓝 u))
    (hv : Tendsto (fun t ↦ exp (-a * t) * (g t + c)) atTop (𝓝 v)) : u = v := by
  have h : Tendsto (fun t ↦ exp (-a * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop ha tendsto_id)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique (hu.sub hv) ?_
  simpa only [zero_mul] using ((h.mul_const (b - c)).congr'
    (show (fun t ↦ exp (-a * t) * (b - c)) =ᶠ[atTop]
      fun t ↦ exp (-a * t) * (g t + b) - exp (-a * t) * (g t + c) from
        Eventually.of_forall fun t ↦ by ring))

/-- The original base projection is a Riemannian submersion with
parallel flat horizontal distribution. Its Hermitian Gram matrix has
coefficient one half and its underlying real metric has coefficient one. -/
theorem IsKahlerRicciShrinker.regular_geometry_of_radial_limit
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {π : X → V(d)} (hd : d ≤ n) (hπ : IsProperMap π) (ho : Function.Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z)
    (hr : regularValues n d π id = univ) (hC : ∀ y, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    {c : ℝ} (hRad : TendstoLocallyUniformly
      (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + c))
      (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d) :
    ∃ G p : FunR, (∀ x, p x = G x / a) ∧
      (∀ x, G x = (a / 2) * ∑ j, ‖π x j‖ ^ 2) ∧
      (∀ x, 2 * p x = ∑ j, ‖π x j‖ ^ 2) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      ∀ e : Chart n X,
        (∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
          limUnder atTop (rescaledMetricMatrix w Φ a e (S y)) = metricMatrix (ddC n X p) e (S y)) ∧
        (∀ z ∈ e.val.target,
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          let D := fderiv ℂ (π ∘ e.val.symm) z
          let J := LinearMap.toMatrix' D.toLinearMap
          P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
          hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z ∧
          2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X G) e z).trace.re = 2 * a * d ∧
          metricMatrix hs.positive.ricci e z * P = 0 ∧
          metricMatrix (ddC n X p) e z = (1 / 2 : ℝ) • (Jᴴ * J) ∧
          (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧
          (∀ v, v ∈ range P.mulVec ↔
            ∀ u, D u = 0 → realMetricPairing (w.val e z) (T u) (T v) = 0) ∧
          (∀ u v, v ∈ range P.mulVec → realMetricPairing (w.val e z) (T u) (T v) =
            ⟪euclideanModelEquiv d (D u), euclideanModelEquiv d (D v)⟫) ∧
          BijOn D (range P.mulVec) univ) ∧
        ∀ (y : E), S y ∈ e.val.target → ∀ u v b,
          let P := fun x (s : E) ↦
            T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S s)
          chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
          chartRealCurvature w e y u v (P y b) = 0 := by
  let τ : Fin n ≃ Fin d ⊕ Fin (n - d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_sub_of_le hd])
  obtain ⟨b, G, p, hp, hl, -, -, hG, hlim⟩ :=
    hs.parallel_limit_of_homogeneous_projection hR Φ hγ τ hπ ho (continuous_id (X := V(d))) hh
      (fun _ ↦ ae_of_all _ fun _ ↦ by rw [hr]; exact mem_univ _) (fun y _ ↦ hC y) rate hRate hlog
  have hq (x : X) : G x = (a / 2) * ∑ j, ‖π x j‖ ^ 2 := by
    exact eq_of_tendsto_exp_mul_add (b := b) (c := c) (g := fun t ↦ f (Φ t x)) (mul_pos zero_lt_two hs.scale_pos)
      (by simpa only [neg_mul] using (hl.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x))
      (by simpa only [neg_mul] using (hRad.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x))
  have hnorm (x : X) : 2 * p x = ∑ j, ‖π x j‖ ^ 2 := by
    rw [hp, hq, ← mul_div_assoc, div_eq_iff hs.scale_pos.ne']
    ring
  refine ⟨G, p, hp, hq, hnorm, hG, fun e ↦ ⟨(hlim e).1, ?_, ?_⟩⟩
  · intro z hz
    have hreg : π (e.val.symm z) ∈ regularValues n d π id := by rw [hr]; exact mem_univ _
    have hsurj : Function.Surjective (fderiv ℂ (π ∘ e.val.symm) z) :=
      hreg.2 (OpenPartialHomeomorph.refl V(d))
        ⟨mem_univ _, contDiffAt_id, id, contDiffAt_id, EventuallyEq.rfl⟩ e z hz rfl
    obtain ⟨hP, ht, hQ, hΔ, hRic⟩ := (hlim e).2.1 z hz
    obtain ⟨hk, horth, -, hi, hb⟩ :=
      hs.positive.horizontal_isometry_of_half_sum_norm_sq π hh p hnorm e hz hsurj hP
    exact ⟨hP, ht, hQ, hΔ, hRic, metricMatrix_ddC_half_sum_norm_sq π hh p hnorm e hz,
      hk, horth, hi, hb⟩
  intro y hy u v b
  exact ⟨(hlim e).2.2 y hy u v, hs.chartRealCurvature_projection_eq_zero_of_limit G p hp hG
    (d := d) (fun e z hz ↦ ⟨((hlim e).2.1 z hz).1, ((hlim e).2.1 z hz).2.1,
      ((hlim e).2.1 z hz).2.2.1⟩) e hy u v b⟩

end LeanGeometry.Kahler
