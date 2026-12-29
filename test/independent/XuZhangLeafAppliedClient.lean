import LeanGeometry.Geometry.Kahler.HorizontalRadial
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import LeanGeometry.Bridges.Kahler.ShrinkerRegularGeometry
import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousBound

open KAWA LeanGeometry.Kahler Matrix Filter Set MeasureTheory
open scoped Topology Manifold ContDiff RealInnerProductSpace
namespace LeafLocalReview
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X] {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

theorem test_horizontal_joint {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (π : X → Fin d → ℂ) (Φ : Flow ℝ X) (c : ℝ) (G p : FunR),
      d ≤ n ∧ IsProperMap π ∧ Function.Surjective π ∧
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin d → ℂ) ω π ∧
      (∀ z, IsCompact (π ⁻¹' {z}) ∧ IsConnected (π ⁻¹' {z})) ∧
      regularValues n d π id = univ ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c)) G atTop ∧
      (∀ x, p x = G x / a) ∧ (∀ x, 2 * p x = ∑ i, ‖π x i‖ ^ 2) ∧
      ∀ e : Chart n X,
        (∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
          limUnder atTop (rescaledMetricMatrix w Φ a e (S y)) = metricMatrix (ddC n X p) e (S y)) ∧
        ∀ y : E, S y ∈ e.val.target →
          let P := fun x : E ↦ (metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)
          let F := euclideanModelEquiv d ∘ (π ∘ e.val.symm) ∘ S
          P y ^ 2 = P y ∧ (P y).trace = (d : ℂ) ∧
          (∀ u v, chartRealMetric (ddC n X p) e y u v = ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫) ∧
          (∀ u, chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y u =
            T (P y *ᵥ S u)) ∧
          ∀ (U V : E → E), DifferentiableAt ℝ U y → DifferentiableAt ℝ V y →
            (∀ᶠ x in 𝓝 y, S (U x) ∈ range (P x).mulVec) →
            (∀ᶠ x in 𝓝 y, S (V x) ∈ range (P x).mulVec) →
            S (VectorField.lieBracket ℝ U V y) ∈ range (P y).mulVec ∧
            S (chartRealCovDeriv w e V y (U y)) ∈ range (P y).mulVec := by
  obtain ⟨d, φ, q, hdn, hφ, hpr, hsur, hhol, hchart, -, hc, hreg, hd, -, ⟨b, hb⟩,
    _, -, -, -, -, -, -, hconc, -⟩ := hs.exists_direct_image_submersion hR
  let σ : Fin n ≃ Fin d ⊕ Fin (n - d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_sub_of_le hdn])
  have hbound (x : X) := hs.homogeneous_differential_bound hR φ hφ hchart
    (fun _ ↦ a) hd (isCompact_singleton (x := x))
  obtain ⟨c, G, p, hp, hG, -, -, hslope, ht⟩ := hs.smooth_limit_of_regular_fibers
    hR φ hφ σ hpr hsur (continuous_id (X := Fin d → ℂ)) hchart
    (fun _ ↦ ae_of_all _ fun _ ↦ hreg.symm ▸ mem_univ _)
    (fun z _ ↦ (hc z).2.2)
    (by
      intro _ e z hze _
      obtain ⟨K,hK,hest⟩ := hbound (e.val.symm z)
      exact ⟨K,hK,hest e z hze (mem_singleton _)⟩)
    (fun _ ↦ hconc)
  have hnorm (x : X) : 2 * p x = ∑ i, ‖q x i‖ ^ 2 := by
    have hlim : G x = (a / 2) * ∑ i, ‖q x i‖ ^ 2 :=
      eq_of_tendsto_exp_mul_add (g := fun t ↦ f (φ t x)) (b := c) (c := b)
        (mul_pos zero_lt_two hs.scale_pos)
        (by simpa only [neg_mul] using
          (hG.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x))
        (by simpa only [neg_mul] using
          (hb.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x))
    rw [hp, hlim, ← mul_div_assoc, div_eq_iff hs.scale_pos.ne']
    ring
  have hH := hs.chartRealCovDeriv_eq_projection_of_limit G p hp hslope (d := d)
    (fun e z hz ↦ ⟨((ht e).2 z hz).1, ((ht e).2 z hz).2.1, ((ht e).2 z hz).2.2.1⟩)
  refine ⟨d, q, φ, c, G, p, hdn, hpr, hsur, hhol, hc, hreg, hφ, hG, hp, hnorm,
    fun e ↦ ⟨(ht e).1, ?_⟩⟩
  intro y hy P F
  have hyP := (ht e).2 _ hy
  refine ⟨hyP.1, hyP.2.1, chartRealMetric_ddC_half_sum_norm_sq q hchart p hnorm e hy,
    hH e hy, ?_⟩
  intro U V hu hv hU hV
  have hfixed (W : E → E) (hW : ∀ᶠ x in 𝓝 y, S (W x) ∈ range (P x).mulVec) :
      ∀ᶠ x in 𝓝 y, P x *ᵥ S (W x) = S (W x) := by
    filter_upwards [hW, (S).continuous.continuousAt.eventually
      (e.val.open_target.eventually_mem hy)] with x hx hx'
    exact (hs.positive.chartRealMetric_sub_kernel_iff (ddC n X p) e hx' _).mp
      ((hs.positive.chartRealMetric_sub_kernel_iff_mem_range (ddC n X p) e hx' _
        ((ht e).2 _ hx').1).mpr hx)
  obtain ⟨hL,hD⟩ := hs.positive.horizontal_of_half_sum_norm_sq q hchart p hnorm e hy
    hu hv (hfixed U hU) (hfixed V hV) hyP.1
  exact ⟨⟨_,hL⟩, ⟨_,hD⟩⟩

#print axioms LeafLocalReview.test_horizontal_joint
end LeafLocalReview
