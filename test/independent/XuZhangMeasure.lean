import LeanGeometry.Bridges.Kahler.ShrinkerMeasureGlobal
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFlow
import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousProjection
import LeanGeometry.Bridges.Kahler.GradientFlow
import LeanGeometry.Geometry.Kahler.HomogeneousGradient
import LeanGeometry.Geometry.Kahler.HorizontalHessian
import LeanGeometry.Geometry.Kahler.FiberSubmersion
import Mathlib.Util.AssertNoSorry

/-! Independent use of the regular-base measure identity and the parallel limit in
Xu–Zhang §3. The local normalizing coefficient is tested against its mixed
pushforward. No identification with the Riemannian volume of a fibre is assumed. -/

open LeanGeometry.Kahler KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open Real (exp)
open scoped Manifold ContDiff Topology ENNReal Distributions ComplexOrder

attribute [local instance] realEuclideanModel_manifold

variable {n d r m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T3Space X] [PreconnectedSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → Fin m → ℂ}

local notation "V(" k ")" => (Fin k → ℂ)
local notation "E(" k ")" => EuclideanSpace ℂ (Fin k)
local notation "D(" k ")" => euclideanModelEquiv k
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "vol(" Z "," W "," hw ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive W hw)

/-- A single flow and descended potential work for the mixed determinant,
the normalized time slices and, on a conull regular locus, the smooth
parallel projection. Separation is required only to construct the base flow. -/
private theorem projected_measure_and_limit (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hn : n = d + r) (hπ : IsProperMap π) (honto : Function.Surjective π)
    (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hc : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * i (π (e.val.symm z)) j) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    letI := hs.complete.sigmaCompactSpace
    let S := regularValues n d π i
    let M := vol(X,w,hs.positive)
    ∃ (Φ : Flow ℝ X) (b : ℝ) (G : X → ℝ) (H : Y → ℝ) (U : ℝ → FunR)
        (ν : Measure Y) (T : Finset (Fin n)),
      (∀ x, hs.positive.IsGradientCurveOn f (fun s ↦ Φ s x) univ) ∧
      TendstoLocallyUniformly (fun s x ↦ exp (-2 * a * s) * (f (Φ s x) + b)) G atTop ∧
      (∀ s x, U s x = 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b)) ∧
      TendstoLocallyUniformly (fun s x ↦ U s x) (fun x ↦ G x / a) atTop ∧
      ContinuousOn H S ∧ (∀ x, π x ∈ S → G x = H (π x)) ∧
      ν = (M.map π).restrict S ∧ T.card = d ∧
      (∀ s ≥ 0, let A := exp (-2 * a * s) • w + ddC n X (U s)
        (∀ (e : Chart n X) z, z ∈ e.val.target →
          metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
        ∃ hA : IsPositiveForm A,
          ENNReal.ofReal (exp (2 * a * r * s)) • ((vol(X,A,hA).map π).restrict S) = ν) ∧
      (∀ (g : OpenPartialHomeomorph Y V(d)) (B : Opens E(d))
          (e : Chart n X) (R : V(d) → V(n)),
        (∃ y δ, 0 < δ ∧ (B : Set E(d)) = Metric.ball y δ) →
        (∀ y ∈ B, let z := (D(d)).symm y
          z ∈ g.target ∧ g.symm z ∈ S ∧ IsEmbeddedChartAt i g (g.symm z) ∧
          R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z) →
        let β := fun y : E(d) ↦
          let z := (D(d)).symm y
          let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
          Jᴴ * limUnder atTop (rescaledMetricMatrix w Φ a e (R z)) * J
        let ρ := volume.restrict (B : Set E(d))
        (∀ y ∈ B, (β y).PosDef) ∧
        (∀ v : V(d), let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
          LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
            (∫ y, weakLevi η (D(d) v) y * (H (g.symm ((D(d)).symm y)) / a)) =
              ∫ y, η y * L y) ∧
        ∃ W : Opens X, (∀ x, x ∈ W ↔ π x ∈ g.source ∧ D(d) (g (π x)) ∈ B) ∧
          ∃ (hW : Nonempty W) (hσ : SigmaCompactSpace W),
            letI := hW
            letI := hσ
            letI : MeasurableSpace W := borel W
            let u := fun x : W ↦ g (π x.val)
            ∃ hu : ∀ (j : Chart n W) z, z ∈ j.val.target → ContDiffAt ℂ ω (u ∘ j.val.symm) z,
              let A := restrictClosed w W
              let Q := ∑ j, ddC n W (smoothProjectionSq u hu j)
              let m₀ := vol(W,A,positive_restrictClosed hs.positive W)
              ∃ c : ℝ, 0 < c ∧
                (m₀.withDensity (fun x ↦ ENNReal.ofReal (horizontalMixedDensity A Q A T x))).map
                  (D(d) ∘ u) = ENNReal.ofReal c • ρ ∧
                ν.restrict (g.source ∩ g ⁻¹' ((D(d)) ⁻¹' (B : Set _))) =
                  (ρ.withDensity (fun y ↦ ENNReal.ofReal (c * (β y).det.re))).map
                    (g.symm ∘ (D(d)).symm)) ∧
      (Function.Injective i → ∃ Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
        IsInvariant Ψ S ∧ (∀ t y, HasHolomorphicGerm i (Ψ t) y)) ∧
      (∀ Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) → IsInvariant Ψ S →
        (∀ s : ℝ, let ρ := fun x ↦ ENNReal.ofReal (hs.positive.scalarTransport Φ (a * r) s x)
          ((M.withDensity ρ).map π).restrict S =
            ENNReal.ofReal (exp (-2 * a * d * s)) • ν.map (Ψ (-s))) ∧
        ∀ s ≥ 0, ENNReal.ofReal (exp (-2 * a * d * s)) • ν.map (Ψ (-s)) = ν) ∧
      ((∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
          π ((euclideanChart e).symm y) ∈ S) →
        ∃ F p : FunR, (∀ x, F x = G x) ∧ (∀ x, p x = G x / a) ∧
          (∀ x, hs.positive.gradientSq F x = 2 * a * G x) ∧
          ∀ e : Chart n X,
            (∀ᵐ y ∂volume.restrict (potentialDomain e ⊤), let z := (D(n)).symm y
              limUnder atTop (rescaledMetricMatrix w Φ a e z) = metricMatrix (ddC n X p) e z) ∧
            (∀ z ∈ e.val.target,
              let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
              P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
              hs.positive.chartGradient F e z = P *ᵥ hs.positive.chartGradient f e z ∧
              2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X F) e z).trace.re = 2 * a * d ∧
              metricMatrix hs.positive.ricci e z * P = 0) ∧
            ∀ y : E(n), (D(n)).symm y ∈ e.val.target → ∀ u v,
              let P := fun x (s : E(n)) ↦
                let z := (D(n)).symm x
                D(n) (((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ (D(n)).symm s)
              chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y u = P y u ∧
              chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v)) := by
  intro S M
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let := hs.complete.sigmaCompactSpace
  let σ : Fin n ≃ Fin d ⊕ Fin r := Fintype.equivOfCardEq (by simpa using hn)
  obtain ⟨Φ, _, hγ, hreg⟩ := hs.exists_gradient_flow hR
  obtain ⟨b, G, H, U, T, ν, hT, _, hH, hG, hlim, hU, hlimU, hν, htime, hlocal⟩ :=
    hs.exists_measure_eq_on_regularValues hR Φ hγ σ hπ honto hi hh hc rate hRate
  refine ⟨Φ, b, G, H, U, ν, T, hγ, hlim, hU, hlimU, hH, hG, hν, hT, ?_, hlocal, ?_, ?_, ?_⟩
  · intro s hs₀
    obtain ⟨hm, hA, he, _⟩ := htime s hs₀
    exact ⟨hm, hA, he⟩
  · intro hinj
    obtain ⟨Ψ, ⟨he, _, hg, hv⟩, _⟩ := hs.positive.existsUnique_homogeneous_gradient_quotient Φ hγ
      (fun t e q z hz hx ↦ (hreg t e q z hz hx).1.differentiableAt two_ne_zero)
      (hπ.isClosedMap.isQuotientMap hπ.continuous honto) hinj
      (fun e z hz ↦ (hh e z hz).differentiableAt (by simp)) (fun j ↦ (rate j : ℂ)) hRate
    exact ⟨Ψ, he, hv d, hg⟩
  · intro Ψ he hv
    have hS : MeasurableSet S := (isOpen_regularValues hπ hi hh d).measurableSet
    have ht := hs.positive.map_scalarTransport_eq_of_equivariant hs.equation Φ hγ hreg
      hπ.continuous Ψ he hS hv hn
    subst ν
    refine ⟨ht, ?_⟩
    intro s hs₀
    obtain ⟨_, hA, hmap, hvol⟩ := htime s hs₀
    rw [← ht s]
    rw [← hvol, Measure.map_smul _ hπ.continuous.measurable.aemeasurable,
      Measure.restrict_smul]
    exact hmap
  intro hfull
  obtain ⟨b', F, p, hp, hlim', _, _, hsq, hP⟩ :=
    hs.parallel_limit_of_homogeneous_projection hR Φ hγ σ hπ honto hi hh hfull hc rate hRate
  have hdecay : Tendsto (fun t : ℝ ↦ exp (-2 * a * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop (mul_pos zero_lt_two hs.scale_pos) tendsto_id)
  have heq : G = ⇑F := by
    funext x
    have h₁ := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
    have h₂ := (hlim'.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
    have h₃ := hdecay.mul_const (b - b')
    rw [zero_mul] at h₃
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique (h₁.sub h₂)
    simpa only [← mul_sub, add_sub_add_left_eq_sub] using h₃
  subst G
  refine ⟨F, p, fun _ ↦ rfl, hp, hsq, fun e ↦ ⟨(hP e).1, (hP e).2.1, ?_⟩⟩
  intro y hy u v
  exact ⟨hs.chartRealCovDeriv_eq_projection_of_limit F p hp hsq (d := d)
    (fun j z hz ↦ ⟨((hP j).2.1 z hz).1, ((hP j).2.1 z hz).2.1, ((hP j).2.1 z hz).2.2.1⟩)
    e hy u, (hP e).2.2 y hy u v⟩

assert_no_sorry IsKahlerRicciShrinker.exists_measure_eq_on_regularValues
assert_no_sorry IsKahlerRicciShrinker.parallel_limit_of_homogeneous_projection
assert_no_sorry IsPositiveForm.measureOfVolume_eq_map_of_biholomorphic
assert_no_sorry IsPositiveForm.withDensity_scalarTransport_eq_map
assert_no_sorry IsPositiveForm.map_scalarTransport_eq_of_equivariant
assert_no_sorry projected_measure_and_limit

#print axioms IsKahlerRicciShrinker.exists_measure_eq_on_regularValues
#print axioms IsKahlerRicciShrinker.parallel_limit_of_homogeneous_projection
#print axioms IsPositiveForm.measureOfVolume_eq_map_of_biholomorphic
#print axioms IsPositiveForm.withDensity_scalarTransport_eq_map
#print axioms IsPositiveForm.map_scalarTransport_eq_of_equivariant
#print axioms projected_measure_and_limit
