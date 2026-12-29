module

public import LeanGeometry.Bridges.Kahler.ShrinkerRadialMeasure
public import LeanGeometry.Bridges.Kahler.ShrinkerNormalizedFamily
public import LeanGeometry.Bridges.Kahler.ShrinkerRadialFiberVolume
public import LeanGeometry.Bridges.Kahler.ShrinkerSubmersionProduct

/-! # The regular Xu–Zhang argument for a given holomorphic family

The proof starts from the geometric family alone. A single choice of
linear coordinates on its base fixes the projection before the
anticanonical direct image is formed. This projection is then used in
the orbit, volume, horizontal and metric product arguments. No
whole-space projection construction or simple connectivity is needed
in this passage.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set MeasureTheory Function
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise TensorProduct

universe u
attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
local notation "N(" Z ")" => {x // Z x = 0}
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

/-- With a specified radial normalization and continuous pushforward
density, the measure, horizontal geometry and product use exactly the
given projection. The equivariance rates are arbitrary. -/
theorem IsKahlerRicciShrinker.exists_aligned_product_of_radial_density
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {d : ℕ} {π : X → V(d)} (hd : d ≤ n) (hπ : IsProperMap π) (ho : Function.Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z)
    (hr : regularValues n d π id = univ) (hC : ∀ y, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    (heq : ∀ t x, π (Φ t x) = diagonalFlow (fun j ↦ (rate j : ℂ)) t (π x))
    {c : ℝ} (hRad : TendstoLocallyUniformly
      (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + c))
      (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d)
    {m : V(d) → ℝ} (hm : Continuous m) (hm₀ : ∀ y, 0 ≤ m y)
    (hmap : letI : MeasurableSpace X := borel X
            letI := hs.complete.sigmaCompactSpace
            (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ π) =
              (volume : Measure E(d)).withDensity (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y)))) :
    (letI : MeasurableSpace X := borel X
     letI := hs.complete.sigmaCompactSpace
     let ν := μ(w,hs.positive).map π
     let Ψ := diagonalFlow (fun j ↦ (rate j : ℂ))
     (∀ s : ℝ, ν = ENNReal.ofReal (exp (-2 * a * d * s)) • ν.map (Ψ (-s))) ∧
     ∀ s ≥ 0, ∃ (A : ↥(closedForms n X)) (hA : IsPositiveForm A),
       (∀ (e : Chart n X) z, z ∈ e.val.target →
         metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
       ENNReal.ofReal (exp (2 * a * (n - d : ℕ) * s)) • (μ(A,hA).map π) = ν) ∧
    ∃ G p : FunR, (∀ x, p x = G x / a) ∧
      (∀ x, G x = (a / 2) * ∑ j, ‖π x j‖ ^ 2) ∧
      (∀ x, 2 * p x = ∑ j, ‖π x j‖ ^ 2) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      (∀ e : Chart n X,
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
        ∀ (y : E(n)), S y ∈ e.val.target → ∀ u v b,
          let P := fun x (s : E(n)) ↦
            T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S s)
          chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
          chartRealCurvature w e y u v (P y b) = 0) ∧
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace V(n - d) M)
      (_ : IsManifold I(n - d) ω M) (b : ↥(closedForms (n - d) M))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), M; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × M) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n - d) M) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      (∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2) ∧
      (∀ x, (φ x).1 = π x) ∧
      (∀ y, φ '' (π ⁻¹' {y}) = {y} ×ˢ (univ : Set M)) ∧
      (∀ y, m y = m 0) ∧
      (letI : MeasurableSpace X := borel X
       letI := hs.complete.sigmaCompactSpace
       (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ π) =
         ENNReal.ofReal (m 0) • (volume : Measure E(d))) ∧
      (∀ (e : Chart n X) (y : E(n)), S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
          T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v)) ∧
      ∀ x, G x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 := by
  obtain ⟨hflow, b, q, J, -, -, -, hvol, -⟩ := hs.measure_eq_of_radial_limit hR Φ hγ hd
    hπ ho hh hr hC rate hRate heq hRad hlog
  obtain ⟨hm₀, _, hμ, _⟩ := hs.fiber_volume_eq_of_radial_limit hR Φ hγ hd hπ ho hh hr hC
    rate hRate heq hRad hlog hm hm₀ hmap
  obtain ⟨G, p, s, r, hZ, hI, hDs, hDr, hss, hrr, hsr, hdZ, hHess,
    hpG, hrad, hnorm, hsquare, hgeom⟩ :=
    hs.regular_geometry_with_frame_of_radial_limit hR Φ hγ hd hπ ho hh hr hC rate
      hRate hRad hlog
  obtain ⟨M, t, h3, hK, hconn, C, hM, wM, F, σ, φ, hb, hprod, hRic, hpot, hφ, hslice⟩ :=
    hs.exists_product_of_parallel_submersion hR s r π hZ hh hI hDs hDr hss hrr hsr hdZ
      ⟨0, hπ.isCompact_preimage isCompact_singleton⟩ G p hrad hnorm (fun e z hz ↦ ((hgeom e).2.1 z hz).2.2.1)
  refine ⟨⟨hflow, ?_⟩,
    G, p, hpG, hrad, hnorm, hsquare, hgeom, M, t, h3, hK, hconn, C, hM, wM, F, σ,
    φ, hb, hprod, hRic, hpot, hφ, hslice, hm₀, hμ, hHess, ?_⟩
  · intro u hu
    obtain ⟨hmat, hA, h, _⟩ := hvol u hu
    exact ⟨_, hA, hmat, h⟩
  intro x
  rw [hφ, hrad]

/-- The XZ volume and splitting proof, for any proper homogeneous
holomorphic submersion with a holomorphic trivialization. The product
preserves every original fiber, with its label changed by one linear
equivalence chosen before computing the density. -/
theorem IsKahlerRicciShrinker.exists_aligned_product_of_trivialized_submersion
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {d : ℕ} (Z : X → V(d)) (hZ : IsProperMap Z)
    (hhZ : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hrZ : regularValues n d Z id = univ)
    (hRateZ : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (a : ℂ) * Z (e.val.symm z) j)
    (ht :
      ∃ (_ : CompactSpace N(Z)) (_ : ConnectedSpace N(Z))
        (_ : ChartedSpace V(n - d) N(Z)) (_ : IsManifold I(n - d) ω N(Z))
        (b : ↥(closedForms (n - d) N(Z))) (_hb : IsPositiveForm b)
        (_P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (τ : V(d) × N(Z) ≃ₜ X),
        (∀ y x, Z (τ (y,x)) = y) ∧ (∀ x, τ (0,x) = x.val) ∧
        ContMDiff (I(d).prod I(n - d)) I(n) ω τ ∧
        ContMDiff I(n) (I(d).prod I(n - d)) ω τ.symm) :
    ∃ A : V(d) ≃L[ℂ] V(d), let π := A ∘ Z
      d ≤ n ∧
      IsProperMap π ∧ Surjective π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z) ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      regularValues n d π id = univ ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
        fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
          (a : ℂ) * π (e.val.symm z) j) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      (∃ b : ℝ, TendstoLocallyUniformly
        (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b))
        (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop) ∧
      ∃ m : V(d) → ℝ, ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
        (letI : MeasurableSpace X := borel X
         letI := hs.complete.sigmaCompactSpace
         (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ π) =
           (volume : Measure E(d)).withDensity
             (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p)))) ∧
        (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v, Complex.I • v])) ∧
        (∀ t y, m (diagonalFlow (fun _ ↦ Complex.I * (a : ℂ)) t y) = m y) ∧
        (∀ (α B : ℝ), 0 < B → ∀ y,
          let h := logDiagonalFlowDensity m (fun _ ↦ a) α B y
          ConcaveOn ℝ (Ici 0) h ∧ ((∃ l, ∀ t ≥ 0, l ≤ h t) →
            MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t)) ∧
        HasConcaveProjectionDensities hs.positive
          (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d ∧
        (∃ (_ : CompactSpace N(π)) (_ : ConnectedSpace N(π))
          (_ : ChartedSpace V(n - d) N(π)) (_ : IsManifold I(n - d) ω N(π))
          (b : ↥(closedForms (n - d) N(π))) (hb : IsPositiveForm b)
          (P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (L : V(d) × N(π) ≃ₜ X) (C : ℝ),
          0 < C ∧ (∀ y x, π (L (y,x)) = y) ∧ (∀ x, L (0,x) = x.val) ∧
          ContMDiff (I(d).prod I(n - d)) I(n) ω L ∧
          ContMDiff I(n) (I(d).prod I(n - d)) ω L.symm ∧
          ∀ y, ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ L (y,p))),
            (∀ (e : Chart (n - d) N(π)) p, p ∈ e.val.source →
              (E 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ]
                anticanonicalFrame (directFamilyChart P L.toOpenPartialHomeomorph e) (L (y,p))) ∧
            ∀ Γ : PositiveVolume (n - d) N(π),
              letI : MeasurableSpace N(π) := borel N(π)
              let H := fun p ↦ anticanonicalNormSq hs.positive.volume Γ p (L (y,p)) ((E 1).val p)
              Integrable H (hb.measureOfVolume Γ) ∧
                m y = C * ∫ p, H p ∂hb.measureOfVolume Γ) ∧
        (letI : MeasurableSpace X := borel X
         letI := hs.complete.sigmaCompactSpace
         let ν := μ(w,hs.positive).map π
         let Ψ := diagonalFlow (fun _ : Fin d ↦ (a : ℂ))
         (∀ s : ℝ, ν = ENNReal.ofReal (exp (-2 * a * d * s)) • ν.map (Ψ (-s))) ∧
         ∀ s ≥ 0, ∃ (A : ↥(closedForms n X)) (hA : IsPositiveForm A),
           (∀ (e : Chart n X) z, z ∈ e.val.target →
             metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
           ENNReal.ofReal (exp (2 * a * (n - d : ℕ) * s)) • (μ(A,hA).map π) = ν) ∧
        ∃ G p : FunR, (∀ x, p x = G x / a) ∧
          (∀ x, G x = (a / 2) * ∑ j, ‖π x j‖ ^ 2) ∧
          (∀ x, 2 * p x = ∑ j, ‖π x j‖ ^ 2) ∧
          (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
          (∀ e : Chart n X,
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
            ∀ (y : E(n)), S y ∈ e.val.target → ∀ u v b,
              let P := fun x (s : E(n)) ↦
                T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S s)
              chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
              chartRealCurvature w e y u v (P y b) = 0) ∧
        ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M)
          (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace V(n - d) M)
          (_ : IsManifold I(n - d) ω M) (b : ↥(closedForms (n - d) M))
          (F : C^∞⟮𝓘(ℝ, V(n - d)), M; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
          (φ : X ≃ₜ V(d) × M) (hb : IsKahlerRicciShrinker b F a),
          IsHolomorphicProduct w b σ φ ∧
          (∀ (g : Chart (n - d) M) z, z ∈ g.val.target →
            ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
          (∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2) ∧
          (∀ x, (φ x).1 = π x) ∧
          (∀ y, φ '' (π ⁻¹' {y}) = {y} ×ˢ (univ : Set M)) ∧
          (∀ y, m y = m 0) ∧
          (letI : MeasurableSpace X := borel X
           letI := hs.complete.sigmaCompactSpace
           (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ π) =
             ENNReal.ofReal (m 0) • (volume : Measure E(d))) ∧
          (∀ (e : Chart n X) (y : E(n)), S y ∈ e.val.target → ∀ v,
            chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
              T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v)) ∧
          ∀ x, G x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 := by
  obtain ⟨A, hd, hπ, ho, hm, hh, hsub, hC, hr, hRate, heq, ⟨c, hRad⟩,
    m, hsm, hp, hmap, hcurv, hrot, hconc, hlog, hL⟩ :=
    hs.exists_direct_image_of_trivialized_submersion hR Φ hγ Z hZ hhZ hrZ hRateZ ht
  have h := hs.exists_aligned_product_of_radial_density hR Φ hγ hd hπ ho hh hr
    (fun y ↦ (hC y).2.2) (fun _ ↦ a) hRate heq hRad hlog hsm.continuous
    (fun y ↦ (hp y).le) hmap
  exact ⟨A, hd, hπ, ho, hm, hh, hsub, hC, hr, hRate, heq, ⟨c, hRad⟩,
    m, hsm, hp, hmap, hcurv, hrot, hconc, hlog, hL, h⟩

end LeanGeometry.Kahler
