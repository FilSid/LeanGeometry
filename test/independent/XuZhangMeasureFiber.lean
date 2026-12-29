import LeanGeometry.Bridges.Kahler.ShrinkerMeasureComponentFlow
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureTransport
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFlow
import LeanGeometry.Bridges.Kahler.GradientFlow
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import LeanGeometry.Geometry.Kahler.HomogeneousGradient
import LeanGeometry.Geometry.Kahler.PrimitiveBall
import Mathlib.Util.AssertNoSorry

/-! Independent applications of Xu–Zhang Proposition 3.5. The local
density uses the Riemannian mass of each entire fibre. Descent is tested
separately for separating coordinates and a component quotient. -/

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
local notation "vol(" k "," Z "," W "," hw ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel k) (M := Z) (realMetricOfPositive W hw)

/-- A section through any regular point supplies a neighbourhood bearing the
limit density, with one common positive Riemannian fibre volume throughout.
Both the normalized metric projection and the measure transport use this ν. -/
private theorem regular_fibre_density (hs : IsKahlerRicciShrinker w f a)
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
    let M := vol(n,X,w,hs.positive)
    ∃ (Φ : Flow ℝ X) (b : ℝ) (G : X → ℝ) (H : Y → ℝ) (p : ℝ → FunR) (ν : Measure Y),
      (∀ x, hs.positive.IsGradientCurveOn f (fun s ↦ Φ s x) univ) ∧
      TendstoLocallyUniformly (fun s x ↦ exp (-2 * a * s) * (f (Φ s x) + b)) G atTop ∧
      (∀ s x, p s x = 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b)) ∧
      TendstoLocallyUniformly (fun s x ↦ p s x) (fun x ↦ G x / a) atTop ∧
      ContinuousOn H S ∧ (∀ x, π x ∈ S → G x = H (π x)) ∧
      ν = (M.map π).restrict S ∧
      (∀ s ≥ 0, let A := exp (-2 * a * s) • w + ddC n X (p s)
        (∀ (e : Chart n X) z, z ∈ e.val.target →
          metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
        ∃ hA : IsPositiveForm A,
          ENNReal.ofReal (exp (2 * a * r * s)) • ((vol(n,X,A,hA).map π).restrict S) = ν) ∧
      (∀ Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) →
        IsInvariant Ψ S ∧ (∀ t y, HasHolomorphicGerm i (Ψ t) y) ∧
        ∀ s : ℝ, let ρ := fun x ↦ ENNReal.ofReal (hs.positive.scalarTransport Φ (a * r) s x)
          ((M.withDensity ρ).map π).restrict S = ν ∧
          ν = ENNReal.ofReal (exp (-2 * a * d * s)) • ν.map (Ψ (-s))) ∧
      (Function.Injective i → ∃! Ψ : Flow ℝ Y, ∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      ∀ (x : X), π x ∈ S → ∀ (g : OpenPartialHomeomorph Y V(d)),
        IsEmbeddedChartAt i g (π x) → ∀ (e : Chart n X), x ∈ e.val.source →
        ∃ (B : Opens E(d)) (R : V(d) → V(n)) (U : Opens X) (hU₀ : Nonempty U) (V₀ : ℝ), letI := hU₀
          (∃ δ > 0, (B : Set E(d)) = Metric.ball (D(d) (g (π x))) δ) ∧
          R (g (π x)) = e.val x ∧
          (∀ y ∈ B, let z := (D(d)).symm y
            z ∈ g.target ∧ g.symm z ∈ S ∧ IsEmbeddedChartAt i g (g.symm z) ∧
            R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z) ∧
          (∀ x, x ∈ U ↔ π x ∈ g.source ∧ D(d) (g (π x)) ∈ B) ∧ 0 < V₀ ∧
          (∀ y ∈ B,
            let z := (D(d)).symm y
            let F := {t : U // g (π t.val) = z}
            letI : MeasurableSpace F := borel F
            Set.range (fun t : F ↦ t.val.val) = π ⁻¹' {g.symm z} ∧
            ∃ (atlas : ChartedSpace V(n - d) F) (hK : CompactSpace F), letI := atlas
              letI := hK
              ∃ hF : IsManifold 𝓘(ℂ, V(n - d)) ω F, letI := hF
                ConnectedSpace F ∧ ∃ (b : ↥(closedForms (n - d) F)) (hb : IsPositiveForm b),
                  (∀ (l : Chart (n - d) F) (j : Chart n U) t,
                    t ∈ l.val.target → (l.val.symm t).val ∈ j.val.source →
                    let J := fderiv ℂ (fun z ↦ j.val (l.val.symm z).val) t
                    ContDiffAt ℂ ω (fun z ↦ j.val (l.val.symm z).val) t ∧
                    Function.Injective J ∧ ∀ u v, b.val l t ![u,v] =
                      (restrictClosed w U).val j (j.val (l.val.symm t).val) ![J u,J v]) ∧
                  vol(n - d,F,b,hb) univ = ENNReal.ofReal V₀) ∧
          let β := fun y : E(d) ↦
            let z := (D(d)).symm y
            let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
            Jᴴ * limUnder atTop (rescaledMetricMatrix w Φ a e (R z)) * J
          (∀ y ∈ B, (β y).PosDef) ∧
          (∀ v : V(d), let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
            LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
              (∫ y, weakLevi η (D(d) v) y * (H (g.symm ((D(d)).symm y)) / a)) =
                ∫ y, η y * L y) ∧
          ν.restrict (g.source ∩ g ⁻¹' ((D(d)) ⁻¹' (B : Set E(d)))) =
            ((volume.restrict (B : Set E(d))).withDensity
              (fun y ↦ ENNReal.ofReal (2 ^ d * V₀ * (β y).det.re))).map
                (g.symm ∘ (D(d)).symm) := by
  intro S M
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let := hs.complete.sigmaCompactSpace
  let σ : Fin n ≃ Fin d ⊕ Fin r := Fintype.equivOfCardEq (by simpa using hn)
  obtain ⟨Φ, _, hγ, hreg⟩ := hs.exists_gradient_flow hR
  obtain ⟨b,G,H,p,_,ν,_,_,hH,hG,hlim,hp,hlimp,hν,htime,hflow,hball⟩ :=
    hs.exists_common_measure_with_fiber_volume hR Φ hγ σ hπ honto hi hh hc rate hRate
  refine ⟨Φ,b,G,H,p,ν,hγ,hlim,hp,hlimp,hH,hG,hν,?_,?_,?_,?_⟩
  · intro s hs₀
    obtain ⟨hm,hA,he,_⟩ := htime s hs₀
    exact ⟨hm,hA,he⟩
  · intro Ψ heq
    obtain ⟨hinv,hscale⟩ := hflow Ψ heq
    obtain ⟨_,hgerm,_⟩ := hs.positive.homogeneous_base_flow_of_equivariant Φ hγ
      (fun t e q z hz hx ↦ (hreg t e q z hz hx).1.differentiableAt two_ne_zero)
      hπ.continuous honto hh (fun j ↦ (rate j : ℂ)) hRate Ψ heq
    refine ⟨hinv,hgerm,?_⟩
    intro s ρ
    have hsc := measure_scaling_of_nonnegative_time Ψ ν (-2 * a * d) hscale s
    have hS : MeasurableSet S := (isOpen_regularValues hπ hi hh d).measurableSet
    have ht := hs.positive.map_scalarTransport_eq_of_equivariant hs.equation Φ hγ hreg
      hπ.continuous Ψ heq hS hinv hn s
    subst ν
    exact ⟨ht.trans hsc.symm,hsc⟩
  · intro hinj
    obtain ⟨Ψ, ⟨he,_⟩, _⟩ := hs.positive.existsUnique_homogeneous_gradient_quotient Φ hγ
      (fun t e q z hz hx ↦ (hreg t e q z hz hx).1.differentiableAt two_ne_zero)
      (hπ.isClosedMap.isQuotientMap hπ.continuous honto) hinj
      (fun e z hz ↦ (hh e z hz).differentiableAt (by simp)) (fun j ↦ (rate j : ℂ)) hRate
    refine ⟨Ψ,he,?_⟩
    intro Ξ hΞ
    apply Flow.ext
    intro t y
    obtain ⟨x,rfl⟩ := honto y
    exact (hΞ t x).symm.trans (he t x)
  intro x hx g hg e he
  obtain ⟨B,_,R,_,hR₀,_,_,hB,_,hsec,_⟩ :=
    exists_regular_inverse_ball σ hπ hi hh e he hg hx
  obtain ⟨hpos,hβ,U,hU,hU₀,_,_,V₀,hV₀,hfib,_,hlocal⟩ :=
    hball g B e R ⟨_,hB⟩ hsec
  refine ⟨B,R,U,hU₀,V₀,hB,hR₀,hsec,hU,hV₀,?_,hpos,hβ,hlocal⟩
  intro y hy z F
  obtain ⟨hrange,atlas,hK,hF,hconn,b',hb',hpull,hvol⟩ := hfib y hy
  refine ⟨hrange,atlas,hK,hF,hconn,b',hb',hpull,?_⟩
  rwa [hb'.measureOfVolume_volume] at hvol

/-- The component criterion supplies both connected fibres and the
real-time base action, even without separation by i. -/
private theorem component_transport (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hn : n = d + r) (hπ : IsProperMap π) (honto : Function.Surjective π)
    (hi : Continuous i)
    (hc : ∀ x, π ⁻¹' {π x} = connectedComponentIn ((i ∘ π) ⁻¹' {i (π x)}) x)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * i (π (e.val.symm z)) j) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    letI := hs.complete.sigmaCompactSpace
    let S := regularValues n d π i
    let M := vol(n,X,w,hs.positive)
    let ν := (M.map π).restrict S
    ∃ (Φ : Flow ℝ X) (Ψ : Flow ℝ Y),
      (∀ x, hs.positive.IsGradientCurveOn f (fun s ↦ Φ s x) univ) ∧
      (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ Ξ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ξ t (π x)) → Ξ = Ψ) ∧
      (∀ t y j, i (Ψ t y) j = Complex.exp ((rate j : ℂ) * t) * i y j) ∧
      (∀ t y, HasHolomorphicGerm i (Ψ t) y) ∧ IsInvariant Ψ S ∧
      ∀ s : ℝ, let ρ := fun x ↦ ENNReal.ofReal (hs.positive.scalarTransport Φ (a * r) s x)
        ((M.withDensity ρ).map π).restrict S = ν ∧
        ν = ENNReal.ofReal (exp (-2 * a * d * s)) • ν.map (Ψ (-s)) := by
  intro S M ν
  let σ : Fin n ≃ Fin d ⊕ Fin r := Fintype.equivOfCardEq (by simpa using hn)
  obtain ⟨Φ,_,hγ,_⟩ := hs.exists_gradient_flow hR
  obtain ⟨Ψ,⟨heq,hdiag,hgerm,hinv,hsc⟩,_⟩ :=
    hs.existsUnique_component_measure_flow hR Φ hγ σ hπ honto hi hc hh rate hRate
  refine ⟨Φ,Ψ,hγ,heq,?_,fun t y j ↦ congrFun (hdiag t y) j,hgerm,hinv,hsc⟩
  intro Ξ hΞ
  apply Flow.ext
  intro t y
  obtain ⟨x,rfl⟩ := honto y
  exact (hΞ t x).symm.trans (heq t x)

/-- Test the concrete affine projection supplied by the separate fibration
result. All base points are regular, so there is no restriction in the
measure identity. The rescaled metric equality extends to every real time. -/
private theorem affine_transport [Nonempty X] (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    letI : MeasurableSpace X := borel X
    letI := hs.complete.sigmaCompactSpace
    let M := vol(n,X,w,hs.positive)
    ∃ (d : ℕ) (π : X → V(d)) (Φ : Flow ℝ X) (b : ℝ) (p : ℝ → FunR),
      letI : MeasurableSpace V(d) := borel V(d)
      let Ψ := diagonalFlow (fun _ : Fin d ↦ (a : ℂ))
      let ν := M.map π
      d ≤ n ∧ IsProperMap π ∧ Function.Surjective π ∧ regularValues n d π id = univ ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun s ↦ Φ s x) univ) ∧
      (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ s x, p s x = 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b)) ∧
      ∀ s : ℝ, let A := exp (-2 * a * s) • w + ddC n X (p s)
        (∀ (e : Chart n X) z, z ∈ e.val.target →
          metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
        ∃ hA : IsPositiveForm A,
          ENNReal.ofReal (exp (2 * a * (n - d : ℕ) * s)) • (vol(n,X,A,hA).map π) = ν ∧
          ν = ENNReal.ofReal (exp (-2 * a * d * s)) • ν.map (Ψ (-s)) := by
  intro M
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := hs.complete.sigmaCompactSpace
  let : ConnectedSpace X := ⟨inferInstance⟩
  obtain ⟨d,Φ,π,hd,hγ,hπ,honto,_,hh,_,hc,hS,hRate,heq,_⟩ := hs.exists_homogeneous_submersion hR
  let : MeasurableSpace V(d) := borel V(d)
  let : BorelSpace V(d) := ⟨rfl⟩
  have hn : n = d + (n - d) := (Nat.add_sub_of_le hd).symm
  obtain ⟨Φ',b,_,_,p,ν,hγ',_,hp,_,_,_,hν,_,hflow,_,_⟩ :=
    regular_fibre_density hs hR hn hπ honto (continuous_id (X := V(d))) hh
      (fun y _ ↦ (hc y).2.2) (fun _ ↦ a) hRate
  have he := hs.positive.gradient_flow_eq f Φ' Φ hγ' hγ
  subst Φ'
  obtain ⟨Φ',_,hγ',hreg⟩ := hs.exists_gradient_flow hR
  have he := hs.positive.gradient_flow_eq f Φ' Φ hγ' hγ
  subst Φ'
  have ht := (hflow _ heq).2.2
  rw [hS,Measure.restrict_univ] at hν
  subst ν
  refine ⟨d,π,Φ,b,p,hd,hπ,honto,hS,hγ,heq,hp,?_⟩
  intro s A
  obtain ⟨hm,hA,hV⟩ := hs.positive.volume_eq_scalarTransport_of_primitive hs.equation Φ hγ
    hreg b s (p s) (hp s) (n - d)
  obtain ⟨htr,hsc⟩ := ht s
  refine ⟨hm,hA,?_,hsc⟩
  rw [hS,Measure.restrict_univ] at htr
  rw [← Measure.map_smul _ hπ.continuous.measurable.aemeasurable,hV]
  exact htr

assert_no_sorry IsPositiveForm.measureOfVolume_chart
assert_no_sorry IsPositiveForm.map_horizontalMixedDensity_eq_fiber_integral
assert_no_sorry IsPositiveForm.fiber_volume_of_horizontal_mixed
assert_no_sorry IsKahlerRicciShrinker.exists_fiber_volume_of_regular_mixed_measure
assert_no_sorry IsKahlerRicciShrinker.exists_common_measure_with_fiber_volume
assert_no_sorry IsKahlerRicciShrinker.existsUnique_component_measure_flow
assert_no_sorry regular_fibre_density
assert_no_sorry component_transport
assert_no_sorry affine_transport

#print axioms IsPositiveForm.measureOfVolume_chart
#print axioms IsPositiveForm.map_horizontalMixedDensity_eq_fiber_integral
#print axioms IsPositiveForm.fiber_volume_of_horizontal_mixed
#print axioms IsKahlerRicciShrinker.exists_fiber_volume_of_regular_mixed_measure
#print axioms IsKahlerRicciShrinker.exists_common_measure_with_fiber_volume
#print axioms IsKahlerRicciShrinker.existsUnique_component_measure_flow
#print axioms regular_fibre_density
#print axioms component_transport
#print axioms affine_transport
