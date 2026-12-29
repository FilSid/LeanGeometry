module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureGlobal
public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureRegular
public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureDescent
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFlow
import LeanGeometry.Bridges.Kahler.GradientFlow

/-! # Xu–Zhang Proposition 3.5 with the metric fiber volume and normalized transport

A single projection, primitive and descended measure serve all nonnegative
times. The reference base measure in coordinates is Euclidean volume, so
the Hermitian determinant carries the conventional factor 2^d. Any
equivariant descent acts on the same regular locus with the expected
measure scaling, even if the homogeneous coordinates fail to separate
points outside the regular charts.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d r m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T3Space X] [PreconnectedSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

/-- The normalized projected volumes and the measure of the limiting
weak Levi form agree on the regular locus for all nonnegative times.
Every regular ball with section has a common positive metric fiber volume,
realized on every fiber there. The claim also identifies the pullback by
any equivariant flow on the base. -/
theorem IsKahlerRicciShrinker.exists_common_measure_with_fiber_volume
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Function.Surjective π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * i (π (e.val.symm z)) j)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π i d :=
        hs.hasConcaveProjectionDensities_of_regular_fibers hR Φ hγ hπ honto hh hC) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    letI := hs.complete.sigmaCompactSpace
    let S := regularValues n d π i
    let M := μ(X,w,hs.positive)
    ∃ (b : ℝ) (G : X → ℝ) (H : Y → ℝ) (p : ℝ → FunR) (T : Finset (Fin n)) (ν : Measure Y),
      T.card = d ∧ Continuous G ∧ ContinuousOn H S ∧
      (∀ x, π x ∈ S → G x = H (π x)) ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ t x, p t x = 2 * exp (-2 * a * t) * (∫ s in 0..t, f (Φ s x) + b)) ∧
      TendstoLocallyUniformly (fun t x ↦ p t x) (fun x ↦ G x / a) atTop ∧
      ν = (M.map π).restrict S ∧
      (∀ s ≥ 0, let A := exp (-2 * a * s) • w + ddC n X (p s)
        let k := ENNReal.ofReal (exp (2 * a * r * s))
        (∀ (e : Chart n X) z, z ∈ e.val.target →
          metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
        ∃ hA : IsPositiveForm A, k • ((μ(X,A,hA).map π).restrict S) = ν ∧
          k • μ(X,A,hA) = M.withDensity (fun x ↦ ENNReal.ofReal
            (hs.positive.scalarTransport Φ (a * r) s x))) ∧
      (∀ Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) →
        IsInvariant Ψ S ∧ ∀ s ≥ 0,
          ν = ENNReal.ofReal (exp (-2 * a * d * s)) • ν.map (Ψ (-s))) ∧
      ∀ (g : OpenPartialHomeomorph Y V(d)) (B : Opens E) (e : Chart n X) (R : V(d) → V(n)),
        (∃ y δ, 0 < δ ∧ (B : Set E) = Metric.ball y δ) →
        (∀ y ∈ B, let z := (euclideanModelEquiv d).symm y
          z ∈ g.target ∧ g.symm z ∈ regularValues n d π i ∧ IsEmbeddedChartAt i g (g.symm z) ∧
          R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z) →
        let β := fun y : E ↦
          let z := (euclideanModelEquiv d).symm y
          let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
          Jᴴ * limUnder atTop (rescaledMetricMatrix w Φ a e (R z)) * J
        let h := fun y : E ↦ H (g.symm ((euclideanModelEquiv d).symm y)) / a
        let ρ := volume.restrict (B : Set E)
        (∀ y ∈ B, (β y).PosDef) ∧
        (∀ v : V(d), let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
          LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
            (∫ y, weakLevi η (q v) y * h y) = ∫ y, η y * L y) ∧
        ∃ U : Opens X, (∀ x, x ∈ U ↔ π x ∈ g.source ∧ q (g (π x)) ∈ B) ∧
          ∃ (hU : Nonempty U) (hσ : SigmaCompactSpace U),
          letI := hU
          letI := hσ
          letI : MeasurableSpace U := borel U
          let u := fun x : U ↦ g (π x.val)
          ∃ hu : ∀ (j : Chart n U) z, z ∈ j.val.target → ContDiffAt ℂ ω (u ∘ j.val.symm) z,
            let W := restrictClosed w U
            let Q := ∑ j, ddC n U (smoothProjectionSq u hu j)
            let μ₀ := μ(U,W,positive_restrictClosed hs.positive U)
            ∃ V_F : ℝ, 0 < V_F ∧
              (∀ y ∈ B,
                let v := (euclideanModelEquiv d).symm y
                let F := {x : U // g (π x.val) = v}
                Set.range (fun x : F ↦ x.val.val) = π ⁻¹' {g.symm v} ∧
                ∃ (atlas : ChartedSpace V(n - d) F) (hK : CompactSpace F), letI := atlas
                  letI := hK
                  ∃ hF : IsManifold 𝓘(ℂ, V(n - d)) ω F, letI := hF
                    ConnectedSpace F ∧ ∃ (b : ↥(closedForms (n - d) F)) (hb : IsPositiveForm b),
                      (∀ (e : Chart (n - d) F) (j : Chart n U) t,
                        t ∈ e.val.target → (e.val.symm t).val ∈ j.val.source →
                        ContDiffAt ℂ ω (fun z ↦ j.val (e.val.symm z).val) t ∧
                        Function.Injective (fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t) ∧
                        ∀ u s, b.val e t ![u,s] =
                          (restrictClosed w U).val j (j.val (e.val.symm t).val)
                            ![fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t u,
                              fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t s]) ∧
                      (hb.measureOfVolume hb.volume) univ = ENNReal.ofReal V_F) ∧
              (μ₀.withDensity (fun x ↦ ENNReal.ofReal (horizontalMixedDensity W Q W T x))).map
                (q ∘ u) = ENNReal.ofReal (2 ^ d * V_F) • ρ ∧
              let D := g.source ∩ g ⁻¹' ((euclideanModelEquiv d) ⁻¹' (B : Set _))
              ν.restrict D =
                (ρ.withDensity (fun y ↦ ENNReal.ofReal (2 ^ d * V_F * (β y).det.re))).map
                  (g.symm ∘ (euclideanModelEquiv d).symm) := by
  intro S M
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let := hs.complete.sigmaCompactSpace
  obtain ⟨b,G,H,p,T,ν,hT,hG,hH,hg,hF,hp,hlim,hν,hvol,hball⟩ :=
    hs.exists_measure_eq_on_regularValues hR Φ hγ σ hπ honto hi hh hC rate hRate hlog
  refine ⟨b,G,H,p,T,ν,hT,hG,hH,hg,hF,hp,hlim,hν,hvol,?_,?_⟩
  · intro Ψ heq
    obtain ⟨Φ',_,hΦ',hreg⟩ := hs.exists_gradient_flow hR
    have he := hs.positive.gradient_flow_eq f Φ Φ' hγ hΦ'
    subst Φ'
    have hinv : IsInvariant Ψ S :=
      (hs.positive.homogeneous_base_flow_of_equivariant Φ hγ
        (fun t e j z hz hj ↦ (hreg t e j z hz hj).1.differentiableAt (by simp))
        hπ.continuous honto hh (fun j ↦ rate j) hRate Ψ heq).2.2 d
    refine ⟨hinv, ?_⟩
    intro s hs₀
    have hn : n = d + r := by
      simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr σ
    have hS : MeasurableSet S := (isOpen_regularValues hπ hi hh d).measurableSet
    have hflow := hs.positive.map_scalarTransport_eq_of_equivariant hs.equation Φ hγ hreg
      hπ.continuous Ψ heq hS hinv hn s
    obtain ⟨-,hA,hproj,htrans⟩ := hvol s hs₀
    dsimp only at hflow
    rw [← hν, ← htrans, Measure.map_smul _ hπ.continuous.measurable.aemeasurable,
      Measure.restrict_smul, hproj] at hflow
    exact hflow
  intro g B e R hB hsec β h ρ
  obtain ⟨hpos,hβ,U,hU,hU₀,hσ,hu,c,hc,hV,hlocal⟩ := hball g B e R hB hsec
  obtain ⟨V_F,hVF,hcV,hfiber⟩ :=
    hs.exists_fiber_volume_of_regular_mixed_measure hπ honto hh hC g B U
      (fun y hy ↦ ⟨(hsec y hy).1, (hsec y hy).2.1, (hsec y hy).2.2.1⟩) hU T hT hu hc hV
  subst c
  exact ⟨hpos,hβ,U,hU,hU₀,hσ,hu,V_F,hVF,hfiber,hV,hlocal⟩

end LeanGeometry.Kahler
