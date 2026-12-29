module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureBall
public import LeanGeometry.Bridges.Kahler.ShrinkerCountable
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureRestriction
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureTransport
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureGluing
import LeanGeometry.Bridges.Kahler.GradientFlow

/-! # Xu–Zhang Proposition 3.5 on the regular base

The measures on the regular locus are written as measures on the base
restricted to that locus. Every regular point admits a ball with a
holomorphic section. In each such ball the common measure is computed
from the weak Levi matrix and the vertical mixed volume of the original
projection. The formula uses the same shifted primitive at every time.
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

/-- The normalized pushforwards of the rescaled metrics coincide for every
nonnegative time with the projected original volume on the regular locus.
On every regular ball with section their common value is the determinant
measure of the descended weak Levi form with the same vertical weight.
This holds in all base and fiber dimensions. -/
theorem IsKahlerRicciShrinker.exists_measure_eq_on_regularValues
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
            ∃ c : ℝ, 0 < c ∧
              (μ₀.withDensity (fun x ↦ ENNReal.ofReal (horizontalMixedDensity W Q W T x))).map
                (q ∘ u) = ENNReal.ofReal c • ρ ∧
              let D := g.source ∩ g ⁻¹' ((euclideanModelEquiv d) ⁻¹' (B : Set _))
              ν.restrict D =
                (ρ.withDensity (fun y ↦ ENNReal.ofReal (c * (β y).det.re))).map
                  (g.symm ∘ (euclideanModelEquiv d).symm) := by
  intro S M
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let := hs.complete.sigmaCompactSpace
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V(n) X
  obtain ⟨b,G,H,p,T,hT,hG,hH,hg,hF,hp,hlim,hball⟩ :=
    hs.exists_measure_eq_of_homogeneous_projection hR Φ hγ σ hπ honto hi hh hC rate hRate hlog
  let ν := (M.map π).restrict S
  refine ⟨b,G,H,p,T,ν,hT,hG,hH,hg,hF,hp,hlim,rfl,?_,?_⟩
  · intro s hs₀ A k
    obtain ⟨Ψ,_,hΨ,hreg⟩ := hs.exists_gradient_flow hR
    have he := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
    subst Ψ
    obtain ⟨hm,hA,htrans⟩ := hs.positive.volume_eq_scalarTransport_of_primitive hs.equation Φ
      hγ hreg b s (p s) (hp s) r
    refine ⟨hm,hA,?_,htrans⟩
    let ρ := fun x ↦ ENNReal.ofReal (hs.positive.scalarTransport Φ (a * r) s x)
    have hρ : Measurable ρ :=
      ((hs.positive.scalarTransport_spec hs.equation Φ hγ hreg r).1.comp
        (continuous_const (y := s) |>.prodMk continuous_id)).measurable.ennreal_ofReal
    rw [← Measure.restrict_smul,← Measure.map_smul _ hπ.continuous.measurable.aemeasurable,
      show k • μ(X,A,hA) = M.withDensity ρ from htrans]
    refine restrict_regularValues_eq_of_balls σ hπ honto hi hh _ _ ?_
    intro g B e R hB hsec D
    obtain ⟨_,_,U,hU,hU₀,hσ,_,c,_,_,hν,hmeas⟩ := hball g B e R hB hsec
    let : MeasurableSpace U := borel U
    let : BorelSpace U := ⟨rfl⟩
    let P := q ∘ (fun x : U ↦ g (π x.val))
    have hP : Measurable P := by
      refine ((euclideanModelEquiv d).continuous.comp
        (f := fun x : U ↦ g (π x.val)) ?_).measurable
      exact continuous_iff_continuousAt.mpr fun z ↦
        (g.continuousAt ((hU z.val).mp z.property).1).comp (f := π ∘ (Subtype.val : U → X))
          (hπ.continuous.comp continuous_subtype_val).continuousAt
    obtain ⟨hA',he',hvol⟩ := hmeas s hs₀
    have hi' := hs.positive.map_volume_on_base_chart hπ.continuous g B U hU
      (fun _ ↦ 1) measurable_const
    simp only [withDensity_const,one_smul] at hi'
    have ht := hs.positive.map_volume_on_base_chart hπ.continuous g B U hU ρ hρ
    dsimp only [ρ] at ht
    rw [hvol] at ht
    exact ht.trans ((congrArg (Measure.map (g.symm ∘ (euclideanModelEquiv d).symm))
      ((Measure.map_smul _ hP.aemeasurable).trans (he'.trans hν))).trans hi'.symm)
  intro g B e R hB hsec β h ρ
  obtain ⟨hpos,hβ,U,hU,hU₀,hσ,hu,c,hc,hV,hν,_⟩ := hball g B e R hB hsec
  refine ⟨hpos,hβ,U,hU,hU₀,hσ,hu,c,hc,hV,?_⟩
  intro D
  have hsub : D ⊆ S := by
    rintro y ⟨hy,hy'⟩
    have h' := (hsec (q (g y)) hy').2.1
    rwa [(euclideanModelEquiv d).symm_apply_apply,g.left_inv hy] at h'
  unfold ν
  rw [Measure.restrict_restrict_of_subset hsub,hν]
  have ht := hs.positive.map_volume_on_base_chart hπ.continuous g B U hU
    (fun _ ↦ 1) measurable_const
  simp only [withDensity_const,one_smul] at ht
  exact ht

end LeanGeometry.Kahler
