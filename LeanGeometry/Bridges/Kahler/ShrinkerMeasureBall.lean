module

public import LeanGeometry.Bridges.Kahler.ShrinkerProjectionDensity
public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureSection
public import LeanGeometry.Bridges.Kahler.PrimitiveFibers
import LeanGeometry.Bridges.Kahler.RegularDescent
import LeanGeometry.Bridges.Kahler.PrimitiveSmooth
import LeanGeometry.Bridges.Kahler.PrimitiveLimit
import LeanGeometry.Bridges.Kahler.TransportRestriction
import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousBound
import Mathlib.Tactic.Ring

/-! # Xu–Zhang Proposition 3.5 in regular base coordinates

One shifted limit and its descent work for all regular balls with a
holomorphic section. Each formula uses the full inverse image of the
ball. The constant multiplying the weak Levi determinant is fixed by
the pushforward with all horizontal slots occupied by the flat form.
The scalar transport and the Riemannian volumes agree before projection.

A caller may provide the orbit concavity proved by direct image
curvature. The default derives it from the variation on regular fibers.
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

/-- On each regular ball admitting a holomorphic section, the normalized
projected volumes equal the determinant measure of the weak Levi form
of the descended potential divided by the shrinker scale. The initial
measure and the vertical pushforward use the same metric and projection.
No full-measure assumption on the regular locus is needed. -/
theorem IsKahlerRicciShrinker.exists_measure_eq_of_homogeneous_projection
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
    ∃ (b : ℝ) (G : X → ℝ) (H : Y → ℝ) (p : ℝ → FunR) (T : Finset (Fin n)),
      T.card = d ∧ Continuous G ∧ ContinuousOn H (regularValues n d π i) ∧
      (∀ x, π x ∈ regularValues n d π i → G x = H (π x)) ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ t x, p t x = 2 * exp (-2 * a * t) * (∫ s in 0..t, f (Φ s x) + b)) ∧
      TendstoLocallyUniformly (fun t x ↦ p t x) (fun x ↦ G x / a) atTop ∧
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
              let ν := ρ.withDensity (fun y ↦ ENNReal.ofReal (c * (β y).det.re))
              ν = μ₀.map (q ∘ u) ∧
              ∀ s ≥ 0, let A := exp (-2 * a * s) • W + ddC n U (primitiveOn U (p s))
                let k := ENNReal.ofReal (exp (2 * a * r * s))
                ∃ hA : IsPositiveForm A,
                  k • μ(U,A,hA).map (q ∘ u) = ν ∧
                  μ₀.withDensity (fun x ↦ ENNReal.ofReal
                    (hs.positive.scalarTransport Φ (a * r) s x.val)) = k • μ(U,A,hA) := by
  obtain ⟨b,Ψ,G,hΨ,hreg,hG,hF,hlim,hd,_,_,_,_,hm⟩ := hs.exists_primitive_limit hR
  have he := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
  subst Ψ
  have hm' (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) (v : V(n)) :=
    And.intro (hm e z hz v).1 (fun t ↦ ((hm e z hz v).2 t).1)
  have hq := hπ.isClosedMap.isQuotientMap hπ.continuous honto
  obtain ⟨H,hH,hg,_⟩ := exists_regular_descended_potential w Φ hs.scale_pos hlim hG hd
    (fun e z hz v t ↦ (hm' e z hz v).2 t) σ hq (isOpen_regularValues hπ hi hh d)
    (Subset.refl _) (fun e z hz _ ↦ hh e z hz)
    (fun _ _ ↦ hπ.isCompact_preimage isCompact_singleton) hC
  let p : ℝ → FunR := fun t ↦
    ⟨_,hs.positive.contMDiff_gradient_primitive f Φ hγ t b (2 * exp (-2 * a * t))⟩
  have hp₀ : p 0 = 0 := by
    ext x
    change 2 * exp (-2 * a * 0) * (∫ t in (0 : ℝ)..0, f (Φ t x) + b) = 0
    rw [intervalIntegral.integral_same,mul_zero]
  have hcard := Fintype.card_congr σ
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show d - 1 ≤ _ by rw [Finset.card_univ,Fintype.card_fin]; omega)
  obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show d ≤ _ by rw [Finset.card_univ,Fintype.card_fin]; omega)
  rw [show n - d = r by omega] at hlog
  obtain ⟨_,_,_,_,_,hρ⟩ := hs.positive.scalarTransport_spec hs.equation Φ hγ hreg r
  refine ⟨b,G,H,p,T,hT,hG,hH,hg,hF,fun _ _ ↦ rfl,hlim,?_⟩
  intro g B e R hball hB β h ρ
  have hB' (y : E) (hy : y ∈ B) :=
    And.intro (hB y hy).1 (And.intro (hB y hy).2.1 (hB y hy).2.2.1)
  obtain ⟨U,hU,hrange,hproper,hsub⟩ := regular_open_preimage hπ hh g B hB'
  obtain ⟨y₀,δ,hδ,hball'⟩ := hball
  have hconn : IsConnected (B : Set E) := hball'.symm ▸ Metric.isConnected_ball hδ
  have hfin : volume (B : Set E) < ⊤ := hball'.symm ▸ measure_ball_lt_top
  have hU₀ : Nonempty U := by
    have hy₀ : y₀ ∈ (B : Set E) := hball'.symm ▸ Metric.mem_ball_self hδ
    obtain ⟨x,hx⟩ := honto (g.symm ((euclideanModelEquiv d).symm y₀))
    refine ⟨⟨x,(hU x).mpr ?_⟩⟩
    rw [hx]
    exact ⟨g.map_target (hB y₀ hy₀).1,by
      rw [g.right_inv (hB y₀ hy₀).1,(euclideanModelEquiv d).apply_symm_apply]
      exact hy₀⟩
  let u := fun x : U ↦ g (π x.val)
  have hσ : SigmaCompactSpace U := by
    have : LocallyCompactSpace B := B.isOpen.locallyCompactSpace
    let K := fun j ↦ Subtype.val '' compactCovering B j
    have hk : ⋃ j, K j = (B : Set E) := by
      simp only [K,← image_iUnion,iUnion_compactCovering,image_univ]
      exact Subtype.range_coe_subtype
    refine SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨fun j ↦ (q ∘ u) ⁻¹' K j,
      fun j ↦ hproper (K j) ((isCompact_compactCovering B j).image continuous_subtype_val)
        (by rintro _ ⟨v,_,rfl⟩; exact v.property),?_⟩
    rw [← preimage_iUnion,hk]
    exact eq_univ_of_forall hrange
  have hb : ContinuousOn h B :=
    (hH.comp (g.continuousOn_symm.comp (euclideanModelEquiv d).symm.continuous.continuousOn
      (fun y hy ↦ (hB y hy).1)) (fun y hy ↦ (hB y hy).2.1)).div_const a
  have hbu (z : U) : G z.val / a = h (q (u z)) := by
    have hr := (hB _ (hrange z)).2.1
    dsimp only at hr
    rw [(euclideanModelEquiv d).symm_apply_apply,g.left_inv ((hU _).mp z.property).1] at hr
    unfold h u
    rw [(euclideanModelEquiv d).symm_apply_apply,g.left_inv ((hU _).mp z.property).1,hg _ hr]
  have hbR (y : E) (hy : y ∈ B) : G (e.val.symm (R ((euclideanModelEquiv d).symm y))) / a =
      h y := by
    obtain ⟨_,hr,_,_,_,he'⟩ := hB y hy
    rw [hg _ (he'.symm ▸ hr),he']
  have hpos (y : E) (hy : y ∈ B) : (β y).PosDef ∧ 0 < (β y).det.re := by
    refine section_limit_posDef w Φ a hm' hh ?_ g B e R hB hy
    intro j z hz _
    obtain ⟨C,hC₀,hb'⟩ := hs.homogeneous_differential_bound hR Φ hγ hh rate hRate
      (isCompact_singleton (x := j.val.symm z))
    exact ⟨C,hC₀,hb' j z hz (mem_singleton _)⟩
  obtain ⟨F,hf,hc,hv⟩ := hlog g B U ⟨y₀,δ,hδ,hball'⟩ hB' hU
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  have hu : Measurable (q ∘ u) := by
    refine ((euclideanModelEquiv d).continuous.comp (f := u) ?_).measurable
    exact continuous_iff_continuousAt.mpr fun z ↦
      (g.continuousAt ((hU z.val).mp z.property).1).comp (f := π ∘ (Subtype.val : U → X))
        (hπ.continuous.comp continuous_subtype_val).continuousAt
  let W := restrictClosed w U
  let hW := positive_restrictClosed hs.positive U
  have htrans (s : ℝ) :
      let ε := exp (-2 * a * s)
      let A := ε • W + ddC n U (primitiveOn U (p s))
      ∀ hA : IsPositiveForm A,
        μ(U,W,hW).withDensity (fun x ↦ ENNReal.ofReal
          (hs.positive.scalarTransport Φ (a * r) s x.val)) =
            ENNReal.ofReal ((ε ^ r)⁻¹) • μ(U,A,hA) :=
    hs.positive.withDensity_restricted_primitive Φ a s (p s)
      (fun e z hz ↦ (hd s e z hz).2) U
      (inv_nonneg.mpr (pow_nonneg (Real.exp_pos _).le _)) (fun e z hz _ ↦ hρ e z hz s)
  have hu' (j : Chart n U) (z : V(n)) (hz : z ∈ j.val.target) :=
    (hsub j z hz).1
  obtain ⟨_,hβ,⟨c,hc₀,hV,hν,hs'⟩,_⟩ := measure_eq_and_ae_frame_of_section hs.positive Φ
    hs.scale_pos (fun s e j z hz hy ↦ (hreg s e j z hz hy).1.differentiableAt two_ne_zero)
    p (fun x ↦ G x / a) hp₀ hlim hd hm' σ S T (by omega) hT U u hu'
    (fun j z hz ↦ (hsub j z hz).2) B hproper hrange hconn hfin h hb hbu e R
    (fun y hy ↦ ⟨(hB y hy).2.2.2.1,(hB y hy).2.2.2.2.1.of_le (by simp)⟩)
    hbR ((ae_restrict_mem B.isOpen.measurableSet).mono fun y hy ↦ (hpos y hy).2) F hf hc
    (fun s hs' hA ↦ by
      have hm'' := hv s hs'
      rw [htrans s hA] at hm''
      exact (Measure.map_smul _ hu.aemeasurable).symm.trans hm'')
  refine ⟨fun y hy ↦ (hpos y hy).1,hβ,U,hU,hU₀,hσ,hu',c,hc₀,hV,hν,?_⟩
  intro s hs₀ A k
  obtain ⟨hA,he'⟩ := hs' s hs₀
  refine ⟨hA,he',?_⟩
  have hscale : (exp (-2 * a * s) ^ r)⁻¹ = exp (2 * a * r * s) := by
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    ring
  simpa only [hscale] using htrans s hA

end LeanGeometry.Kahler
