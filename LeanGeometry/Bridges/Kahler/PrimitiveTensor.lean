module

public import LeanGeometry.Bridges.Kahler.PrimitiveLimit
public import LeanGeometry.Bridges.Kahler.PrimitivePairing
public import LeanGeometry.Geometry.Kahler.PrimitiveTransport
import LeanGeometry.Geometry.Kahler.PrimitiveGradient

/-! # The common potential and weak Hermitian tensor of a Kähler shrinker

Xu–Zhang §3, before identifying any fibration. One normalized flow
produces a continuously differentiable potential and a nonnegative
Hermitian form with locally integrable coefficients. The latter is
the complex Hessian of the potential divided by the shrinker scale,
in the sense of tests on complex lines.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open Filter Set KAWA Matrix Real MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff Distributions ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

/-- Existence of a common limit tensor and potential. All matrix limits
are pointwise. Local uniform convergence is obtained for the potentials,
their first derivatives and the primitives. -/
theorem exists_weak_metric_limit (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ),
      let F (t : ℝ) (x : X) := exp (-2 * a * t) * (f (Φ t x) + b)
      let U (s : ℝ) (x : X) := 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b)
      let M := rescaledMetricMatrix w Φ a
      let A := fun e z ↦ limUnder atTop (M e z)
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z)) ∧
      Continuous G ∧ TendstoLocallyUniformly F G atTop ∧
      TendstoLocallyUniformly U (fun x ↦ G x / a) atTop ∧
      (∀ x, 0 ≤ G x ∧ ∀ t, G x ≤ F t x) ∧
      (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      (∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
        ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
          exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
            exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v]) ∧
      (∀ (e q : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ q.val.source →
        let P := q.val ∘ e.val.symm
        let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
        A e z = Jᴴ * A q (P z) * J) ∧
      (∀ (s : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ s (e.val.symm z) ∈ q.val.source →
        let P := q.val ∘ Φ s ∘ e.val.symm
        let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
        Jᴴ * A q (P z) * J = exp (2 * a * s) • A e z) ∧
      ∀ e : Chart n X,
        let g := G ∘ e.val.symm
        ContDiffOn ℝ 1 g e.val.target ∧
        TendstoLocallyUniformlyOn (fun t ↦ fderiv ℝ (F t ∘ e.val.symm)) (fderiv ℝ g)
          atTop e.val.target ∧
        (∀ z ∈ e.val.target, let Q := hs.positive.chartGradient f e z
          Tendsto (M e z) atTop (𝓝 (A e z)) ∧ (A e z).PosSemidef ∧
          (metricMatrix w e z - A e z).PosSemidef ∧ (∀ t, (M e z t - A e z).PosSemidef) ∧
          fderiv ℝ g z Q = 2 * a * g z ∧ ∀ v,
            fderiv ℝ g z v = 2 * (star Q ⬝ᵥ (A e z *ᵥ v)).re ∧
            fderiv ℝ g z v ^ 2 ≤ 2 * a * g z * (2 * (star v ⬝ᵥ (A e z *ᵥ v)).re)) ∧
        ∀ v : V,
          let D := potentialDomain e ⊤
          let L (y : E) := 2 * (star v ⬝ᵥ (A e ((euclideanModelEquiv n).symm y) *ᵥ v)).re
          LocallyIntegrableOn L D volume ∧ ∀ η : 𝓓(D, ℝ),
            (∫ y, weakLevi η (euclideanModelEquiv n v) y * (G ((euclideanChart e).symm y) / a)) =
              ∫ y, η y * L y := by
  obtain ⟨b,Φ,G,hγ,hreg,hG,hlim,hU,hd,_,hlo,hscale,_,hp⟩ := hs.exists_primitive_limit hR
  have hΦ (t : ℝ) (e q : Chart n X) (z : V) (hz : z ∈ e.val.target)
      (hq : Φ t (e.val.symm z) ∈ q.val.source) :
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z :=
    (hreg t e q z hz hq).1.differentiableAt two_ne_zero
  have hm (e : Chart n X) (z : V) (hz : z ∈ e.val.target) (v : V) :
      let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t := ⟨(hp e z hz v).1, fun t ↦ ((hp e z hz v).2 t).1⟩
  refine ⟨b,Φ,G,hγ,hreg,hG,hlim,hU,hlo,hscale,hd,?_,?_,?_⟩
  · exact fun e q _ hz hq ↦ rescaledMetricMatrix_limit_change w Φ a hΦ hm e q hz hq
  · exact fun s e q _ hz hq ↦ rescaledMetricMatrix_limit_flow w Φ a hΦ hm e q hz s hq
  intro e g
  have ht (z : V) (hz : z ∈ e.val.target) :=
    tendsto_rescaledMetricMatrix w Φ a e hz (hm e z hz)
  have hg := hs.positive.contDiffOn_rescaled_limit f Φ hγ hG
    (fun x ↦ (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)) e
    (fun t q z hz hq ↦ (hreg t e q z hz hq).1) (hm e)
  refine ⟨hg.1,hg.2.1,?_,?_⟩
  · intro z hz Q
    obtain ⟨ht',hn,hb,hle,hpair,hdiag⟩ := ht z hz
    obtain ⟨hQ,hgrad⟩ := hg.2.2 z hz
    refine ⟨ht',hn,hb,hle,hQ,fun v ↦ ⟨?_,?_⟩⟩
    · have h := hpair Q (Complex.I • v)
      rw [mulVec_smul,dotProduct_smul,smul_eq_mul,Complex.I_mul_im] at h
      exact tendsto_nhds_unique (hgrad v).1 h
    rw [← hdiag]
    exact (hgrad v).2
  intro v D L
  let K := fun y : E ↦ ⨅ t, exp (-2 * a * t) *
    pullbackPairing w (Φ t) e ((euclideanModelEquiv n).symm y) v (Complex.I • v)
  have he (y : E) (hy : y ∈ D) : K y = L y := (ht _ hy.1).2.2.2.2.2 v
  obtain ⟨_,hi,hweak⟩ := weakLevi_limit_of_rescaled_pullback w Φ hs.scale_pos hU e v
    (fun s z hz ↦ ⟨(hd s e z hz).1,(hd s e z hz).2 v (Complex.I • v)⟩) (fun z hz ↦ hm e z hz v)
  refine ⟨hi.congr ((ae_restrict_mem D.isOpen.measurableSet).mono he),?_⟩
  intro η
  refine (hweak η).trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
  by_cases hy : y ∈ D
  · exact congrArg (fun x ↦ η y * x) (he y hy)
  simp only [η.zero_on_compl hy,Pi.zero_apply,zero_mul]

end LeanGeometry.Kahler.IsKahlerRicciShrinker
