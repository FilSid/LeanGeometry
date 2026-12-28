module

public import LeanGeometry.Bridges.Kahler.PrimitiveTensor
public import LeanGeometry.Bridges.Kahler.FiberBlocks
public import LeanGeometry.Bridges.Kahler.RegularDescent
public import LeanGeometry.Geometry.Kahler.HomogeneousGradient

/-! # The weak metric limit over a homogeneous quotient

The projection need only have connected fibers at regular values.
Homogeneous ambient coordinates supply the analytic action on the
entire base, including singular values. The descended potential is
only used over the regular locus.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set KAWA Matrix MeasureTheory TopologicalSpace Topology
open Real (exp)
open scoped Manifold ContDiff Distributions ComplexOrder

variable {n d k r : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {p : Y → Fin d → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

/-- The flow, potential, tensor, descended flow and descended potential
share their witnesses. In particular the scale in the base Hessian is
the scale in the original soliton equation. -/
theorem IsKahlerRicciShrinker.exists_homogeneous_metric_limit (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hπ : IsProperMap π) (honto : Function.Surjective π) (hp : IsEmbedding p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ ((p ∘ π) ∘ e.val.symm) z (hs.positive.chartGradient f e z) i =
        c i * p (π (e.val.symm z)) i)
    (σ : Fin n ≃ Fin k ⊕ Fin r)
    (hC : ∀ y ∈ regularValues n k π p, IsPreconnected (π ⁻¹' {y})) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ) (Ψ : Flow ℝ Y) (H : Y → ℝ),
      (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y i, p (Ψ t y) i = Complex.exp (c i * t) * p y i) ∧
      (∀ t y, HasHolomorphicGerm p (Ψ t) y) ∧
      (∀ j, IsOpen (regularValues n j π p) ∧ IsInvariant Ψ (regularValues n j π p)) ∧
      ContinuousOn H (regularValues n k π p) ∧
      (∀ x, π x ∈ regularValues n k π p → G x = H (π x)) ∧
      (∀ y ∈ regularValues n k π p, 0 ≤ H y) ∧
      (∀ t y, y ∈ regularValues n k π p → H (Ψ t y) = exp (2 * a * t) * H y) ∧
      HasLocalFiberBlocks w Φ a σ π p H ∧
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
  obtain ⟨b, Φ, G, hγ, hreg, hG, hlim, hU, hlo, hscale, hd, ht, hf, hw⟩ :=
    hs.exists_weak_metric_limit hR
  have hΦ (t : ℝ) (e q : Chart n X) z (hz : z ∈ e.val.target)
      (hq : Φ t (e.val.symm z) ∈ q.val.source) :
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z :=
    (hreg t e q z hz hq).1.differentiableAt two_ne_zero
  have hm (e : Chart n X) (z : V) (hz : z ∈ e.val.target) (v : V) :
      let W (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone W ∧ ∀ t, 0 ≤ W t := by
    have h := hs.antitone_rescaled_pullbackPairing hR Φ hγ hreg e hz v
    exact ⟨h.1, fun t ↦ (h.2 t).1⟩
  have hq := hπ.isClosedMap.isQuotientMap hπ.continuous honto
  obtain ⟨Ψ, ⟨he, hc, hhol, hi⟩, -⟩ := hs.positive.existsUnique_homogeneous_gradient_quotient
    Φ hγ hΦ hq hp.injective (fun e z hz ↦ (hh e z hz).differentiableAt (by simp)) c hwgt
  have ho := isOpen_regularValues hπ hp.continuous hh k
  obtain ⟨H, hHc, hH, -⟩ := exists_regular_descended_potential w Φ hs.scale_pos hU hG hd
    (fun e z hz v ↦ (hm e z hz v).2) σ hq ho (Set.Subset.refl _)
    (fun e z hz _ ↦ hh e z hz) (fun y _ ↦ hπ.isCompact_preimage isCompact_singleton) hC
  refine ⟨b, Φ, G, Ψ, H, he, hc, hhol, fun j ↦ ⟨isOpen_regularValues hπ hp.continuous hh j, hi j⟩,
    hHc, hH, ?_, ?_, ?_, hγ, hreg, hG, hlim, hU, hlo, hscale, hd, ht, hf, hw⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := honto y
    rw [← hH x hy]
    exact (hlo x).1
  · intro t y hy
    obtain ⟨x, rfl⟩ := honto y
    have hy' : π (Φ t x) ∈ regularValues n k π p := by rw [he]; exact hi k t hy
    rw [← he, ← hH _ hy', ← hH x hy, hscale]
  exact hasLocalFiberBlocks_of_regular_descent w Φ hs.scale_pos hU hd hm σ hπ hp.continuous hh hH

end LeanGeometry.Kahler
