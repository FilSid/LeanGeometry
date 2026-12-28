module

public import LeanGeometry.Bridges.Kahler.PrimitiveRegular
public import LeanGeometry.Geometry.Kahler.ScalarTransport
public import LeanGeometry.Bridges.Kahler.GlobalMonotonicity
import LeanGeometry.Bridges.Kahler.PrimitiveSmooth
import LeanGeometry.Geometry.Kahler.PrimitiveHessian

/-! # Projected scalar transport and the horizontal volume equality

For the actual soliton flow the normalized Jacobian comes from the
integrated scalar curvature. The lower estimate on the projection
controls the determinant on every regular holomorphic section.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open scoped Manifold ContDiff ComplexOrder Topology

variable {n d r m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V" => (Fin n → ℂ)

/-- The horizontal determinant identity for a shrinking soliton with
the pointwise ambient projection estimate and log-concavity of the
projected scalar transport. The flow and descended potential are the
same witnesses as in the weak metric limit. -/
theorem IsKahlerRicciShrinker.horizontalVolumeEquality_of_projection_lower_bound
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e j : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ j.val.source →
      let F := fun s ↦ j.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (b : ℝ) (G : X → ℝ)
    (hlim : TendstoLocallyUniformly (fun (s : ℝ) (x : X) ↦
      2 * Real.exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b)) (fun x ↦ G x / a) atTop)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hdim : 0 < d)
    (hπ : IsProperMap π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (H : Y → ℝ) (hH : ContinuousOn H (regularValues n d π i))
    (hG : ∀ x, π x ∈ regularValues n d π i → G x = H (π x))
    (hbound : ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (hlog : HasConcaveProjectionDensities hs.positive (hs.positive.scalarTransport Φ (a * r)) π i d) :
    HasHorizontalVolumeEquality w Φ a σ := by
  let p : ℝ → C^∞⟮𝓘(ℝ, V), X; ℝ⟯ := fun t ↦
    ⟨_,hs.positive.contMDiff_gradient_primitive f Φ hγ t b (2 * Real.exp (-2 * a * t))⟩
  have hp₀ : p 0 = 0 := by
    ext x
    change 2 * Real.exp (-2 * a * 0) * (∫ t in (0 : ℝ)..0, f (Φ t x) + b) = 0
    rw [intervalIntegral.integral_same,mul_zero]
  have hm (e : Chart n X) z (hz : z ∈ e.val.target) (v : V) :
      let M (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone M ∧ ∀ t, 0 ≤ M t := by
    have h := hs.antitone_rescaled_pullbackPairing hR Φ hγ hreg e hz v
    exact ⟨h.1,fun t ↦ (h.2 t).1⟩
  obtain ⟨_,_,_,_,_,hρ⟩ := hs.positive.scalarTransport_spec hs.equation Φ hγ hreg r
  exact horizontalVolumeEquality_of_regular_projection hs.positive Φ hs.scale_pos
    (fun s e j z hz hy ↦ (hreg s e j z hz hy).1.differentiableAt two_ne_zero)
    p G hp₀ hlim (fun t e z hz ↦ hs.positive.rescaled_pullback_eq f Φ hγ hreg a b t e hz)
    hm σ hdim hπ hi hh hregular H hH hG
    (positiveSectionLimits_of_lower_bound w Φ a hm hh hbound)
    _ (fun e z hz t _ ↦ hρ e z hz t) hlog

end LeanGeometry.Kahler
