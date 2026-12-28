module

public import LeanGeometry.Bridges.Kahler.PrimitiveProjection
public import LeanGeometry.Bridges.Kahler.PrimitiveZero
import LeanGeometry.Bridges.Kahler.PrimitiveLimit
import LeanGeometry.Bridges.Kahler.RegularDescent
import LeanGeometry.Geometry.Kahler.GradientField
import LeanGeometry.Geometry.Kahler.GradientVelocity
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

/-! # Horizontal volume equality for a prescribed gradient flow

Uniqueness identifies the given gradient flow with the one used to
construct the metric limit. On the regular locus the limiting potential
descends by connectedness of the compact fibers. The argument includes
a zero-dimensional base without any transport or lower estimate there.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter Set
open scoped Manifold ContDiff ComplexOrder Topology

attribute [local instance] realEuclideanModel_manifold
variable {n d r m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Equality of any two global flows satisfying the same chartwise
gradient equation. No regularity in the initial data is needed. -/
theorem IsPositiveForm.gradient_flow_eq [T2Space X] (hw : IsPositiveForm w)
    (f : FunR) (Φ Ψ : Flow ℝ X)
    (hΦ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΨ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Ψ t x) univ) :
    Φ = Ψ := by
  let v := hw.scaledGradientField (ContMDiffMap.const 1) f
  have hv (x : X) : v x = (euclideanModelEquiv n
      (hw.chartGradient f (achart V x) (chartAt V x x)) : TangentSpace J x) := by
    rw [show v x = _ from hw.scaledGradientField_apply (ContMDiffMap.const 1) f x,
      show (ContMDiffMap.const 1 : FunR) x = 1 from rfl, one_smul]
  have hi (γ : ℝ → X) (hγ : hw.IsGradientCurveOn f γ univ) :
      IsMIntegralCurve (I := J) γ v := by
    intro t
    rw [hv]
    exact hasMFDerivAt_iff_chart_velocity.mpr
      ⟨(hγ t trivial).1,(hγ t trivial).2 (achart V (γ t)) (mem_chart_source _ _)⟩
  refine Flow.ext fun t x ↦ ?_
  exact congrFun (DifferentialGeometry.Analysis.ODE.integralCurve_eq_of_agree (t₀ := 0)
    v (v.contMDiff.of_le (by simp)) (hi _ (hΦ x)) (hi _ (hΨ x))
    ((Φ.map_zero_apply x).trans (Ψ.map_zero_apply x).symm)) t

/-- For a fixed gradient flow, connected regular fibers and the two
estimates on positive-dimensional regular charts give the horizontal
volume equality. All estimates are for that same flow. -/
theorem IsKahlerRicciShrinker.horizontalVolumeEquality_of_regular_fibers
    [T3Space X] [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Function.Surjective π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (hbound : 0 < d → ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (hlog : 0 < d →
      HasConcaveProjectionDensities hs.positive (hs.positive.scalarTransport Φ (a * r)) π i d) :
    HasHorizontalVolumeEquality w Φ a σ := by
  obtain ⟨b,Ψ,G,hΨ,hreg,hG,_,hlim,hd,_,_,_,_,hm⟩ := hs.exists_primitive_limit hR
  have he := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
  subst Ψ
  rcases Nat.eq_zero_or_pos d with h | h
  · subst d
    exact horizontalVolumeEquality_of_zero_base hs.positive Φ hs.scale_pos hlim (hG.div_const a) hd
      (fun e z hz v ↦ ⟨(hm e z hz v).1,fun t ↦ ((hm e z hz v).2 t).1⟩) σ hπ hregular
  have hq := hπ.isClosedMap.isQuotientMap hπ.continuous honto
  obtain ⟨H,hH,hg,_⟩ := exists_regular_descended_potential w Φ hs.scale_pos hlim hG hd
    (fun e z hz v t ↦ ((hm e z hz v).2 t).1) σ hq (isOpen_regularValues hπ hi hh d)
    (Subset.refl _) (fun e z hz _ ↦ hh e z hz)
    (fun _ _ ↦ hπ.isCompact_preimage isCompact_singleton) hC
  exact hs.horizontalVolumeEquality_of_projection_lower_bound hR Φ hγ hreg b G hlim σ h
    hπ hi hh hregular H hH hg (hbound h) (hlog h)

/-- Ricci positivity at one point gives compactness under the same
regular projection estimates. No regularity condition at that point
is needed. -/
theorem IsKahlerRicciShrinker.compactSpace_of_regular_fibers
    [T3Space X] [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Function.Surjective π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (hbound : 0 < d → ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (hlog : 0 < d →
      HasConcaveProjectionDensities hs.positive (hs.positive.scalarTransport Φ (a * r)) π i d)
    (hp : ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v]) :
    CompactSpace X := by
  have : Nonempty X := hp.elim fun e h ↦ h.elim fun z _ ↦ ⟨e.val.symm z⟩
  obtain ⟨x,hx⟩ := exists_regular_point_of_chart_ae hregular
  obtain ⟨q,hq⟩ := hx.1
  obtain ⟨_,Ψ,_,hΨ,hreg,_⟩ := hs.exists_primitive_limit hR
  have he := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
  subst Ψ
  have hv := hs.horizontalVolumeEquality_of_regular_fibers hR Φ hγ σ hπ honto hi hh hregular
    hC hbound hlog
  exact hs.compactSpace_of_ae_volume_eq hR Φ hγ hreg hv hp hπ honto q hq.1

end LeanGeometry.Kahler
