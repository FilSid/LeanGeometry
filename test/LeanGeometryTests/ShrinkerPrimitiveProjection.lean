module

import LeanGeometry.Bridges.Kahler.PrimitiveProjection
import Mathlib.Util.AssertNoSorry

/-! # Volume equality for shrinking solitons from scalar transport -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open scoped Manifold ContDiff ComplexOrder Topology

variable {n d r m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V" => (Fin n → ℂ)

example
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
    HasHorizontalVolumeEquality w Φ a σ :=
  IsKahlerRicciShrinker.horizontalVolumeEquality_of_projection_lower_bound hs hR Φ hγ hreg b G hlim σ hdim hπ hi hh hregular H hH hG hbound hlog

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.horizontalVolumeEquality_of_projection_lower_bound
