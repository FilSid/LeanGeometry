module

import LeanGeometry.Bridges.Kahler.PrimitiveRegular
import Mathlib.Util.AssertNoSorry

/-! # Volume equality from regular projections -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d r m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T2Space X] {w : ↥(closedForms n X)}
    {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

example (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a)
    (hΦ : ∀ (s : ℝ) (e f : Chart n X) z, z ∈ e.val.target → Φ s (e.val.symm z) ∈ f.val.source →
      DifferentiableAt ℂ (f.val ∘ Φ s ∘ e.val.symm) z)
    (p : ℝ → FunR) (G : X → ℝ) (hp₀ : p 0 = 0)
    (hlim : TendstoLocallyUniformly (fun t x ↦ p t x) (fun x ↦ G x / a) atTop)
    (hd : ∀ (t : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (p t ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
          Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (p t ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let M (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone M ∧ ∀ t, 0 ≤ M t)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hdim : 0 < d)
    (hπ : IsProperMap π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (H : Y → ℝ) (hH : ContinuousOn H (regularValues n d π i))
    (hG : ∀ x, π x ∈ regularValues n d π i → G x = H (π x))
    (hpos : HasPositiveSectionLimits w Φ a π i d)
    (ρ : ℝ → X → ℝ)
    (hρ : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t ≥ 0,
      (Real.exp (-2 * a * t) ^ r)⁻¹ * (rescaledMetricMatrix w Φ a e z t).det.re =
        ρ t (e.val.symm z) * (metricMatrix w e z).det.re)
    (hlog : HasConcaveProjectionDensities hw ρ π i d) :
    HasHorizontalVolumeEquality w Φ a σ :=
  horizontalVolumeEquality_of_regular_projection hw Φ ha hΦ p G hp₀ hlim hd hm σ hdim hπ hi hh hregular H hH hG hpos ρ hρ hlog

assert_no_sorry LeanGeometry.Kahler.horizontalVolumeEquality_of_regular_projection
