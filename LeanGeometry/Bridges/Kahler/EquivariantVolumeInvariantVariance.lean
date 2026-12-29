module

public import LeanGeometry.Bridges.Kahler.EquivariantVolumeVariance
import LeanGeometry.Bridges.Kahler.GlobalVarianceInvariant
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Geometry.Kahler.GradientMonotonicity

/-! # Variance of the actual finite rescaled potential

A compact sublevel of the homogeneous limit makes the centered invariant
score orthogonal to the holomorphic kernel of the tilted measure.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open Set KAWA MeasureTheory
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A finite tilted variance estimate from a homogeneous function with a
compact sublevel. The smooth score is the rescaled potential (F_s). -/
theorem variance_rescaled_tilt_le (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ y,
      0 ≤ hs.positive.ricci.val e z ![y,Complex.I • y])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (G : X → ℝ) (hG : IsCompact {x | G x ≤ 1})
    (hscale : ∀ t x, G (Φ t x) = Real.exp (2 * a * t) * G x)
    {s v : ℝ} (hss : 0 ≤ s) (hv : 0 < v) (hvs : 2 * v * Real.exp (-2 * a * s) ≤ 1)
    (U Fₛ : FunR) (S : FunC)
    (hU₀ : ∀ x, U x = 2 * Real.exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (hFₛ : ∀ x, Fₛ x = Real.exp (-2 * a * s) * (f (Φ s x) + b))
    (hS : ∀ x, S x = (Fₛ x : ℂ)) :
    let ε := Real.exp (-2 * a * s)
    let M : FunR := (2 * ε) • (f + ContMDiffMap.const b) + a • U
    let Ω := scaleVolume hs.positive.volume ((-v) • M)
    let μ := hs.positive.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, Fₛ x / v ∂μ := by
  intro ε M Ω μ
  let hw := hs.positive
  have hR₀ := hw.scalar_nonneg_of_ricci_nonneg hR
  obtain ⟨hfinite,hLp,hcost,hn⟩ := hs.rescaled_tilt_moments hR₀ b hen Φ hγ hss hv U Fₛ S hU₀ hFₛ hS
  let : IsFiniteMeasure μ := hfinite
  exact hw.variance_le_of_invariant_curvature_slope f (hs.isCompact_sublevel hR₀) hs.scale_pos
    b hen Φ hγ hreg G hG hscale Ω S hLp (fun x ↦ Fₛ x / v) hcost hn
    (hs.rescaled_tilt_curvature hR b hen Φ hγ hreg s hv hvs U Fₛ S hU₀ hFₛ hS)

end LeanGeometry.Kahler.IsKahlerRicciShrinker
