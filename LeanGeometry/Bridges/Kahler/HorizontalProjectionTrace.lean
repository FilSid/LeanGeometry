module

public import LeanGeometry.Bridges.Kahler.GlobalMonotonicity
public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
import LeanGeometry.Geometry.Kahler.SchurProjection

/-! # Trace of the limiting metric on a shrinker

In an adapted frame the horizontal volume equality identifies the
limiting metric with the metric of the horizontal projection. Applied
to the original flow, this gives the trace at each point of equality.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Matrix Filter Set
open scoped Manifold ContDiff ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- At a point of horizontal volume equality the limiting endomorphism
is idempotent, with trace equal to the complex dimension of the base. -/
theorem projection_trace_of_det_eq (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (J : Matrix (Fin n) (Fin n) ℂ) (hJ : Function.Injective J.mulVec)
    (β : Matrix (Fin d) (Fin d) ℂ)
    (hL : let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
      (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0)
    (hdet : let T := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
      T.det.re = T.toBlocks₂₂.det.re * β.det.re) :
    let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    let P := (metricMatrix w e z)⁻¹ * L
    P ^ 2 = P ∧ P.trace = (d : ℂ) := by
  have hm := hs.antitone_rescaled_pullbackPairing hR Φ hγ hd e hz
  have hl := tendsto_rescaledMetricMatrix w Φ a e hz
    (fun v ↦ ⟨(hm v).1, fun t ↦ ((hm v).2 t).1⟩)
  exact LeanGeometry.Kahler.projection_trace_of_det_eq σ (hs.positive.posDef e hz)
    hl.2.1 hl.2.2.1 J hJ β hL hdet

end LeanGeometry.Kahler.IsKahlerRicciShrinker
