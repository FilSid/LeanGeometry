module

public import LeanGeometry.Geometry.Kahler.ScalarTransport
public import LeanGeometry.Geometry.Kahler.ScalarOrbit
public import LeanGeometry.Geometry.Kahler.FiberLogConcavity

/-! # Concavity for the actual scalar transport of a shrinker

Specialize the variation of moments to any compact measured family
of trajectories. The variance estimate is the only analytic inequality
left for a particular choice of the initial measure.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set MeasureTheory Function
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
local notation "V" => (Fin n → ℂ)

/-- A variance estimate with the ambient Ricci cost implies concavity
of the log mass for any additive normalization of the scalar. -/
theorem IsKahlerRicciShrinker.concaveOn_log_scalarTransport (hs : IsKahlerRicciShrinker w f a)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (b : ℝ) (μ : Measure Z) [IsFiniteMeasure μ] [NeZero μ] {i : Z → X} (hi : Continuous i)
    (hv : ∀ t > 0, let ρ := hs.positive.scalarTransport Φ b t ∘ i
      let S := fun z ↦ hs.positive.scalar (Φ t (i z)) - b
      let R := fun z ↦
        let x := Φ t (i z)
        let e := achart V x
        let Q := hs.positive.chartGradient f e (e.val x)
        hs.positive.ricci.val e (e.val x) ![Q,Complex.I • Q]
      let m := (∫ z, S z * ρ z ∂μ) / (∫ z, ρ z ∂μ)
      2 * (∫ z, (S z - m) ^ 2 * ρ z ∂μ) ≤ ∫ z, R z * ρ z ∂μ) :
    ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (∫ z, hs.positive.scalarTransport Φ b t (i z) ∂μ)) := by
  obtain ⟨hc,R,hR,he,hd⟩ := hs.scalar_orbit
  let q := fun x ↦ -2 * (hs.positive.scalar x - b)
  have hq : Continuous q := continuous_const.mul (hc.sub continuous_const)
  obtain ⟨ρ,hρ,hf,hp,-,-,hρ',-⟩ := exists_flow_density Φ hq
  have heq : ρ = hs.positive.scalarTransport Φ b := funext fun t ↦ funext fun x ↦ hf t x
  rw [← heq]
  let F := fun t z ↦ Φ t (i z)
  have hF : Continuous (uncurry F) := Φ.continuous continuous_fst (hi.comp continuous_snd)
  refine concaveOn_log_fiber_mass μ (fun t z ↦ ρ t (i z))
    (fun t z ↦ hs.positive.scalar (F t z) - b) (fun t z ↦ R (F t z))
    (hρ.comp (continuous_fst.prodMk (hi.comp continuous_snd)))
    ((hc.comp hF).sub continuous_const) (hR.comp hF) (fun t z ↦ hp t (i z))
    (fun t z ↦ hρ' t (i z)) (fun t z ↦
      (hd _ _ (hγ (i z)) t (mem_univ _)).sub_const b) ?_
  have hR' (x : X) : R x =
      let e := achart V x
      let Q := hs.positive.chartGradient f e (e.val x)
      hs.positive.ricci.val e (e.val x) ![Q,Complex.I • Q] := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have h := he e _ (e.val.map_source hx)
    rwa [e.val.left_inv hx] at h
  intro t ht
  simp_rw [heq,hR']
  exact hv t ht

end LeanGeometry.Kahler
