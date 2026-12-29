module

public import LeanGeometry.Bridges.Kahler.FiberVarianceTransport
import LeanGeometry.Geometry.Kahler.ScalarConcavity
import LeanGeometry.Bridges.Kahler.FiberVarianceStokes

/-! # Log concavity of the transported fiber mass -/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Complex Set MeasureTheory
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
    [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]
    [CompactSpace {p // f p = y}] [PreconnectedSpace {p // f p = y}]

private local instance : MeasurableSpace {p : X // f p = y} := borel _
private local instance : BorelSpace {p : X // f p = y} := ⟨rfl⟩

/-- The logarithm of the normalized scalar transport mass on a compact
adapted fiber is concave for nonnegative time. -/
theorem concaveOn_log_scalarTransport_fiber (hs : IsKahlerRicciShrinker w φ a)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) :
    let hw := shrinker_fiberMetric_positive hs A hA
    let Ω := inducedFiberVolume hs.positive.volume A hA
    let μ := hw.measureOfVolume Ω
    ConcaveOn ℝ (Ici 0) (fun t ↦
      Real.log (∫ x, hs.positive.scalarTransport Φ (a * d) t x.val ∂μ)) := by
  intro hw Ω μ
  cases isEmpty_or_nonempty {p // f p = y} with
  | inl h =>
    let := h
    simpa only [integral_of_isEmpty, Real.log_zero] using
      (concaveOn_const (0 : ℝ) (convex_Ici (0 : ℝ)))
  | inr h =>
    let := h
    let : IsFiniteMeasure μ := hw.measureOfVolume_finite Ω
    let : μ.IsOpenPosMeasure := hw.measureOfVolume_isOpenPosMeasure Ω
    refine hs.concaveOn_log_scalarTransport Φ hγ (a * d) μ
      (i := Subtype.val) continuous_subtype_val ?_
    intro t _
    exact hs.variance_le_scalarTransport_fiber A hA Φ hγ hreg hR t

end LeanGeometry.Kahler.IsKahlerRicciShrinker
