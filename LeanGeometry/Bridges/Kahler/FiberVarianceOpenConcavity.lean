module

public import LeanGeometry.Bridges.Kahler.FiberVarianceOpenTransport
import LeanGeometry.Geometry.Kahler.ScalarConcavity
import LeanGeometry.Bridges.Kahler.FiberVarianceStokes

/-! # Log concavity of the transported mass on fibers in an open set -/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Complex Set MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
    [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

private local instance {U : Opens X} {q : U → Y} {y : Y} :
    MeasurableSpace {p : U // q p = y} := borel _

private local instance {U : Opens X} {q : U → Y} {y : Y} :
    BorelSpace {p : U // q p = y} := ⟨rfl⟩

/-- The normalized mass on a compact adapted fiber of an open submersion
has concave logarithm under the ambient scalar transport. -/
theorem concaveOn_log_scalarTransport_open_fiber (hs : IsKahlerRicciShrinker w φ a)
    (U : Opens X) [hU : Nonempty U] {q : U → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // q p = y}] [IsManifold I(d) ω {p // q p = y}]
    [CompactSpace {p // q p = y}] [PreconnectedSpace {p // q p = y}]
    (A : Chart d {p // q p = y} → OpenPartialHomeomorph U V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) :
    let hw := hs.openFiberMetric_positive U A hA
    let Ω := inducedFiberVolume (positive_restrictClosed hs.positive U).volume A hA
    let μ := hw.measureOfVolume Ω
    ConcaveOn ℝ (Ici 0) (fun t ↦
      Real.log (∫ x, hs.positive.scalarTransport Φ (a * d) t x.val.val ∂μ)) := by
  intro hw Ω μ
  cases isEmpty_or_nonempty {p // q p = y} with
  | inl h =>
    let := h
    simpa only [integral_of_isEmpty, Real.log_zero] using
      (concaveOn_const (0 : ℝ) (convex_Ici (0 : ℝ)))
  | inr h =>
    let := h
    let : IsFiniteMeasure μ := hw.measureOfVolume_finite Ω
    let : μ.IsOpenPosMeasure := hw.measureOfVolume_isOpenPosMeasure Ω
    have hi : Continuous (fun x : {p // q p = y} ↦ x.val.val) :=
      (continuous_subtype_val : Continuous (Subtype.val : U → X)).comp continuous_subtype_val
    refine hs.concaveOn_log_scalarTransport Φ hγ (a * d) μ hi ?_
    intro t _
    exact hs.variance_le_scalarTransport_open_fiber U A hA Φ hγ hreg hR t

end LeanGeometry.Kahler.IsKahlerRicciShrinker
