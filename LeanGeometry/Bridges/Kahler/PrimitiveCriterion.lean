module

public import LeanGeometry.Geometry.Kahler.PrimitiveLower
public import LeanGeometry.Geometry.Kahler.PrimitiveOpenForm
public import LeanGeometry.Bridges.Kahler.PrimitiveChartVolume

/-! # Local hypotheses for volume rigidity on the regular locus

Both criteria refer to ordinary regular base balls in embedded charts.
The determinant need only be positive almost everywhere along a given
section. The volume condition concerns the entire inverse image of the
ball, with no choice of coordinates on the fibers.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
local notation "V(" k ")" => (Fin k → ℂ)
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

/-- On regular base balls the determinant of the limiting matrix on a
holomorphic section is positive almost everywhere. -/
@[expose] def HasPositiveSectionLimits (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a : ℝ)
    (π : X → Y) (i : Y → V(m)) (d : ℕ) : Prop :=
  ∀ (g : OpenPartialHomeomorph Y V(d)) (B : Opens (EuclideanSpace ℂ (Fin d)))
    (e : Chart n X) (R : V(d) → V(n)),
    (∃ y δ, 0 < δ ∧ (B : Set (EuclideanSpace ℂ (Fin d))) = Metric.ball y δ) →
    (∀ y ∈ B, let z := (euclideanModelEquiv d).symm y
      z ∈ g.target ∧ g.symm z ∈ regularValues n d π i ∧ IsEmbeddedChartAt i g (g.symm z) ∧
      R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z) →
    ∀ᵐ y ∂volume.restrict (B : Set (EuclideanSpace ℂ (Fin d))),
      let z := (euclideanModelEquiv d).symm y
      let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
      let L := limUnder atTop (rescaledMetricMatrix w Φ a e (R z))
      0 < (Jᴴ * L * J).det.re

/-- On any regular base ball the projected normalized volumes admit
representatives with log-concave time dependence. Each individual
measure identity only uses the corresponding time slice. -/
@[expose] def HasConcaveProjectionDensities {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (ρ : ℝ → X → ℝ) (π : X → Y) (i : Y → V(m)) (d : ℕ) : Prop :=
  ∀ (g : OpenPartialHomeomorph Y V(d)) (B : Opens (EuclideanSpace ℂ (Fin d)))
    (U : Opens X) [Nonempty U] [SigmaCompactSpace U],
    (∃ y δ, 0 < δ ∧ (B : Set (EuclideanSpace ℂ (Fin d))) = Metric.ball y δ) →
    (∀ y ∈ B, let z := (euclideanModelEquiv d).symm y
      z ∈ g.target ∧ g.symm z ∈ regularValues n d π i ∧ IsEmbeddedChartAt i g (g.symm z)) →
    (∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv d (g (π x)) ∈ B) →
    ∃ f : ℝ → EuclideanSpace ℂ (Fin d) → ℝ,
      (∀ s ≥ 0, AEMeasurable (f s) (volume.restrict (B : Set (EuclideanSpace ℂ (Fin d))))) ∧
      (∀ᵐ y ∂volume.restrict (B : Set (EuclideanSpace ℂ (Fin d))), ConcaveOn ℝ (Ici 0) (fun s ↦ Real.log (f s y))) ∧
      (letI : MeasurableSpace U := borel U
       ∀ t ≥ 0,
         (μ(U,restrictClosed w U,positive_restrictClosed hw U).withDensity
           (fun x ↦ ENNReal.ofReal (ρ t x.val))).map (fun x : U ↦ euclideanModelEquiv d (g (π x.val))) =
             (volume.restrict (B : Set (EuclideanSpace ℂ (Fin d)))).withDensity (fun y ↦ ENNReal.ofReal (f t y)))

omit [T2Space X] in
/-- A pointwise lower estimate on the ambient projection suffices for
the local determinant positivity criterion. -/
theorem positiveSectionLimits_of_lower_bound (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a : ℝ)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    {π : X → Y} {i : Y → V(m)}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hbound : ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re) :
    HasPositiveSectionLimits w Φ a π i d := by
  intro g B e R _ hB
  filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with y hy
  exact (section_limit_posDef w Φ a hm hh hbound g B e R hB hy).2

end LeanGeometry.Kahler
