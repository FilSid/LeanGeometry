module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCoordinatePartition

/-! # Common branch coordinates for a weight and a representative -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The same ordinary coordinates on each branch work for every real weight
and every ambient representative whose lifts are differentiable. -/
theorem exists_branchCoordinatePartitions_prod :
    letI := C.finite
    let I := ↥(ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes
    let b := fun d : I ↦ (ramificationCoordinates C.ρ C.injective d).tangentEquiv
    ∃ T : ∀ d : I, C.BranchCoordinatePartition d.val (b d), ∀ (φ : Q → ℝ) (P : Q → Y),
      (∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (φ ∘ C.proj) z) →
      (∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (P ∘ C.proj) z) →
      ∀ d i, ∀ p ∈ (T d).W i, DifferentiableAt ℝ (φ ∘ (T d).inv i) p ∧
        DifferentiableAt ℝ (P ∘ (T d).inv i) p := by
  let := C.finite
  intro I b
  have h (d : I) := C.exists_branchCoordinatePartition (Y := ℝ × Y) d.val (b d) d.property
  choose T ht using h
  refine ⟨T, ?_⟩
  intro φ P hφ hP d i p hp
  have hd := ht d (fun q ↦ (φ q, P q)) (fun z hz ↦ (hφ z hz).prodMk (hP z hz)) i p hp
  exact ⟨hd.fst, hd.snd⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
