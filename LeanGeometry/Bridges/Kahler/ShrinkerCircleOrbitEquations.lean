module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitImage
public import LeanGeometry.Geometry.Complex.OrbitMomentZeroLocus

/-! # Local equations for the circle quotient in orbit coordinates -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology
open KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

local notation "J" => (H ⊕ H → Option (Fin n))
local notation "Y" => (J → ℂ)

/-- The image of a quotient chart is the common zero set of a finite
family of holomorphic polynomials in an open subset of the ambient space. -/
theorem exists_orbitMoments_image_eq_zeroLocus :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ (P : Q → Y) (W : Set Y) (s : Finset (MvPolynomial J ℂ)),
      IsEmbedding (fun q : C.V ↦ P q.val) ∧
      (∀ z ∈ C.U, P (C.proj z) = orbitMoments C.ρ z) ∧
      IsOpen W ∧ P '' C.V = W ∩ {y | ∀ p ∈ s, MvPolynomial.aeval y p = 0} ∧
      ∀ p ∈ s, ContDiff ℂ ω (fun y : Y ↦ MvPolynomial.aeval y p) := by
  let := C.finite
  let := Fintype.ofFinite H
  obtain ⟨P, hP, he, -⟩ := C.exists_orbitMoments_comp_proj
  obtain ⟨W, ho, hw⟩ := C.exists_isOpen_image_eq_inter_range_orbitMoments P hP
  obtain ⟨s, hs, h⟩ := exists_range_orbitMoments_eq_zeroLocus C.ρ
  exact ⟨P, W, s, he, hP, ho, hw.trans (congrArg (W ∩ ·) hs), h⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
