module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleFreeSheets
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Density of free lifts in circle quotient charts -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Set
open scoped Manifold ContDiff Distributions

section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)

/-- Free lifts are dense in every open subset of the chart domain. -/
theorem subset_closure_free {U : Set E} (hU : IsOpen U) (hsub : U ⊆ (C.U : Set E)) :
    U ⊆ closure {z ∈ U | orbitStabilizer (C.proj z) = ⊥} := by
  have hd := Measure.dense_of_ae C.ae_orbitStabilizer_proj_eq_bot
  exact (hd.open_subset_closure_inter hU).trans
    (closure_mono fun _ hz ↦ ⟨hz.1, hz.2 (hsub hz.1)⟩)

/-- Every transverse parameter is a limit of free lifts in its chart. -/
theorem subset_closure_free_U :
    (C.U : Set E) ⊆ closure {z ∈ (C.U : Set E) | orbitStabilizer (C.proj z) = ⊥} :=
  C.subset_closure_free C.isOpen_U Subset.rfl

/-- Two continuous fields on an open subset of a chart agree if they agree
at the lifts of free orbits. -/
theorem eqOn_of_eq_on_free {U : Set E} (hU : IsOpen U) (hsub : U ⊆ (C.U : Set E))
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : E → Y}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z ∈ U, orbitStabilizer (C.proj z) = ⊥ → f z = g z) :
    EqOn f g U :=
  Set.EqOn.of_subset_closure (s := {z ∈ U | orbitStabilizer (C.proj z) = ⊥})
    (fun z hz ↦ he z hz.1 hz.2) hf hg (fun _ hz ↦ hz.1) (C.subset_closure_free hU hsub)

end

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)

/-- Every point of a lifted overlap is a limit of free lifts in that overlap. -/
theorem liftedOverlap_subset_closure_free :
    (C.liftedOverlap D : Set E) ⊆
      closure {z ∈ (C.liftedOverlap D : Set E) | orbitStabilizer (C.proj z) = ⊥} :=
  C.subset_closure_free (C.liftedOverlap D).isOpen (fun _ hz ↦ hz.1)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
