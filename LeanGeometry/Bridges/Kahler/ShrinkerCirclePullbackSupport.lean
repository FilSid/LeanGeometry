module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothOrbitFunction
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Vanishing of a pulled back form on either lift of an overlap -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)
    {k : ℕ} (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)

include hh

/-- Vanishing of the pulled back form off a prescribed set of orbits
passes to the other lift by the chain rule for the local transition. -/
theorem pullback_eq_zero_of_comp_proj
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E)) {K : Set Q}
    (hzero : ∀ z ∈ C.liftedOverlap D, C.proj z ∉ K →
      (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z) = 0) :
    ∀ z ∈ D.liftedOverlap C, D.proj z ∉ K →
      (R (P (D.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) z) = 0 := by
  intro z hz hn
  have hq : D.proj z ∈ C.V := hz.2
  rw [← C.image_proj] at hq
  obtain ⟨v, hv, he⟩ := hq
  obtain ⟨g, A, B, φ, -, -, -, hA, -, -, -, hl⟩ :=
    D.exists_equivariant_transition C hh hz.1 hv he.symm
  have hp : D.proj z = C.proj (A z) := hl.self_of_nhds.2.2.2.2.1
  have ha : A z ∈ C.liftedOverlap D := by
    refine ⟨hl.self_of_nhds.2.1, ?_⟩
    change C.proj (A z) ∈ D.V
    rw [← hp, ← D.image_proj]
    exact Set.mem_image_of_mem _ hz.1
  have hd : DifferentiableAt ℝ A z :=
    (hA.contMDiffAt.contDiffAt.restrict_scalars ℝ).differentiableAt (by simp)
  have hc := (hP.contDiffAt ((C.liftedOverlap D).isOpen.mem_nhds ha)).differentiableAt (by simp)
  have hf : P ∘ D.proj =ᶠ[𝓝 z] (P ∘ C.proj) ∘ A :=
    hl.mono fun _ h ↦ congrArg P h.2.2.2.2.1
  have h := hzero (A z) ha (by rwa [← hp])
  rw [hp, hf.fderiv_eq, fderiv_comp z hc hd]
  exact ContinuousAlternatingMap.ext fun v ↦ DFunLike.congr_fun h (fderiv ℝ A z ∘ v)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
