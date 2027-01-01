module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRepresentatives
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Local changes of ambient representatives on free orbits -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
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
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

section

variable {k : ℕ} {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y) (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
    (P' : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Z) (R' : Z → Z [⋀^Fin k]→L[ℝ] ℂ)

/-- If the second representative factors locally through the first, it suffices
to compare the forms on the image of the derivative of the first lift. -/
theorem ambientPullback_eq_of_local_factorization {z : E} (hz : z ∈ C.U)
    (hP : DifferentiableAt ℝ (P ∘ C.proj) z)
    {g : Y → Z} (hg : DifferentiableAt ℝ g (P (C.proj z)))
    (he : P' =ᶠ[𝓝 (C.proj z)] g ∘ P)
    (hR : ∀ v : Fin k → Y, (∀ a, v a ∈ Set.range (fderiv ℝ (P ∘ C.proj) z)) →
      R (P (C.proj z)) v = R' (P' (C.proj z)) (fderiv ℝ g (P (C.proj z)) ∘ v)) :
    C.ambientPullback P R z = C.ambientPullback P' R' z := by
  have h : P' ∘ C.proj =ᶠ[𝓝 z] g ∘ (P ∘ C.proj) :=
    he.comp_tendsto (C.continuousOn_proj.continuousAt (C.isOpen_U.mem_nhds hz))
  unfold ambientPullback
  rw [h.fderiv_eq, fderiv_comp z hg hP]
  exact ContinuousAlternatingMap.ext fun v ↦
    hR (fderiv ℝ (P ∘ C.proj) z ∘ v) (fun a ↦ ⟨v a, rfl⟩)

/-- A local factorization at each free orbit gives compatibility under every
change of lift. The factor map may depend on the point. -/
theorem ambientPullback_transition_of_local_factorization
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.U : U₀))
    (hP' : ContDiffOn ℝ ∞ (P' ∘ D.proj) (D.U : U₀))
    (hfac : ∀ z ∈ C.liftedOverlap D, orbitStabilizer (C.proj z) = ⊥ →
      ∃ g : Y → Z, ContDiffAt ℝ ∞ g (P (C.proj z)) ∧ P' =ᶠ[𝓝 (C.proj z)] g ∘ P ∧
        ∀ v : Fin k → Y, (∀ a, v a ∈ Set.range (fderiv ℝ (P ∘ C.proj) z)) →
          R (P (C.proj z)) v = R' (P' (C.proj z)) (fderiv ℝ g (P (C.proj z)) ∘ v)) :
    ∀ (A : E → E) (z : E), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z →
      (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) → orbitStabilizer (C.proj z) = ⊥ →
      C.ambientPullback P R z =
        (D.ambientPullback P' R' (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
  intro A z hz ha hd hq hfree
  obtain ⟨g, hg, he, hR⟩ := hfac z hz hfree
  have hp := (hP.contDiffAt (C.isOpen_U.mem_nhds hz.1)).differentiableAt (by simp)
  rw [C.ambientPullback_eq_of_local_factorization P R P' R' hz.1 hp
    (hg.differentiableAt (by simp)) he hR]
  refine C.ambientPullback_transition D P' R' ?_ (A := A) hz ha ?_ hq
  · exact fun _ h ↦ (hP'.contDiffAt (D.isOpen_U.mem_nhds h)).differentiableAt (by simp)
  · exact (hd.contMDiffAt.contDiffAt.restrict_scalars ℝ).differentiableAt (by simp)

end

-- Compare both pairings without supplying any change of lift in the hypotheses.

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
