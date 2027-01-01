module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTestPullback
import LeanGeometry.Analysis.SmoothFormPullback

/-! # Ambient differential forms on circle quotient charts -/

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
local notation "H" => (stabilizer Circle x.val)

variable {k : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y) (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)

/-- Pullback of an ambient form along the lift of the common map to the chart. -/
@[expose] noncomputable def ambientPullback : E → E [⋀^Fin k]→L[ℝ] ℂ :=
  fun z ↦ (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z)

/-- Two lifts of the same map give compatible pullbacks on the overlap. -/
theorem ambientPullback_transition
    (hD : ∀ a ∈ D.U, DifferentiableAt ℝ (P ∘ D.proj) a)
    {A : E → E} {z : E} (_hz : z ∈ C.liftedOverlap D)
    (ha : A z ∈ D.liftedOverlap C) (hd : DifferentiableAt ℝ A z)
    (he : ∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) :
    C.ambientPullback P R z =
      (D.ambientPullback P R (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
  have h : (P ∘ C.proj) =ᶠ[𝓝 z] (P ∘ D.proj) ∘ A := he.mono fun _ hy ↦ congrArg P hy
  change (R ((P ∘ C.proj) z)).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z) = _
  rw [h.eq_of_nhds, h.fderiv_eq, fderiv_comp z (hD _ ha.1) hd]
  rfl

/-- The stabilizer preserves the pullback on the whole chart. -/
theorem ambientPullback_action (hC : ∀ a ∈ C.U, DifferentiableAt ℝ (P ∘ C.proj) a)
    (g : H) (z : E) (hz : z ∈ C.U) :
    C.ambientPullback P R z =
      (C.ambientPullback P R (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ) := by
  let : SMul H (Fin (m + 2 - 1) → ℂ) := (linearSliceAction C.ρ).toSMul
  have hm (a : E) (ha : a ∈ C.U) : a ∈ C.liftedOverlap C :=
    ⟨ha, show C.proj a ∈ C.V from C.image_proj ▸ Set.mem_image_of_mem _ ha⟩
  have hg : C.ρ g z ∈ C.U := C.U.smul_mem' g hz
  have hd := ((C.ρ g).hasFDerivAt (x := z)).restrictScalars ℝ
  rw [← hd.fderiv]
  refine C.ambientPullback_transition C P R hC (A := C.ρ g) (hm z hz) (hm _ hg)
    hd.differentiableAt ?_
  filter_upwards [C.isOpen_U.mem_nhds hz] with a ha
  exact (Quotient.sound (orbitRel_apply.mpr ⟨g.val, (C.σ_equivariant a ha g).symm⟩)).symm

/-- Smoothness along the image suffices for smoothness of the pullback. -/
theorem contDiffOn_ambientPullback
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hR : ∀ b ∈ C.V, ContDiffAt ℝ ∞ R (P b)) :
    ContDiffOn ℝ ∞ (C.ambientPullback P R) (C.U : Set (Fin (m + 2 - 1) → ℂ)) := by
  refine contDiffOn_formPullback (R := R) C.isOpen_U hP ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hR (C.proj z) (C.image_proj ▸ Set.mem_image_of_mem _ hz)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
