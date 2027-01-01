module

public import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerTransition

/-! # Power chart coordinates at all lifts above the chart source -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open KAWA Set MulAction Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (P : C.BranchPowerChart D)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)

/-- At any lift above the chart source, a fixed group element moves
a neighborhood into the domain of the normal power formula. -/
theorem differentiableAt_chart_comp_proj (z : E) (hz : z ∈ C.U)
    (hp : C.proj z ∈ P.chart.source) :
    DifferentiableAt ℂ (P.chart ∘ C.proj) z := by
  obtain ⟨w, hw, he⟩ := hp
  obtain ⟨a, ha⟩ := orbitRel_apply.mp (Quotient.exact he)
  obtain ⟨g, -, hg⟩ := (C.smul_eq_iff z hz w (P.subset hw) a).mp ha
  have hm : ∀ᶠ y in 𝓝 z, C.ρ g y ∈ P.U :=
    (C.ρ g).continuous.continuousAt.eventually (P.isOpen_U.eventually_mem (hg.symm ▸ hw))
  apply ((P.B.contDiff_normalPower.differentiable (by simp) (C.ρ g z)).comp z
    (C.ρ g).differentiableAt).congr_of_eventuallyEq
  filter_upwards [C.isOpen_U.eventually_mem hz, hm] with y hy hgy
  have h : C.proj (C.ρ g y) = C.proj y :=
    Quotient.sound (orbitRel_apply.mpr ⟨g.val, (C.σ_equivariant y hy g).symm⟩)
  exact (congrArg P.chart h.symm).trans (P.chart_proj hgy)

/-- The tangential coordinate pulled back to the hyperplane is holomorphic
at every parameter above the chart source. -/
theorem differentiableAt_tangent_coordinate (B : D ≃L[ℂ] V) (p : V)
    (hp : (B.symm p : E) ∈ C.U) (hu : C.proj (B.symm p : E) ∈ P.chart.source) :
    DifferentiableAt ℂ (fun y ↦ B ((P.B.e (P.chart (C.proj (B.symm y : E)))).2)) p := by
  let L : V →L[ℂ] E := D.subtypeL.comp B.symm.toContinuousLinearMap
  have h := (P.differentiableAt_chart_comp_proj (L p) hp hu).comp p L.differentiableAt
  exact B.differentiableAt.comp p (P.B.e.differentiableAt.comp p h).snd

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart
