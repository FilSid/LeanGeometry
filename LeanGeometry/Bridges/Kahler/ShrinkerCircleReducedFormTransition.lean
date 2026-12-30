module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionPairing
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleVariation

/-! # Chart compatibility of the reduced two-form

At the central level of a quotient chart, the reduced form computed in
straightened coordinates is the pullback along the chosen representative.
This identifies the form used in the level variation with the invariant
form on the transverse disk.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set KAWA MulAction
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin m → ℂ)

/-- The moving graph at level `t` pulls back precisely the two-form of the
actual level representative in the quotient chart. -/
theorem sectionPairing_eq_reducedForm {z : E} (hz : z ∈ C.U) :
    C.sectionPairing z = C.reducedForm t z := by
  let σ := circleReductionFamily C.y t
  have hσ : DifferentiableAt ℝ σ z :=
    (contDiffAt_circleReductionSection (C.sectionHeight_smooth hz)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ C.coordMap (σ z) :=
    ((C.coordMap_holomorphic (C.section_mem_source hz)).differentiableAt
      (by simp)).restrictScalars ℝ
  have he : (fun a : E ↦ C.q.val (C.σ a).val) =ᶠ[𝓝 z] C.coordMap ∘ σ := by
    filter_upwards [C.isOpen_U.eventually_mem hz] with a ha
    exact (congrArg C.q.val (C.symm_coordMap_section ha).symm).trans
      (C.q.val.right_inv (C.coordMap_mem_target (C.section_mem_source ha)))
  unfold sectionPairing reducedForm
  dsimp only
  have hzx27 : C.q.val (C.σ z).val = C.coordMap (σ z) := he.self_of_nhds
  erw [hzx27, he.fderiv_eq, fderiv_comp z hc hσ]
  rfl

variable [T2Space X] (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- The actual reduced forms on two flow charts agree under an overlap
transition throughout a neighborhood of the chosen representative. -/
theorem eventually_reducedForm_transition {z v : E} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    {A : E → E} {B : E → ℂ} (ha : ContDiffAt ℂ ω A z) (hb : ContDiffAt ℂ ω B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) :
    ∀ᶠ a in 𝓝 z,
      C.reducedForm t a = (D.reducedForm t (A a)).compContinuousLinearMap (fderiv ℝ A a) := by
  filter_upwards [C.level_of_transition D hz hv hg htr,
    C.eventually_sectionPairing_transition D hh hp hz hv hg ha hb htr] with a h h'
  rw [← C.sectionPairing_eq_reducedForm h.1, ← D.sectionPairing_eq_reducedForm h.2.1]
  exact h'

/-- The reduced form is invariant under the full stabilizer of the chart. -/
theorem reducedForm_invariant {z : E} (hz : z ∈ C.U) (h : stabilizer Circle x.val) :
    C.reducedForm t z =
      (C.reducedForm t (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ) := by
  let : SMul (stabilizer Circle x.val) (Fin (m + 1 - 1) → ℂ) := (linearSliceAction C.ρ).toSMul
  have h' : C.ρ h z ∈ C.U := C.U.smul_mem' h hz
  rw [← C.sectionPairing_eq_reducedForm hz, ← C.sectionPairing_eq_reducedForm h']
  exact C.sectionPairing_invariant hh hp hz h

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
