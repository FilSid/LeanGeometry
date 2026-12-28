module

public import LeanGeometry.Geometry.Kahler.ScalarDifferential
public import LeanGeometry.Geometry.Kahler.GradientTrajectory

/-! # Scalar evolution along a gradient curve

The right hand side is the quadratic Ricci contraction on the very
same gradient field. Its continuous representative does not require
a global coordinate chart or compactness.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- The complex scalar has derivative Ric(∇f,∇f) along every orbit,
including critical points. -/
theorem IsKahlerRicciShrinker.scalar_orbit (hs : IsKahlerRicciShrinker w f a) :
    Continuous hs.positive.scalar ∧
    ∃ R : X → ℝ, Continuous R ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        let Q := hs.positive.chartGradient f e z
        R (e.val.symm z) = hs.positive.ricci.val e z ![Q,Complex.I • Q]) ∧
      ∀ (γ : ℝ → X) (U : Set ℝ), hs.positive.IsGradientCurveOn f γ U →
        ∀ t ∈ U, HasDerivAt (hs.positive.scalar ∘ γ) (R (γ t)) t := by
  let Q := hs.positive.chartGradient f
  let W := fun e z ↦ hs.positive.ricci.val e z ![Q e z,Complex.I • Q e z]
  let R := fun x ↦ W (achart V x) (chartAt V x x)
  have he (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      R (e.val.symm z) = W e z := by
    let b := achart V (e.val.symm z)
    have hb : e.val.symm z ∈ b.val.source := mem_chart_source _ _
    change W b (b.val (e.val.symm z)) = _
    dsimp only [W,Q]
    rw [hs.positive.ricci.property.2.2 e b z hz hb, map_smul,
      hs.positive.chartGradient_change f e b hz hb]
  refine ⟨?_,R,?_,he,?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    refine ((hs.scalar_differential e (e.val.map_source hx)).1.continuousAt.comp
      (e.val.continuousAt hx)).congr ?_
    filter_upwards [e.val.open_source.eventually_mem hx] with y hy
    exact congrArg hs.positive.scalar (e.val.left_inv hy)
  · rw [continuous_iff_continuousAt]
    intro x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have h := ((hs.scalar_differential e hz).1.continuousAt_fderiv (by simp)).clm_apply
      (hs.positive.chartGradient_smooth f e hz).continuousAt
    apply (h.comp (e.val.continuousAt hx)).congr
    filter_upwards [e.val.open_source.eventually_mem hx] with y hy
    have hd := (hs.scalar_differential e (e.val.map_source hy)).2 (Q e (e.val y))
    exact hd.trans ((he e _ (e.val.map_source hy)).symm.trans (congrArg R (e.val.left_inv hy)))
  intro γ U hγ t ht
  let e := achart V (γ t)
  have hx : γ t ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := ((hs.scalar_differential e hz).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t ((hγ t ht).2 e hx)
  rw [(hs.scalar_differential e hz).2] at h
  have hr := he e _ hz
  rw [e.val.left_inv hx] at hr
  rw [hr]
  apply h.congr_of_eventuallyEq
  filter_upwards [(hγ t ht).1.eventually (e.val.open_source.eventually_mem hx)] with s hs'
  exact congrArg hs.positive.scalar (e.val.left_inv hs').symm

end LeanGeometry.Kahler
