module

public import LeanGeometry.Geometry.Kahler.HorizontalFlowLimit
public import LeanGeometry.Geometry.Kahler.HorizontalFlowKernel
public import LeanGeometry.Geometry.Kahler.HorizontalFlowBase
import LeanGeometry.Geometry.Complex.HolomorphicChartLimit
import LeanGeometry.Geometry.Complex.HolomorphicRetractionChart
import LeanGeometry.Geometry.Complex.ContractingSection

/-! # Entire sections from the intrinsic gradient flow

For the horizontal leaf step of Xu–Zhang, Theorem 1.2. The gradient
of the normalized limit generates dilations on the submersion base.
Completeness gives the backward endpoint R and joint convergence.
The directions killed by dR are precisely the horizontal directions.
Local sections along R extend over the whole vector space.

No metric on the base, parallel frame or product decomposition is used.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set
open scoped Manifold ContDiff Topology
open Real (exp)

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- The endpoint fibers of the radial gradient flow are holomorphic
sections through every point, with tangent spaces given by the fixed
spaces of the raised Levi form. Only the center fiber needs to be compact. -/
theorem IsPositiveForm.exists_section_of_gradient_dilations (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    (hscale : ∀ t x, p (Ψ t x) = exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {Z : X → V(d)} (hZc : Continuous Z) (hk : IsCompact (Z ⁻¹' {0}))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hZ : ∀ t x, Z (Ψ t x) = exp t • Z x) :
    ∃ R : X → X, Continuous R ∧ (∀ x, Z (R x) = 0) ∧
      (∀ x, Z x = 0 → R x = x) ∧
      (∀ (e q : Chart n X) z, z ∈ e.val.target → R (e.val.symm z) ∈ q.val.source →
        ContDiffAt ℂ ω (q.val ∘ R ∘ e.val.symm) z ∧
        ∀ v, fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v = 0 ↔
          ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v = v) ∧
      ∀ x, ∃ L : V(d) → X, Continuous L ∧ (∀ z, Z (L z) = z) ∧
        (∀ y, R y = R x ↔ L (Z y) = y) ∧
        (∀ (e : Chart n X) z, L z ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) z) ∧
        ∀ t z, Ψ t (L z) = L (exp t • z) := by
  obtain ⟨R, hRc, hlim, -, hfix, hR⟩ :=
    hw.exists_continuous_retraction_of_gradientSq hc p hp Ψ hγ
  have ht (x) : Tendsto (fun t ↦ Ψ t x) atBot (𝓝 (R x)) :=
    (hlim x).comp (tendsto_id.prodMk tendsto_const_nhds)
  obtain ⟨hz, hf⟩ :=
    retraction_of_dilations Ψ hZc hk hZ p.2.continuous zero_lt_two hscale ht hfix
  have hΨ (t : ℝ) (e q : Chart n X) z (he : z ∈ e.val.target)
      (hq : Ψ t (e.val.symm z) ∈ q.val.source) :=
    (hd t e q z he hq).1.differentiableAt (by simp)
  have hchart (e q : Chart n X) z (he : z ∈ e.val.target)
      (hq : R (e.val.symm z) ∈ q.val.source) :=
    holomorphic_chart_limit hRc hlim e q (Eventually.of_forall fun t ↦ hΨ t e q) he hq
  refine ⟨R, hRc, hz, fun x hx ↦ (hf x hx).2, ?_, ?_⟩
  · intro e q z he hq
    obtain ⟨hr, hj⟩ := hchart e q z he hq
    exact ⟨hr, hw.fderiv_eq_zero_iff_mulVec_eq_of_tendsto_atBot p Ψ hγ hscale hd
      R e q he hq (ht _) hj⟩
  intro x
  exact exists_holomorphic_section_of_contracting_flow Ψ Z R (R x) hΨ ht hR hZ
    (exists_holomorphic_local_section_of_retraction hRc hh
      (fun e q z he hq ↦ (hchart e q z he hq).1) hsub hz (fun y hy ↦ (hf y hy).2) (hz x))

end LeanGeometry.Kahler
