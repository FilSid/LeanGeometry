module

public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Ring

/-! # Change of chart and dilation of the limiting Hermitian form

The composition law for pullbacks at finite times passes to the
pointwise limit. At time zero this gives the transition law on chart
overlaps, while at general time it gives the homogeneity of the limit.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set KAWA Matrix Complex
open scoped Topology Manifold ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem matrix_ext_im {A B : Mat}
    (h : ∀ u v : V, 2 * (star u ⬝ᵥ (A *ᵥ v)).im = 2 * (star u ⬝ᵥ (B *ᵥ v)).im) :
    A = B := by
  have hi (u v : V) : (star u ⬝ᵥ (A *ᵥ v)).im = (star u ⬝ᵥ (B *ᵥ v)).im :=
    mul_left_cancel₀ two_ne_zero (h u v)
  have he (u v : V) : star u ⬝ᵥ (A *ᵥ v) = star u ⬝ᵥ (B *ᵥ v) := by
    refine Complex.ext ?_ (hi u v)
    simpa only [mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im] using hi u (I • v)
  refine Matrix.ext fun i j ↦ ?_
  simpa only [Pi.star_single,star_one,single_dotProduct,one_mul,mulVec_single_one,
    Matrix.col_apply] using he (Pi.single i 1) (Pi.single j 1)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

private theorem pullbackPairing_add (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (s : ℝ) (hq : Φ s (e.val.symm z) ∈ q.val.source) (t : ℝ) (u v : V) :
    let F := q.val ∘ Φ s ∘ e.val.symm
    pullbackPairing w (Φ (t + s)) e z u v =
      pullbackPairing w (Φ t) q (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) := by
  intro F
  let p := achart V (Φ (t + s) (e.val.symm z))
  let P := p.val ∘ Φ t ∘ q.val.symm
  have hp : Φ (t + s) (e.val.symm z) ∈ p.val.source := mem_chart_source _ _
  have hf : F z ∈ q.val.target := q.val.map_source hq
  have hp' : Φ t (q.val.symm (F z)) ∈ p.val.source := by
    rwa [show q.val.symm (F z) = _ from q.val.left_inv hq, Function.comp_apply, ← Φ.map_add]
  have hc (r : ℝ) : Continuous (Φ r) := Φ.continuous continuous_const continuous_id
  have he : p.val ∘ Φ (t + s) ∘ e.val.symm =ᶠ[𝓝 z] P ∘ F := by
    filter_upwards [((hc s).continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)] with y hy
    simp only [P,F,Function.comp_apply,Φ.map_add,
      q.val.left_inv (show Φ s (e.val.symm y) ∈ q.val.source from hy)]
  have hd' : DifferentiableAt ℂ P (F z) := hd t q p _ hf hp'
  have hF : DifferentiableAt ℂ F z := hd s e q z hz hq
  rw [pullbackPairing_apply w (hc _) e p hz hp (hd _ _ _ _ hz hp),
    pullbackPairing_apply w (hc _) q p hf hp' hd', he.eq_of_nhds,
    he.fderiv_eq (𝕜 := ℂ), fderiv_comp z hd' hF]
  rfl

/-- The limiting matrix scales by exp(2as) under pullback by the
time-s flow map. At time zero this also identifies the matrices across
any two charts in the atlas. -/
theorem rescaledMetricMatrix_limit_flow (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (s : ℝ) (hq : Φ s (e.val.symm z) ∈ q.val.source) :
    let F := q.val ∘ Φ s ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let A := fun p x ↦ limUnder atTop (rescaledMetricMatrix w Φ a p x)
    Jᴴ * A q (F z) * J = Real.exp (2 * a * s) • A e z := by
  intro F J A
  have hJ : ∀ v : V, J *ᵥ v = fderiv ℂ F z v := LinearMap.toMatrix'_mulVec _
  have hf : F z ∈ q.val.target := q.val.map_source hq
  have h (p : Chart n X) (y : V) (hy : y ∈ p.val.target) (u v : V) :
      Tendsto (fun r ↦ Real.exp (-2 * a * r) * pullbackPairing w (Φ r) p y u v)
        atTop (𝓝 (2 * (star u ⬝ᵥ (A p y *ᵥ v)).im)) :=
    (tendsto_rescaledMetricMatrix w Φ a p hy (hm p y hy)).2.2.2.2.1 u v
  refine matrix_ext_im fun u v ↦ ?_
  have hl := h q _ hf (fderiv ℂ F z u) (fderiv ℂ F z v)
  have hr := ((h e z hz u v).comp (tendsto_atTop_add_const_right atTop s tendsto_id)).const_mul
    (Real.exp (2 * a * s))
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ,
    smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_im,
    zero_mul, add_zero, Complex.ofReal_re, mul_left_comm (2 : ℝ) (Real.exp _)]
  refine tendsto_nhds_unique hl (hr.congr ?_)
  intro t
  change Real.exp (2 * a * s) * (Real.exp (-2 * a * (t + s)) *
    pullbackPairing w (Φ (t + s)) e z u v) = _
  rw [pullbackPairing_add w Φ hd e q hz s hq t u v,← mul_assoc,← Real.exp_add,
    show 2 * a * s + -2 * a * (t + s) = -2 * a * t by ring]

/-- The limiting Hermitian matrices obey the usual change of chart
law with the derivative of the holomorphic transition. -/
theorem rescaledMetricMatrix_limit_change (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : e.val.symm z ∈ q.val.source) :
    let F := q.val ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let A := fun p x ↦ limUnder atTop (rescaledMetricMatrix w Φ a p x)
    A e z = Jᴴ * A q (F z) * J := by
  have h := rescaledMetricMatrix_limit_flow w Φ a hd hm e q hz 0 (by rwa [Φ.map_zero_apply])
  simpa only [Function.comp_def,Φ.map_zero_apply,mul_zero,Real.exp_zero,one_smul] using h.symm

end LeanGeometry.Kahler
