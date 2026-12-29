module

public import LeanGeometry.Geometry.Kahler.ConstantScalarEvolution
public import LeanGeometry.Geometry.Kahler.ProductScalar
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Geometry.Kahler.ConstantScalarGradient
import LeanGeometry.Geometry.Kahler.Hamilton
import Mathlib.Tactic.Ring

/-! # Backward flow and Ricci nonnegativity at constant scalar curvature

Xu–Zhang, proof of Corollary 1.4. Hamilton's identity gives the affine
squared speed before the flow is constructed. The constant `c` in this
law includes the additive normalization of the potential. The scalar
`s` is the complex trace, so the real Hamilton identity contains `2s`.
The scaled pullback limit is taken on every pair of tangent vectors.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Set Real Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a s : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n

/-- One complete holomorphic gradient flow realizes the affine potential law
and the integrated pullback identity at the original positive scale. The
scaled pullbacks converge pointwise to the Ricci form at negative infinity. -/
theorem exists_gradient_flow_of_constant_scalar (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = s) :
    ∃ (c : ℝ) (Φ : Flow ℝ X),
      (∀ x, hs.positive.gradientSq f x = 2 * a * f x - c) ∧
      ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let F := fun r ↦ q.val ∘ Φ r ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z)) ∧
      (∀ x t, HasDerivAt (fun r ↦ f (Φ r x)) (2 * a * f (Φ t x) - c) t) ∧
      (∀ t x, f (Φ t x) = c / (2 * a) + exp (2 * a * t) * (f x - c / (2 * a))) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v : V,
        (∀ t, HasDerivAt (fun r ↦ pullbackPairing w (Φ r) e z u v)
          (2 * (exp (2 * a * t) * (ddC n X f).val e z ![u,v])) t) ∧
        (∀ t, a * pullbackPairing w (Φ t) e z u v =
          hs.positive.ricci.val e z ![u,v] + exp (2 * a * t) * (ddC n X f).val e z ![u,v]) ∧
        Tendsto (fun t ↦ a * pullbackPairing w (Φ t) e z u v) atBot
          (𝓝 (hs.positive.ricci.val e z ![u,v])) := by
  obtain ⟨c,hid⟩ := hs.affine_gradientSq hc
  obtain ⟨Φ,hΦ,hγ,hd⟩ := hs.positive.exists_gradient_flow_of_complete f hs.holomorphic
    (hs.positive.exists_global_gradient_curve_of_affine_gradientSq hs.complete f hid)
  obtain ⟨hode,hp⟩ := hs.positive.potential_eq_of_affine_gradientSq f hs.scale_pos.ne' hid Φ hγ
  refine ⟨c,Φ,hid,hΦ,hγ,hd,hode,hp,fun e z hz u v ↦ ?_⟩
  have h := hs.positive.pullbackPairing_of_shifted_homogeneous f Φ hγ hp hd e hz u v
  have he : hs.positive.ricci.val e z ![u,v] + (ddC n X f).val e z ![u,v] =
      a * w.val e z ![u,v] :=
    congrArg (fun b : ↥(closedForms n X) ↦ b.val e z ![u,v]) hs.equation
  have hform (t : ℝ) : a * pullbackPairing w (Φ t) e z u v =
      hs.positive.ricci.val e z ![u,v] + exp (2 * a * t) * (ddC n X f).val e z ![u,v] := by
    rw [(h t).2, ← he]
    ring
  refine ⟨fun t ↦ (h t).1,hform,?_⟩
  have ht : Tendsto (fun t : ℝ ↦ exp (2 * a * t)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (mul_pos zero_lt_two hs.scale_pos)).mpr tendsto_id)
  simp only [hform]
  simpa only [zero_mul, add_zero] using
    (ht.mul_const ((ddC n X f).val e z ![u,v])).const_add (hs.positive.ricci.val e z ![u,v])

/-- Nonnegativity follows from the backward limit of the scaled pullbacks.
No sign condition enters the construction of the flow. -/
theorem ricci_nonneg_of_constant_scalar_via_flow (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = s) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (v : V) : 0 ≤ hs.positive.ricci.val e z ![v,Complex.I • v] := by
  obtain ⟨_,Φ,_,_,_,_,_,_,h⟩ := hs.exists_gradient_flow_of_constant_scalar hc
  apply ge_of_tendsto (h e z hz v (Complex.I • v)).2.2
  refine Eventually.of_forall fun t ↦ mul_nonneg hs.scale_pos.le ?_
  let q := achart V (Φ t (e.val.symm z))
  have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  let F := q.val ∘ Φ t ∘ e.val.symm
  change 0 ≤ w.val q (F z) ![fderiv ℂ F z v, fderiv ℂ F z (Complex.I • v)]
  rw [map_smul]
  by_cases hv : fderiv ℂ F z v = 0
  · exact ((w.val q (F z)).map_coord_zero (0 : Fin 2) hv).ge
  exact (hs.positive q _ (q.val.map_source hq) _ hv).le

end LeanGeometry.Kahler.IsKahlerRicciShrinker
