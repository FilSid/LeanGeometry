module

public import LeanGeometry.Bridges.Kahler.HorizontalBackwardFlow
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardZero
import LeanGeometry.Geometry.Kahler.HorizontalHessianFlow
import LeanGeometry.Geometry.Kahler.HorizontalBackwardCompact
import LeanGeometry.Geometry.Kahler.HorizontalBackwardLimit

/-! # Holomorphicity of the limit projection by backward transport

Choose a target chart at the backward limit of an orbit of the normalized
gradient. Undo the horizontal contraction in its flow differentials.
An isometric subsequence then transports vanishing of the antiholomorphic
derivative at the backward limit to vanishing at the initial point.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The smooth limit projection is holomorphic in each chart. -/
theorem IsKahlerRicciShrinker.wirtingerBar_projection_eq_zero_of_limit
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) :
    wirtingerBar (fun x ↦ (metricMatrix w e x)⁻¹ * metricMatrix (ddC n X p) e x) z v = 0 := by
  obtain ⟨ha, Ψ, _, hγ, hscl, hb, hd⟩ := hs.exists_gradient_flow_of_limit G p hp hG hP
  obtain ⟨y,hy,hpy⟩ := hb (e.val.symm z)
  let q := achart V y
  have hq : y ∈ q.val.source := mem_chart_source _ _
  have hy' := q.val.map_source hq
  have h₀ : hs.positive.gradientSq p (q.val.symm (q.val y)) = 0 := by
    rw [q.val.left_inv hq, hs.positive.gradientSq_of_scaled_limit G p hs.scale_pos hp hG,
      hpy, mul_zero]
  have hzero := hs.positive.wirtingerBar_projection_eq_zero_of_gradientSq_zero p q hy' h₀ (ha q)
    (fun _ h ↦ hs.chartRealCovDeriv_eq_projection_of_limit G p hp hG hP q h)
  obtain ⟨b,hb⟩ := eventually_atBot.mp (hy.eventually (q.val.open_source.eventually_mem hq))
  let τ := fun j : ℕ ↦ min b (-(j : ℝ))
  have ht : Tendsto τ atTop atBot := by
    refine tendsto_atBot.2 fun c ↦ ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-c))] with j hj
    exact min_le_of_right_le (neg_le.mp hj)
  have hx (j : ℕ) : Ψ (τ j) (e.val.symm z) ∈ q.val.source := hb _ (min_le_left _ _)
  let F := fun j ↦ q.val ∘ Ψ (τ j) ∘ e.val.symm
  have hF : Tendsto (fun j ↦ F j z) atTop (𝓝 (q.val y)) :=
    (q.val.continuousAt hq).tendsto.comp (hy.comp ht)
  have hiso (j : ℕ) := hs.positive.exists_isometry_of_homogeneous p Ψ hγ hscl hd
    (τ j) e q hz (hx j) (hP e z hz).1
  choose L hL hD using fun j ↦ (hiso j).2
  obtain ⟨φ, K, hφ, hK, hk⟩ := hs.positive.exists_tendsto_isometry e q hz hy' hF L hL
  have hc := (hs.positive.contDiffAt_inverse_mul_metricMatrix (ddC n X p) q hy').of_le
    (m := 1) (by simp)
  refine hs.positive.wirtingerBar_projection_eq_zero_of_tendsto (ddC n X p) e hz
    (fun x h ↦ (hP e x h).1) hc hzero (F := F ∘ φ)
    (fun j ↦ (hd _ e q z hz (hx (φ j))).1) (hF.comp hφ.tendsto_atTop) ?_
    (J := L ∘ φ) hK hk (r := fun j ↦ Real.exp (τ (φ j)))
    (Real.tendsto_exp_atBot.comp (ht.comp hφ.tendsto_atTop))
    (fun _ ↦ Real.exp_ne_zero _) (fun j ↦ hD (φ j)) v
  intro j
  have hcont : Continuous (Ψ (τ (φ j))) := Ψ.continuous continuous_const continuous_id
  filter_upwards [e.val.open_target.eventually_mem hz,
    (hcont.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem (hx (φ j)))] with x hxe hxq
  exact (hs.positive.exists_isometry_of_homogeneous p Ψ hγ hscl hd
    (τ (φ j)) e q hxe hxq (hP e x hxe).1).1

end LeanGeometry.Kahler
