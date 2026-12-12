module

public import LeanGeometry.GMT.QValued.DLSEmbedScalar
import LeanGeometry.GMT.QValued.DLSTraceRellich
import LeanGeometry.GMT.QValued.DLSPoincareCoercive
import TauCeti.Analysis.Sobolev.W1p.DirichletGrowth
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative

/-!
# A scalar Poincaré–Sobolev inequality for DLS 2.12 / 4.9

A vanishing weak gradient makes the precise representative locally constant.
On a connected domain we thus have a one-dimensional kernel. The compact
embedding in Lᵖ controls the full Sobolev norm modulo constants, then the
continuous embedding gives all finite exponents up to p*.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric TopologicalSpace TauCeti
open scoped NNReal ENNReal Topology

variable {n : ℕ} {Ω : Opens (Source (n+1))}
local notation "X" => Source (n+1)

private theorem locally_constant_eq {u : X → ℝ} (hc : IsConnected (Ω : Set X))
    (hl : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, u y = u x) : ∃ c : ℝ, ∀ y ∈ Ω, u y = c := by
  obtain ⟨x,hx⟩ := hc.1
  have ho (P : ℝ → Prop) : IsOpen {y | y ∈ Ω ∧ P (u y)} := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy,hP⟩
    filter_upwards [Ω.isOpen.mem_nhds hy,hl y hy] with z hz he
    exact ⟨hz,he.symm ▸ hP⟩
  refine ⟨u x,fun y hy => ?_⟩
  by_contra h
  obtain ⟨z,_,hz,hz'⟩ := hc.2 _ _ (ho (· = u x)) (ho (· ≠ u x))
    (fun z hz => (eq_or_ne (u z) (u x)).imp (fun e => ⟨hz,e⟩) (fun e => ⟨hz,e⟩))
    ⟨x,hx,hx,rfl⟩ ⟨y,hy,hy,h⟩
  exact hz'.2 hz.2

/-- A Sobolev function with vanishing weak gradient on a connected open set
is almost everywhere constant, also for p = 1. -/
theorem dls_constant_of_gradient_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hc : IsConnected (Ω : Set X)) (w : W1p volume Ω p) (hw : W1p.gradient w = 0) :
    ∃ c : ℝ, (W1p.value w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] fun _ => c := by
  let u := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value w)
  have hzero (s : Set X) (hs : s ⊆ Ω) : ∫ z in s, ‖W1p.gradient w z‖ = 0 := by
    apply integral_eq_zero_of_ae
    rw [hw]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs
      (Lp.coeFn_zero X p (volume.restrict (Ω : Set X)))] with z hz
    simp only [hz,Pi.zero_apply,norm_zero]
  have hl : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, u y = u x := by
    intro x hx
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    filter_upwards [ball_mem_nhds x (half_pos hε)] with y hy
    rw [mem_ball,dist_comm] at hy
    have hs : closedBall x (2 * dist x y) ⊆ (Ω : Set X) :=
      fun z hz => hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))
    have hd := W1p.dist_preciseRepresentative_le_of_setIntegral_norm_gradient_le
      (M := 0) (α := 1) one_pos w hs (fun r _ hr => by
        rw [zero_mul,hzero _ ((ball_subset_closedBall.trans
          (closedBall_subset_closedBall hr)).trans hs)]) (fun r _ hr => by
        rw [zero_mul,hzero _ (fun z hz => hs (mem_closedBall.mpr (by
          rw [mem_ball] at hz
          linarith [dist_triangle z y x,dist_comm x y])))])
    rw [mul_zero,zero_mul,mul_zero] at hd
    exact (dist_le_zero.mp hd).symm
  obtain ⟨c,hc'⟩ := locally_constant_eq hc hl
  refine ⟨c,(W1p.ae_eq_preciseRepresentative w).trans ?_⟩
  exact (ae_restrict_mem Ω.isOpen.measurableSet).mono hc'

private theorem smul_one_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ω : Set X))] (c : ℝ) :
    (W1p.value (c • W1p.const 1 : W1p volume Ω p) : X → ℝ)
      =ᵐ[volume.restrict (Ω : Set X)] fun _ => c := by
  rw [← W1p.valueL_apply,map_smul,W1p.valueL_apply,W1p.value_const]
  filter_upwards [Lp.coeFn_smul c (Lp.const p (volume.restrict (Ω : Set X)) (1 : ℝ)),
    Lp.coeFn_const p (volume.restrict (Ω : Set X)) (1 : ℝ)] with z hs he
  rw [hs,Pi.smul_apply,he,Function.const_apply,smul_eq_mul,mul_one]

set_option maxHeartbeats 650000 in
/-- Scalar Poincaré–Sobolev inequality up to and including the critical exponent,
without trace constraints. The constant is independent of the function. -/
theorem dls_scalar_poincare {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hb : Bornology.IsBounded (Ω : Set X)) (hc : IsConnected (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) (hp : p ≤ ↑(n+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W1p volume Ω p, ∃ c : ℝ,
      MemLp (fun x => W1p.value w x - c) q (volume.restrict (Ω : Set X)) ∧
      (eLpNorm (fun x => W1p.value w x - c) q (volume.restrict (Ω : Set X))).toReal ≤
        C * ‖W1p.gradient w‖ := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨D,hD,he⟩ := dls_scalar_embedding hb h hp hq hsub
  have hk (w : W1p volume Ω p) (hw : W1p.gradientL w = 0) :
      ∃ c : ℝ, w = c • (W1p.const 1 : W1p volume Ω p) := by
    rw [W1p.gradientL_apply] at hw
    obtain ⟨c,he⟩ := dls_constant_of_gradient_eq_zero hc w hw
    exact ⟨c,W1p.ext_value (Lp.ext (he.trans (smul_one_ae c).symm))⟩
  obtain ⟨M,hM,hb'⟩ := dls_poincare_modulo_line W1p.valueL W1p.gradientL
    (W1p.const 1 : W1p volume Ω p) (dls_isCompactOperator_valueL_all ENNReal.coe_ne_top hb h)
    (fun w => by
      rw [W1p.valueL_apply,W1p.gradientL_apply]
      exact W1p.norm_le_norm_value_add_norm_gradient w)
    (by rw [W1p.gradientL_apply,W1p.gradient_const]) hk
  refine ⟨D*M,mul_nonneg hD hM,fun w => ?_⟩
  obtain ⟨c,hc'⟩ := hb' w
  rw [W1p.gradientL_apply] at hc'
  obtain ⟨hm,hn⟩ := he (w - c • W1p.const 1)
  have ha : (W1p.value (w - c • W1p.const 1) : X → ℝ)
      =ᵐ[volume.restrict (Ω : Set X)] fun x => W1p.value w x - c := by
    rw [← W1p.valueL_apply,map_sub,W1p.valueL_apply,W1p.valueL_apply]
    filter_upwards [Lp.coeFn_sub (W1p.value w) (W1p.value (c • W1p.const 1 : W1p volume Ω p)),
      smul_one_ae (Ω := Ω) (p := p) c] with z hs he'
    rw [hs,Pi.sub_apply,he']
  refine ⟨c,hm.ae_eq ha,?_⟩
  rw [← eLpNorm_congr_ae ha,mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left hc' hD)

end LeanGeometry.QValued
