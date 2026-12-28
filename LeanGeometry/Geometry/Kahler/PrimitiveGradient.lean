module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import LeanGeometry.Geometry.Kahler.PrimitiveVelocity
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuous differentiability of the limiting potential

Cauchy–Schwarz for differences of the rescaled metrics bounds the
oscillation of the differentials by the square root of the error on
the gradient line. Its continuous limit permits application of Dini's
theorem without any continuity hypothesis on the limiting metric.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set KAWA Real
open scoped Topology Manifold ContDiff

private theorem contDiffOn_of_fderiv_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (ho : IsOpen U) {F : ℝ → E → ℝ} {f : E → ℝ}
    (hd : ∀ t, ContDiffOn ℝ 1 (F t) U)
    (hl : ∀ x ∈ U, Tendsto (fun t ↦ F t x) atTop (𝓝 (f x)))
    {R : ℝ → E → ℝ} (hR : TendstoLocallyUniformlyOn R 0 atTop U)
    (hb : ∀ x ∈ U, ∀ s t, 0 ≤ s → s ≤ t →
      dist (fderiv ℝ (F s) x) (fderiv ℝ (F t) x) ≤ R s x) :
    ContDiffOn ℝ 1 f U ∧
      TendstoLocallyUniformlyOn (fun s ↦ fderiv ℝ (F s)) (fderiv ℝ f) atTop U := by
  let D (x : E) := limUnder atTop (fun s ↦ fderiv ℝ (F s) x)
  have hD (x : E) (hx : x ∈ U) : Tendsto (fun s ↦ fderiv ℝ (F s) x) atTop (𝓝 (D x)) := by
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((hR.tendsto_at hx).eventually (gt_mem_nhds hε))).exists
    refine ⟨s,fun t ht ↦ ?_⟩
    rw [dist_comm]
    exact (hb x hx s t hs ht).trans_lt hs'
  have hu : TendstoLocallyUniformlyOn (fun s ↦ fderiv ℝ (F s)) D atTop U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨S,hS,h⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hR ε hε x hx
    refine ⟨S ∩ U, inter_mem hS self_mem_nhdsWithin, ?_⟩
    filter_upwards [h,eventually_ge_atTop (0 : ℝ)] with s hs h0 y hy
    have hy' := hs y hy.1
    rw [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs] at hy'
    rw [dist_comm]
    refine lt_of_le_of_lt ?_ ((le_abs_self _).trans_lt hy')
    exact le_of_tendsto (tendsto_const_nhds.dist (hD y hy.2))
      ((eventually_ge_atTop s).mono fun t ht ↦ hb y hy.2 s t h0 ht)
  have hdiff (x : E) (hx : x ∈ U) : HasFDerivAt f (D x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn ho hu
      (fun t y hy ↦ ((hd t).contDiffAt (ho.mem_nhds hy)).differentiableAt_one.hasFDerivAt) hl hx
  have hu' := hu.congr_right (g := fderiv ℝ f) fun x hx ↦ (hdiff x hx).fderiv.symm
  refine ⟨?_,hu'⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun x hx ↦ (hdiff x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hu'.continuousOn (Eventually.of_forall
    (fun t ↦ (hd t).continuousOn_fderiv_of_isOpen ho le_rfl)).frequently

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

private theorem pullback_linear (w : ↥(closedForms n X)) (P : X → X) (e : Chart n X)
    (z x u v : V) (r : ℝ) :
    pullbackPairing w P e z (r • x + u) (Complex.I • v) =
      r * pullbackPairing w P e z x (Complex.I • v) + pullbackPairing w P e z u (Complex.I • v) := by
  let q := achart V (P (e.val.symm z))
  let F := q.val ∘ P ∘ e.val.symm
  let T := fderiv ℂ F z
  let A := w.val q (F z)
  change A.curryLeft (T (r • x + u)) ![T (Complex.I • v)] = _
  rw [map_add, T.map_smul_of_tower r, map_add, map_smul, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

private theorem pullback_symm (w : ↥(closedForms n X)) (P : X → X) (e : Chart n X)
    (z u v : V) :
    pullbackPairing w P e z u (Complex.I • v) = pullbackPairing w P e z v (Complex.I • u) := by
  let q := achart V (P (e.val.symm z))
  let F := q.val ∘ P ∘ e.val.symm
  let T := fderiv ℂ F z
  have hq : P (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  obtain ⟨A,hA,ha⟩ := (w.property.2.1 q (F z) (q.val.map_source hq)).2.2
  change w.val q (F z) ![T u,T (Complex.I • v)] = w.val q (F z) ![T v,T (Complex.I • u)]
  rw [map_smul, map_smul, ha, ha, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.I_mul_im, Complex.I_mul_im,
    ← star_hermitian_pairing hA, Complex.star_def, Complex.conj_re]

private theorem pairing_sub_sq_le (w : ↥(closedForms n X)) (P R : X → X) (e : Chart n X)
    (z u v : V) (r s : ℝ) :
    let B := fun x y ↦ r * pullbackPairing w P e z x (Complex.I • y) -
      s * pullbackPairing w R e z x (Complex.I • y)
    (∀ x, 0 ≤ B x x) → B u v ^ 2 ≤ B u u * B v v := by
  intro B hb
  have hlin (x y p : V) (a : ℝ) : B (a • x + y) p = a * B x p + B y p := by
    unfold B
    rw [pullback_linear,pullback_linear]
    ring
  have hs (x y : V) : B x y = B y x := by
    unfold B
    rw [pullback_symm w P e z x y,pullback_symm w R e z x y]
  have h (a : ℝ) : 0 ≤ B u u * (a * a) + (2 * B u v) * a + B v v := by
    have ht := hb (a • u + v)
    rw [hlin,hs u,hlin,hs v (a • u + v),hlin,hs v u] at ht
    linarith only [ht]
  have hd := discrim_le_zero h
  rw [discrim] at hd
  linarith only [hd]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem derivative_dist_le (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (Q : V) (a c : ℝ)
    (D : ℝ → V →L[ℝ] ℝ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    let B := fun r u v ↦ exp (-2 * a * r) * pullbackPairing w (Φ r) e z u (Complex.I • v)
    (∀ r v, D r v = B r Q v) → (∀ v, Antitone (fun r ↦ B r v v) ∧ ∀ r, 0 ≤ B r v v) →
      Tendsto (fun r ↦ B r Q Q) atTop (𝓝 c) →
      dist (D s) (D t) ≤ √((B s Q Q - c) * ‖w.val e z‖) := by
  intro B hD hm hl
  have hc (r : ℝ) : c ≤ B r Q Q := (hm Q).1.le_of_tendsto hl r
  have hn := sub_nonneg.mpr (hc s)
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (norm_nonneg v))
  rw [sub_apply, hD, hD, Real.norm_eq_abs, sq_abs, mul_pow,
    sq_sqrt (mul_nonneg hn (norm_nonneg _)), mul_assoc]
  have hB : (B s Q v - B t Q v) ^ 2 ≤ (B s Q Q - B t Q Q) * (B s v v - B t v v) :=
    pairing_sub_sq_le w (Φ s) (Φ t) e z Q v (exp (-2 * a * s)) (exp (-2 * a * t))
      fun x ↦ sub_nonneg.mpr ((hm x).1 hst)
  refine hB.trans (mul_le_mul (sub_le_sub_left (hc t) _) ?_
    (sub_nonneg.mpr ((hm v).1 hst)) hn)
  refine (sub_le_self _ ((hm v).2 t)).trans (((hm v).1 hs).trans ?_)
  have h := (w.val e z).le_opNorm ![v,Complex.I • v]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul,
    Complex.norm_I, one_mul, ← sq, Real.norm_eq_abs] at h
  simpa only [B,mul_zero,exp_zero,one_mul,pullbackPairing_zero w Φ e hz]
    using (le_abs_self _).trans h

/-- The homogeneous potential is continuously differentiable. Its
differential is the limit of the pairings with the original gradient,
with the corresponding Cauchy–Schwarz bound. No convergence assumption
on the spatial derivatives is needed. -/
theorem IsPositiveForm.contDiffOn_rescaled_limit (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b : ℝ} {G : X → ℝ} (hG : Continuous G)
    (hlim : ∀ x, Tendsto (fun t ↦ exp (-2 * a * t) * (f (Φ t x) + b)) atTop (𝓝 (G x)))
    (e : Chart n X)
    (hreg : ∀ (t : ℝ) (q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z)
    (hm : ∀ z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t) :
    let F (t : ℝ) (z : V) := exp (-2 * a * t) * (f (Φ t (e.val.symm z)) + b)
    let g := G ∘ e.val.symm
    let B := fun t z u v ↦ exp (-2 * a * t) * pullbackPairing w (Φ t) e z u (Complex.I • v)
    ContDiffOn ℝ 1 g e.val.target ∧
      TendstoLocallyUniformlyOn (fun t ↦ fderiv ℝ (F t)) (fderiv ℝ g) atTop e.val.target ∧
      ∀ z ∈ e.val.target, let Q := hw.chartGradient f e z
        fderiv ℝ g z Q = 2 * a * g z ∧ ∀ v,
          Tendsto (fun t ↦ B t z Q v) atTop (𝓝 (fderiv ℝ g z v)) ∧
          fderiv ℝ g z v ^ 2 ≤ 2 * a * g z * (⨅ t, B t z v v) := by
  intro F g B
  let Q := hw.chartGradient f e
  let H := fun t z ↦ B t z (Q z) (Q z)
  let R := fun t z ↦ √((H t z - 2 * a * g z) * ‖w.val e z‖)
  have hd (t : ℝ) (z : V) (hz : z ∈ e.val.target) :=
    hw.rescaled_potential_derivative f Φ hγ a b t e hz
      (fun q hq ↦ hreg t q z hz hq)
  have hl (z : V) (hz : z ∈ e.val.target) :
      Tendsto (fun t ↦ H t z) atTop (𝓝 (2 * a * g z)) :=
    hw.tendsto_rescaled_gradient_pairing f Φ hγ e hz (fun t q hq ↦ hreg t q z hz hq)
      (hlim _) (hm z hz (Q z)).1 (hm z hz (Q z)).2
  have hR : TendstoLocallyUniformlyOn R 0 atTop e.val.target := by
    refine Antitone.tendstoLocallyUniformlyOn_of_forall_tendsto ?_ ?_ continuousOn_const ?_
    · intro t
      have hc : ContinuousOn (H t) e.val.target := by
        have hf : ContDiffOn ℝ 2 (F t) e.val.target :=
          fun z hz ↦ (hd t z hz).1.contDiffWithinAt
        have hq : ContinuousOn Q e.val.target :=
          fun z hz ↦ (hw.chartGradient_smooth f e hz).continuousAt.continuousWithinAt
        exact ((hf.continuousOn_fderiv_of_isOpen e.val.open_target (by norm_num)).clm_apply
          hq).congr fun z hz ↦ ((hd t z hz).2.1 (Q z)).symm
      have hg : ContinuousOn g e.val.target := hG.comp_continuousOn e.val.continuousOn_symm
      have hw' : ContinuousOn (w.val e) e.val.target :=
        fun z hz ↦ (w.property.2.1 e z hz).1.continuousAt.continuousWithinAt
      exact ((hc.sub (continuousOn_const.mul hg)).mul hw'.norm).sqrt
    · intro z hz s t hst
      exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (sub_le_sub_right ((hm z hz (Q z)).1 hst) _) (norm_nonneg _))
    · intro z hz
      simpa only [sub_self,zero_mul,sqrt_zero,Pi.zero_apply] using
        (((hl z hz).sub_const (2 * a * g z)).mul_const ‖w.val e z‖).sqrt
  obtain ⟨hc,ht⟩ := contDiffOn_of_fderiv_dist_le (F := F) (f := g) e.val.open_target
    (fun t z hz ↦ ((hd t z hz).1.of_le (by norm_num)).contDiffWithinAt)
    (fun z _ ↦ hlim _) hR (fun z hz s t hs hst ↦
      derivative_dist_le w Φ e hz (Q z) a (2 * a * g z) (fun r ↦ fderiv ℝ (F r) z) s t hs hst
        (fun r ↦ (hd r z hz).2.1) (hm z hz) (hl z hz))
  refine ⟨hc,ht,?_⟩
  intro z hz
  have hT (v : V) : Tendsto (fun t ↦ B t z (Q z) v) atTop (𝓝 (fderiv ℝ g z v)) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.tendsto.comp
      (ht.tendsto_at hz)
    exact h.congr fun t ↦ (hd t z hz).2.1 v
  refine ⟨tendsto_nhds_unique (hT (Q z)) (hl z hz), fun v ↦ ⟨hT v,?_⟩⟩
  have hB : BddBelow (range (fun t ↦ B t z v v)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (hm z hz v).2 t
  have hv := tendsto_atTop_ciInf (hm z hz v).1 hB
  refine le_of_tendsto_of_tendsto' ((hT v).pow 2) ((hl z hz).mul hv) fun t ↦ ?_
  have h := pairing_sub_sq_le w (Φ t) (Φ t) e z (Q z) v (exp (-2 * a * t)) 0
  simp only [zero_mul, sub_zero] at h
  exact h (fun u ↦ (hm z hz u).2 t)

end LeanGeometry.Kahler
