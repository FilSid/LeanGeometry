module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! # Locally uniform limits from a common chart gradient estimate

Apply the mean value inequality on smaller chart balls. The limit has
the same Lipschitz constants, and monotonicity upgrades convergence to
locally uniform convergence without any compactness of the manifold.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Filter Set Metric Topology
open scoped ContDiff NNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

private theorem bound_opNorm {L : V →L[ℝ] ℝ} (A : V [⋀^Fin 2]→L[ℝ] ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, L v ^ 2 ≤ c * A ![v,Complex.I • v]) :
    ‖L‖ ≤ Real.sqrt (c * ‖A‖) := by
  refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))
  rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (mul_nonneg hc (norm_nonneg _)),mul_assoc]
  have hA := A.le_opNorm ![v,Complex.I • v]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_smul,Complex.norm_I,one_mul,← sq] at hA
  exact (h v).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hA) hc)

/-- A decreasing family of nonnegative functions with a common local
gradient bound has locally uniform convergence and a locally Lipschitz
limit in every chart. -/
theorem exists_limit_of_chart_estimate (w : ↥(closedForms n X))
    {c : X → ℝ} (hc : Continuous c) (hn : ∀ x, 0 ≤ c x)
    {F : ℝ → X → ℝ} (hf : ∀ t, Continuous (F t)) (hmono : ∀ x, Antitone (fun t ↦ F t x))
    (hpos : ∀ t x, 0 ≤ F t x)
    (hd : ∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target →
      DifferentiableAt ℝ (F t ∘ e.val.symm) z ∧ ∀ v : V,
      fderiv ℝ (F t ∘ e.val.symm) z v ^ 2 ≤ c (e.val.symm z) * w.val e z ![v,Complex.I • v]) :
    ∃ G : X → ℝ, Continuous G ∧ TendstoLocallyUniformly F G atTop ∧
      (∀ x, 0 ≤ G x ∧ ∀ t, G x ≤ F t x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ ball z r ⊆ e.val.target ∧
          LipschitzOnWith K (G ∘ e.val.symm) (ball z r) ∧
          ∀ t : ℝ, 0 ≤ t → LipschitzOnWith K (F t ∘ e.val.symm) (ball z r) := by
  let G (x : X) := ⨅ t, F t x
  have hb (x : X) : BddBelow (range (fun t ↦ F t x)) := by
    exact ⟨0,by rintro _ ⟨t,rfl⟩; exact hpos t x⟩
  have ht (x : X) : Tendsto (fun t ↦ F t x) atTop (𝓝 (G x)) :=
    tendsto_atTop_ciInf (hmono x) (hb x)
  have hball (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ ball z r ⊆ e.val.target ∧
        LipschitzOnWith K (G ∘ e.val.symm) (ball z r) ∧
        ∀ t : ℝ, 0 ≤ t → LipschitzOnWith K (F t ∘ e.val.symm) (ball z r) := by
    let b (y : V) := Real.sqrt (c (e.val.symm y) * ‖w.val e y‖)
    have hbz : ContinuousAt b z := ((hc.continuousAt.comp (e.val.continuousAt_symm hz)).mul
      (w.property.2.1 e z hz).1.continuousAt.norm).sqrt
    let K : ℝ≥0 := ⟨b z + 1,add_nonneg (Real.sqrt_nonneg _) zero_le_one⟩
    have hlt : b z < (K : ℝ) := lt_add_one _
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (e.val.open_target.mem_nhds hz) (hbz (gt_mem_nhds hlt)))
    have hsub : ball z r ⊆ e.val.target := fun _ hy ↦ (hs hy).1
    have he (t : ℝ) (ht : 0 ≤ t) :
        LipschitzOnWith K (F t ∘ e.val.symm) (ball z r) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      rw [dist_eq_norm,dist_eq_norm]
      refine (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (fun a ha ↦ (hd t ht e a (hsub ha)).1) ?_ hy hx
      intro a ha
      exact (bound_opNorm (w.val e a) (hn _) (hd t ht e a (hsub ha)).2).trans
        (le_of_lt (hs ha).2)
    refine ⟨r,K,hr,hsub,?_,he⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    exact le_of_tendsto ((ht (e.val.symm x)).dist (ht (e.val.symm y)))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht' ↦
        lipschitzOnWith_iff_dist_le_mul.mp (he t ht') x hx y hy)
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    obtain ⟨r,_,hr,_,hl,_⟩ := hball e _ (e.val.map_source hx)
    have h := hl.continuousOn.continuousAt (ball_mem_nhds _ hr)
    apply (h.comp (e.val.continuousAt hx)).congr
    filter_upwards [e.val.open_source.eventually_mem hx] with y hy
    simp only [Function.comp_apply,e.val.left_inv hy]
  have hanti : Antitone F := fun _ _ h x ↦ hmono x h
  exact ⟨G,hG,hanti.tendstoLocallyUniformly_of_forall_tendsto hf hG ht,
    fun x ↦ ⟨le_ciInf (fun t ↦ hpos t x),fun t ↦ ciInf_le (hb x) t⟩,hball⟩

end LeanGeometry.Kahler
