module

public import LeanGeometry.Geometry.Kahler.DiracOperator
import LeanGeometry.LinearAlgebra.DiracExteriorDerivative

/-!
# Extending compactly supported chart polyvectors

Push the coefficients forward by the full exterior representation in each
overlapping chart. The compact support has closed image in the manifold, so the
zero extension is smooth even across the boundary of the original chart.
-/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA Matrix Exterior Filter
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)

private def push (e q : Chart n X) (z : V) : Spin n :=
  lift (LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap)

private theorem push_self (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    push e e z = 1 := by
  have h : e.val ∘ e.val.symm =ᶠ[𝓝 z] id :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ e.val.right_inv hy
  rw [push, h.fderiv_eq, fderiv_id]
  exact (congrArg lift LinearMap.toMatrix'_id).trans (lift_one n)

private def moved (e : Chart n X) (u : V → W) (q : Chart n X) (z : V) : W :=
  e.val.source.indicator (fun x ↦ push e q (e.val x) *ᵥ u (e.val x)) (q.val.symm z)

private theorem moved_zero (e : Chart n X) (u : V → W) (q : Chart n X) {z : V}
    (h : q.val.symm z ∉ e.val.symm '' tsupport u) : moved e u q z = 0 := by
  unfold moved
  by_cases hx : q.val.symm z ∈ e.val.source
  · have hn : e.val (q.val.symm z) ∉ tsupport u :=
      fun hs ↦ h ⟨_, hs, e.val.left_inv hx⟩
    rw [Set.indicator_of_mem hx, image_eq_zero_of_notMem_tsupport hn, mulVec_zero]
  exact Set.indicator_of_notMem hx _

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

private theorem push_comp (e q r : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (hr : x ∈ r.val.source) :
    push e r (e.val x) = push q r (q.val x) * push e q (e.val x) := by
  have hx : e.val.symm (e.val x) ∈ q.val.source := by rwa [e.val.left_inv he]
  have h : r.val ∘ e.val.symm =ᶠ[𝓝 (e.val x)] (r.val ∘ q.val.symm) ∘ (q.val ∘ e.val.symm) := by
    filter_upwards [(e.val.continuousAt_symm (e.val.map_source he)).eventually
      (q.val.open_source.eventually_mem hx)] with y hy
    exact congrArg r.val (q.val.left_inv hy).symm
  have hd : DifferentiableAt ℂ (r.val ∘ q.val.symm) ((q.val ∘ e.val.symm) (e.val x)) := by
    rw [Function.comp_apply, e.val.left_inv he]
    exact (chart_change_contDiffAt q r (q.val.map_source hq)
      (by rwa [q.val.left_inv hq])).differentiableAt (by simp)
  have hd' := (chart_change_contDiffAt e q (e.val.map_source he) hx).differentiableAt (by simp)
  unfold push
  rw [h.fderiv_eq, fderiv_comp _ hd hd', Function.comp_apply, e.val.left_inv he,
    ← lift_mul, ← LinearMap.toMatrix'_comp]
  rfl

private theorem moved_change (e : Chart n X) (u : V → W) (q r : Chart n X) (z : V)
    (hz : z ∈ q.val.target) (hr : q.val.symm z ∈ r.val.source) :
    moved e u r (r.val (q.val.symm z)) = push q r z *ᵥ moved e u q z := by
  unfold moved
  rw [r.val.left_inv hr]
  by_cases hx : q.val.symm z ∈ e.val.source
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      push_comp e q r hx (q.val.map_target hz) hr, q.val.right_inv hz, mulVec_mulVec]
  rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mulVec_zero]

private theorem push_smooth (e q : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (hq : e.val.symm z ∈ q.val.source) :
    ContDiffAt ℝ ∞ (push e q) z := by
  have hd := (chart_change_contDiffAt e q hz hq).fderiv_right (m := ω) (by simp)
  have hJ : ContDiffAt ℂ ω
      (fun y ↦ LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) y).toLinearMap) z := by
    refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
    exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single j 1))) i
  exact (contDiff_lift n).contDiffAt.comp z ((hJ.restrict_scalars ℝ).of_le le_top)

variable [T2Space X]

private theorem moved_smooth (e : Chart n X) (u : V → W) (hsm : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target)
    (q : Chart n X) (z : V) (hz : z ∈ q.val.target) : ContDiffAt ℝ ∞ (moved e u q) z := by
  by_cases hx : q.val.symm z ∈ e.val.source
  · let F := e.val ∘ q.val.symm
    have hF := ((chart_change_contDiffAt q e hz hx).restrict_scalars ℝ).of_le (m := ∞) le_top
    have hp := (push_smooth e q (e.val.map_source hx)
      (by rw [e.val.left_inv hx]; exact q.val.map_target hz)).comp z hF
    have hu := hsm.contDiffAt.comp z hF
    have hm : ContDiffAt ℝ ∞ (fun y ↦ push e q (F y) *ᵥ u (F y)) z := by
      refine contDiffAt_pi.mpr fun I ↦ ?_
      change ContDiffAt ℝ ∞ (fun y ↦ ∑ J, push e q (F y) I J * u (F y) J) z
      refine ContDiffAt.sum fun J _ ↦ ?_
      exact (contDiffAt_pi.mp (contDiffAt_pi.mp hp I) J).mul (contDiffAt_pi.mp hu J)
    exact hm.congr_of_eventuallyEq
      (((q.val.continuousAt_symm hz).eventually (e.val.open_source.eventually_mem hx)).mono
        fun y hy ↦ Set.indicator_of_mem hy _)
  · have hK : IsCompact (e.val.symm '' tsupport u) :=
      hc.image_of_continuousOn (e.val.continuousOn_symm.mono hs)
    have hn : q.val.symm z ∉ e.val.symm '' tsupport u := by
      rintro ⟨y, hy, h⟩
      exact hx (h ▸ e.val.map_target (hs hy))
    refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [(q.val.continuousAt_symm hz).eventually
      (hK.isClosed.isOpen_compl.eventually_mem hn)] with y hy
    exact moved_zero e u q hy

variable (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (e : Chart n X)
  (u : (Fin n → ℂ) → Finset (Fin n) → ℂ) (hsm : ContDiff ℝ ∞ u)
  (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target)

/-- Extend a compactly supported polyvector in a single chart to the whole manifold. -/
def extend : PolySection hw f :=
  ofLocal hw f (moved e u) (moved_smooth e u hsm hc hs) (moved_change e u)

variable {hw f e u hsm hc hs} in
private theorem extend_coeff_aux (q : Chart n X) {z : V} (hz : z ∈ q.val.target) :
    (extend hw f e u hsm hc hs).coeff q z = moved e u q z :=
  ofLocal_coeff q hz

/-- The original coefficients are recovered on the entire model space. -/
@[simp] theorem extend_coeff : (extend hw f e u hsm hc hs).coeff e = u := by
  funext z
  by_cases hz : z ∈ e.val.target
  · rw [extend_coeff_aux e hz, moved,
      Set.indicator_of_mem (e.val.map_target hz), e.val.right_inv hz,
      push_self e hz, one_mulVec]
  exact ((extend hw f e u hsm hc hs).coeff_mem.1 e z hz).trans
    (image_eq_zero_of_notMem_tsupport (fun hy ↦ hz (hs hy))).symm

/-- Outside the image of the support, all representatives vanish on a neighborhood.
This also controls their derivatives. -/
theorem extend_coeff_eventually_eq_zero (q : Chart n X) {z : V} (hz : z ∈ q.val.target)
    (hout : q.val.symm z ∉ e.val.symm '' tsupport u) :
    (extend hw f e u hsm hc hs).coeff q =ᶠ[𝓝 z] 0 := by
  have hK : IsCompact (e.val.symm '' tsupport u) :=
    hc.image_of_continuousOn (e.val.continuousOn_symm.mono hs)
  filter_upwards [q.val.open_target.eventually_mem hz, (q.val.continuousAt_symm hz).eventually
    (hK.isClosed.isOpen_compl.eventually_mem hout)] with y hy hy'
  exact (extend_coeff_aux q hy).trans (moved_zero e u q hy')

/-- The extended coefficients vanish outside the original chart or the support in it. -/
theorem extend_coeff_eq_zero (q : Chart n X) {z : V} (hz : z ∈ q.val.target)
    (hout : q.val.symm z ∉ e.val.source ∨ e.val (q.val.symm z) ∉ tsupport u) :
    (extend hw f e u hsm hc hs).coeff q z = 0 := by
  refine (extend_coeff_eventually_eq_zero hw f e u hsm hc hs q hz ?_).eq_of_nhds
  rintro ⟨y, hy, h⟩
  rw [← h, e.val.right_inv (hs hy)] at hout
  exact hout.elim (fun hn ↦ hn (e.val.map_target (hs hy))) (fun hn ↦ hn hy)

/-- Extension is additive on compactly supported local fields. -/
theorem extend_add (v : V → W) (hsm' : ContDiff ℝ ∞ v) (hc' : HasCompactSupport v)
    (hs' : tsupport v ⊆ e.val.target) :
    extend hw f e (u + v) (hsm.add hsm') (hc.add hc')
      ((tsupport_add u v).trans (Set.union_subset hs hs')) =
    extend hw f e u hsm hc hs + extend hw f e v hsm' hc' hs' := by
  refine ext fun q z hz ↦ ?_
  simp only [coeff_add, Pi.add_apply, extend_coeff_aux q hz]
  by_cases h : q.val.symm z ∈ e.val.source
  · simp only [moved, Set.indicator_of_mem h, Pi.add_apply, mulVec_add]
  simp only [moved, Set.indicator_of_notMem h, add_zero]

/-- Extension respects complex scalar multiplication. -/
theorem extend_smul (c : ℂ) :
    extend hw f e (c • u) (hsm.const_smul c) hc.smul_left
      ((tsupport_smul_subset_right (fun _ ↦ c) u).trans hs) =
    c • extend hw f e u hsm hc hs := by
  refine ext fun q z hz ↦ ?_
  simp only [coeff_smul, Pi.smul_apply, extend_coeff_aux q hz]
  by_cases h : q.val.symm z ∈ e.val.source
  · simp only [moved, Set.indicator_of_mem h, Pi.smul_apply, mulVec_smul]
  simp only [moved, Set.indicator_of_notMem h, smul_zero]

/-- The exterior transport preserves the parity of the original coefficients. -/
theorem extend_mem_grade {b : ℕ}
    (hu : ∀ z (I : Finset (Fin n)), I.card % 2 ≠ b → u z I = 0) :
    extend hw f e u hsm hc hs ∈ grade hw f b := by
  intro q z hz I hI
  rw [extend_coeff_aux q hz, moved]
  by_cases h : q.val.symm z ∈ e.val.source
  · rw [Set.indicator_of_mem h, push, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    by_cases hJ : I.card = J.card
    · rw [hu _ J (hJ ▸ hI), mul_zero]
    rw [lift_apply_of_card_ne _ hJ, zero_mul]
  rw [Set.indicator_of_notMem h]
  rfl

end
end LeanGeometry.Kahler.PolySection
