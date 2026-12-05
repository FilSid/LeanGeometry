module

public import LeanGeometry.Ilmanen1995.RegularCurveTangentJoins
public import LeanGeometry.Ilmanen1995.RegularSpherePiecewisePeriods
import LeanGeometry.Ilmanen1995.RegularProductCharts
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! # No tangent jumps at the genuine material sphere subdivision -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : ProperImmersedSurfaceSlice M E) {y : E} {r : ℝ}

set_option maxHeartbeats 550000 in
/-- At a join of a once-around sphere period, the two genuine nonzero
one-sided native derivatives give the same immersed unit tangent. The
regular product coordinate of the squared radius is built at the join;
the period is locally injective even when the join wraps through zero. -/
public theorem unitTangent_eq_at_regularSphere_join
    {β : ℝ → ↥(S.position ⁻¹' Metric.sphere y r)} {p x d : ℝ}
    (hβ : Continuous β) (hx : 0 < x) (hxp : x ≤ p) (hd : 0 < d)
    (hPeriod : Periodic β p) (hInj : InjOn β (Ioc 0 p))
    (j : ℕ) (hj : (β x).val ∈ (S.charts j).source)
    (hReg : fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) ((S.charts j) (β x).val) ≠ 0)
    {v w : Plane}
    (hv : HasDerivWithinAt ((S.charts j : M → Plane) ∘ Subtype.val ∘ β) v (Icc (x-d) x) x)
    (hw : HasDerivWithinAt ((S.charts j : M → Plane) ∘ Subtype.val ∘ β) w (Icc x (x+d)) x)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) :
    let P := S.position ∘ S.inverse j
    let z := (S.charts j) (β x).val
    NormedSpace.normalize (fderiv ℝ P z v) = NormedSpace.normalize (fderiv ℝ P z w) := by
  intro P z
  let a := S.charts j
  let Q := (a : M → Plane) ∘ Subtype.val ∘ β
  let f (u : Plane) := ‖P u-y‖^2
  have hz : z ∈ a.target := a.map_source hj
  have hf : ContDiffOn ℝ 2 f a.target := ((S.smooth j).sub contDiffOn_const).norm_sq ℝ
  obtain ⟨e,hze,heSub,he,heInv,hfst⟩ := exists_regular_product_chart (by decide) a.open_target hf hz hReg
  let q (t : ℝ) := (e (Q t)).2
  have hβM : Continuous (Subtype.val ∘ β) := continuous_subtype_val.comp hβ
  have hACont : ContinuousAt (a : M → Plane) ((Subtype.val ∘ β) x) := a.continuousAt hj
  have hQAt : ContinuousAt Q x := hACont.comp hβM.continuousAt
  have hAnear : ∀ᶠ t in 𝓝 x, (β t).val ∈ a.source :=
    hβM.continuousAt.eventually (a.open_source.mem_nhds hj)
  have heNear : ∀ᶠ t in 𝓝 x, Q t ∈ e.source :=
    hQAt.eventually (e.open_source.mem_nhds hze)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hAnear.and heNear)
  let ε := min (d/2) (min (x/4) (δ/2))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hεd : ε ≤ d := (min_le_left _ _).trans (by linarith)
  have hεx : ε < x/2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hεδ : ε < δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let K := Icc (x-ε) (x+ε)
  let U := Icc (x-ε) x
  let V := Icc x (x+ε)
  have hUV : U ⊆ K := Icc_subset_Icc_right (by linarith)
  have hVV : V ⊆ K := Icc_subset_Icc_left (by linarith)
  have hxU : x ∈ U := right_mem_Icc.mpr (by linarith)
  have hxV : x ∈ V := left_mem_Icc.mpr (by linarith)
  have hKU : UniqueDiffWithinAt ℝ U x := uniqueDiffOn_Icc (by linarith) _ hxU
  have hKV : UniqueDiffWithinAt ℝ V x := uniqueDiffOn_Icc (by linarith) _ hxV
  have hNear (t : ℝ) (ht : t ∈ K) : (β t).val ∈ a.source ∧ Q t ∈ e.source := by
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hFirst (t : ℝ) (ht : t ∈ K) : (e (Q t)).1 = r^2 := by
    rw [hfst _ (hNear t ht).2]
    have hInv := S.inverse_eq j (a.map_source (hNear t ht).1)
    change ‖S.position (S.inverse j (a (β t).val))-y‖^2 = r^2
    rw [hInv,a.left_inv (hNear t ht).1]
    have hSphere := (β t).property
    change dist (S.position (β t).val) y = r at hSphere
    rw [← dist_eq_norm,hSphere]
  have hqC : ContinuousOn q K := continuous_snd.comp_continuousOn
    (e.continuousOn.comp (a.continuousOn.comp hβM.continuousOn (fun t ht ↦ (hNear t ht).1))
      (fun t ht ↦ (hNear t ht).2))
  have hqInj : InjOn q K := by
    intro s hs t ht hq
    have hChart : e (Q s) = e (Q t) := Prod.ext ((hFirst s hs).trans (hFirst t ht).symm) hq
    have hVal : (β s).val = (β t).val := a.injOn (hNear s hs).1 (hNear t ht).1
      (e.injOn (hNear s hs).2 (hNear t ht).2 hChart)
    exact injOn_Icc_of_periodic_of_injOn_Ioc hx hxp hεx hPeriod hInj hs ht (Subtype.ext hVal)
  have heD := (he.contDiffAt (e.open_source.mem_nhds hze)).differentiableAt (by decide)
  let l := (fderiv ℝ e z v).2
  let m := (fderiv ℝ e z w).2
  have hSubU : U ⊆ Icc (x-d) x := Icc_subset_Icc_left (by linarith)
  have hSubV : V ⊆ Icc x (x+d) := Icc_subset_Icc_right (by linarith)
  have hvU : HasDerivWithinAt Q v U x := hv.mono hSubU
  have hwV : HasDerivWithinAt Q w V x := hw.mono hSubV
  have hSnd : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (e z) := hasFDerivAt_snd
  have hEq : z = Q x := rfl
  have hDerivative := hSnd.comp z heD.hasFDerivAt
  have hl : HasDerivWithinAt q l U x := hDerivative.comp_hasDerivWithinAt_of_eq x hvU hEq
  have hm : HasDerivWithinAt q m V x := hDerivative.comp_hasDerivWithinAt_of_eq x hwV hEq
  let b (u : ℝ) := e.symm (r^2,u)
  have hTarget : (r^2,q x) ∈ e.target := by
    rw [show (r^2,q x) = e z from Prod.ext (hFirst x (hUV hxU)).symm rfl]
    exact e.map_source hze
  have hbD : DifferentiableAt ℝ b (q x) := ((heInv.contDiffAt (e.open_target.mem_nhds hTarget)).comp _
    ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 (fun u : ℝ ↦ (r^2,u))).contDiffAt)).differentiableAt (by decide)
  have hFactor : EqOn (b ∘ q) Q K := by
    intro t ht
    change e.symm (r^2,q t) = Q t
    rw [show (r^2,q t) = e (Q t) from Prod.ext (hFirst t ht).symm rfl,e.left_inv (hNear t ht).2]
  have hLeft : v = l • deriv b (q x) := by
    have h := (hbD.hasDerivAt.scomp_hasDerivWithinAt x hl).congr
      (fun t ht ↦ (hFactor (hUV ht)).symm) ((hFactor (hUV hxU)).symm)
    exact (hvU.derivWithin hKU).symm.trans (h.derivWithin hKU)
  have hRight : w = m • deriv b (q x) := by
    have h := (hbD.hasDerivAt.scomp_hasDerivWithinAt x hm).congr
      (fun t ht ↦ (hFactor (hVV ht)).symm) ((hFactor (hVV hxV)).symm)
    exact (hwV.derivWithin hKV).symm.trans (h.derivWithin hKV)
  have hl0 : l ≠ 0 := fun h ↦ hv0 (by simp [hLeft,h])
  have hm0 : m ≠ 0 := fun h ↦ hw0 (by simp [hRight,h])
  have hPositive : 0 < l/m := by
    rcases same_sign_of_injective_phase_oneSided_derivatives (by linarith : x-ε < x)
      (by linarith : x < x+ε) hqC hqInj hl hm hl0 hm0 with h | h
    · exact div_pos h.1 h.2
    · exact div_pos_of_neg_of_neg h.1 h.2
  have hScale : v = (l/m) • w := by
    rw [hLeft,hRight,smul_smul,div_mul_cancel₀ _ hm0]
  rw [hScale,map_smul,NormedSpace.normalize_smul_of_pos hPositive]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
