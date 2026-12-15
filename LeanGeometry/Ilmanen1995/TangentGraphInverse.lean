module

public import LeanGeometry.Ilmanen1995.SmoothGraphLocus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Reparametrization over the actual tangent plane -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {A : Set E} {x : E} {L : Submodule ℝ E}
    {U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E} {z : Plane}

namespace TangentGraph

private theorem regular_inverse (hG : ContDiffOn ℝ ∞ G V) (ho : IsOpen V)
    (hz : z ∈ V) (hl : L = LinearMap.range (fderiv ℝ G z).toLinearMap)
    (hi : Injective (fderiv ℝ G z)) (hx : G z = x) :
    ∃ e : OpenPartialHomeomorph Plane L,
      (∀ a, e a = L.orthogonalProjectionOnto (G a - x)) ∧ z ∈ e.source ∧
      e z = 0 ∧ ∀ᶠ w in 𝓝 (0:L), e.symm w ∈ V ∧ w ∈ e.target ∧
        ContDiffAt ℝ ∞ e.symm w := by
  subst L
  let D := fderiv ℝ G z
  let T := LinearMap.range D.toLinearMap
  let k (a : Plane) := T.orthogonalProjectionOnto (G a - x)
  let B : Plane ≃L[ℝ] T := (LinearEquiv.ofInjective D.toLinearMap hi).toContinuousLinearEquiv
  have hD : T.orthogonalProjectionOnto.comp D = B.toContinuousLinearMap := by
    exact ContinuousLinearMap.ext fun y ↦ T.orthogonalProjectionOnto_mem_subspace_eq_self (B y)
  have hc : ContDiffOn ℝ ∞ k V :=
    T.orthogonalProjectionOnto.contDiff.comp_contDiffOn (hG.sub contDiffOn_const)
  have hn := ho.mem_nhds hz
  have hd : HasFDerivAt k B.toContinuousLinearMap z := by
    rw [← hD]
    exact T.orthogonalProjectionOnto.hasFDerivAt.comp z
      (((hG.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.sub_const x)
  let e := (hc.contDiffAt hn).toOpenPartialHomeomorph k hd (by simp)
  have he : z ∈ e.source :=
    (hc.contDiffAt hn).mem_toOpenPartialHomeomorph_source hd (by simp)
  have hz' : e z = 0 := by change k z = 0; simp [k,hx]
  have h0 : (0 : T) ∈ e.target := hz' ▸ e.map_source he
  have h0' : e.symm 0 = z := by rw [← hz',e.left_inv he]
  have ht : ContinuousAt e.symm 0 := e.symm.continuousAt h0
  have ht' : Tendsto e.symm (𝓝 0) (𝓝 z) := h0' ▸ ht
  have hj : (fderiv ℝ k z).IsInvertible := ⟨B,hd.fderiv.symm⟩
  have hq := ((hc.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt hn).eventually
    hj.eventually_nhds
  refine ⟨e,fun _ ↦ rfl,he,hz',?_⟩
  filter_upwards [ht'.eventually hq,ht'.eventually (ho.eventually_mem hz),
    e.open_target.mem_nhds h0] with w hw hv hy
  obtain ⟨A,hA⟩ := hw
  have hk := hc.contDiffAt (ho.mem_nhds hv)
  have ha : HasFDerivAt k A.toContinuousLinearMap (e.symm w) := by
    rw [hA]
    exact (hk.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hv,hy,e.contDiffAt_symm hy ha hk⟩

private theorem inverse_height (h : IsProjectedSurfaceChart A U p V G)
    (hc : ContDiffOn ℝ ∞ G V) (hx : x ∈ A ∩ U)
    (hl : L = LinearMap.range (fderiv ℝ G (p x)).toLinearMap) :
    ∃ H : L → E, H 0 = 0 ∧ fderiv ℝ H 0 = 0 ∧
      (∀ᶠ a in 𝓝 (0:L), H a ∈ Lᗮ ∧ ContDiffAt ℝ ∞ H a ∧ x + (a:E) + H a ∈ A ∩ U) ∧
      ∀ᶠ y in 𝓝 x, y ∈ A →
        let a := L.orthogonalProjectionOnto (y-x)
        x + (a:E) + H a = y := by
  obtain ⟨hv,hg⟩ := h.regular.1 x hx
  obtain ⟨e,he,hz,h0,hd⟩ :=
    regular_inverse hc h.2.1 hv hl (h.regular.2.2 _ hv).2.2.1 hg
  have hi : e.symm 0 = p x := by rw [← h0,e.left_inv hz]
  let F := G ∘ e.symm
  let H (a : L) := F a - (x + (a:E))
  have heq (a : L) : x + (a:E) + H a = F a := add_sub_cancel _ _
  have hF : F 0 = x := by simp [F,hi,hg]
  have hs : ∀ᶠ a in 𝓝 (0:L), L.orthogonalProjectionOnto (F a - x) = a := by
    filter_upwards [hd] with a ha
    exact (he (e.symm a)).symm.trans (e.right_inv ha.2.1)
  refine ⟨H,by simp [H,hF],?_,?_,?_⟩
  · have hf := ((hc.contDiffAt (h.2.1.mem_nhds hv)).differentiableAt (by simp))
    have hh : HasFDerivAt F ((fderiv ℝ G (p x)).comp (fderiv ℝ e.symm 0)) 0 := by
      have hh' : HasFDerivAt G (fderiv ℝ G (p x)) (e.symm 0) := by rw [hi]; exact hf.hasFDerivAt
      exact hh'.comp 0 (hd.self_of_nhds.2.2.differentiableAt (by simp)).hasFDerivAt
    have hj := (L.orthogonalProjectionOnto.hasFDerivAt.comp (0:L)
      (hh.sub_const x)).unique ((hasFDerivAt_id (𝕜 := ℝ) (0:L)).congr_of_eventuallyEq hs)
    have hk : (fderiv ℝ G (p x)).comp (fderiv ℝ e.symm 0) = L.subtypeL := by
      apply ContinuousLinearMap.ext
      intro a
      have hm : fderiv ℝ G (p x) (fderiv ℝ e.symm 0 a) ∈ L := by
        exact hl.ge ⟨_,rfl⟩
      let w : L := ⟨_,hm⟩
      have ha : L.orthogonalProjectionOnto w = a := DFunLike.congr_fun hj a
      rw [L.orthogonalProjectionOnto_mem_subspace_eq_self] at ha
      exact congrArg Subtype.val ha
    have ha := hh.sub (L.subtypeL.hasFDerivAt.const_add x)
    exact ha.fderiv.trans (sub_eq_zero.mpr hk)
  · filter_upwards [hd,hs] with a ha hsa
    rw [heq]
    refine ⟨?_,?_,(h.regular.2.2 _ ha.1).1⟩
    · rw [← L.orthogonalProjectionOnto_eq_zero_iff]
      rw [map_sub] at hsa
      simp only [H,map_sub,map_add,L.orthogonalProjectionOnto_mem_subspace_eq_self]
      exact sub_eq_zero.mpr ((sub_eq_iff_eq_add.mp hsa).trans (add_comm _ _))
    · exact ((hc.contDiffAt (h.2.1.mem_nhds ha.1)).comp a ha.2.2).sub
        (contDiffAt_const.add L.subtypeL.contDiff.contDiffAt)
  · filter_upwards [h.1.mem_nhds hx.2,p.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hz)] with y hy hy'
    intro hya
    have hgy := (h.regular.1 y ⟨hya,hy⟩).2
    have hpe : L.orthogonalProjectionOnto (y-x) = e (p y) := by rw [he,hgy]
    dsimp only
    rw [heq,hpe]
    exact (congrArg G (e.left_inv hy')).trans hgy

end TangentGraph

end LeanGeometry.Ilmanen1995
