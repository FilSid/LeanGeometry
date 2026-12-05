module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith

/-! # Connected intersections from the ordinary real circle cover

A disconnected overlap of two connected open sets in a simply connected
normal space would support two choices of transition integer. A global
real lift of the resulting circle-valued function rules this out.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped Topology

private theorem eq_of_continuousOn_int_range
    {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {f : X → ℝ} (hf : ContinuousOn f U)
    (hInt : ∀ w ∈ U, ∃ n : ℤ, (n : ℝ) = f w)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  wlog hxy : f x ≤ f y generalizing x y with hSwap
  · exact (hSwap hy hx (le_of_not_ge hxy)).symm
  obtain ⟨a,ha⟩ := hInt x hx
  obtain ⟨b,hb⟩ := hInt y hy
  by_contra hn
  have hab : a < b := by exact_mod_cast (show (a : ℝ) < (b : ℝ) by
    rw [ha,hb]
    exact lt_of_le_of_ne hxy hn)
  have hab' : (a : ℝ)+1 ≤ (b : ℝ) := by exact_mod_cast (show a+1 ≤ b by omega)
  obtain ⟨z,hz,he⟩ := hU.intermediate_value hx hy hf (show (a : ℝ)+1/2 ∈ Icc (f x) (f y) from
    ⟨by linarith,by linarith⟩)
  obtain ⟨k,hk⟩ := hInt z hz
  have hSmall : (a : ℝ) < k := by linarith
  have hSmall' : a < k := by exact_mod_cast hSmall
  have hNext : (a : ℝ)+1 ≤ k := by exact_mod_cast (show a+1 ≤ k by omega)
  linarith

/-- Two connected open sets covering a simply connected, locally
path-connected normal space have preconnected overlap. -/
theorem isPreconnected_inter_of_open_cover_of_simplyConnected
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hCover : U ∪ V = univ)
    (hUC : IsPreconnected U) (hVC : IsPreconnected V) :
    IsPreconnected (U ∩ V) := by
  classical
  intro R S hR hS hSub hx hy
  by_contra hBad
  let A := U ∩ V ∩ R
  let B := U ∩ V ∩ S
  have hA : IsOpen A := (hU.inter hV).inter hR
  have hB : IsOpen B := (hU.inter hV).inter hS
  have hDis : Disjoint A B := disjoint_left.mpr fun z hz hz' ↦
    hBad ⟨z,hz.1,hz.2,hz'.2⟩
  have hAB : U ∩ V ⊆ A ∪ B :=
    fun z hz ↦ (hSub hz).elim (fun h ↦ Or.inl ⟨hz,h⟩) (fun h ↦ Or.inr ⟨hz,h⟩)
  have hOut (z : X) (hz : z ∈ frontier A) : z ∉ U ∩ V := by
    intro hUV
    rcases hAB hUV with hzA | hzB
    · exact hz.2 (hA.interior_eq.symm ▸ hzA)
    · obtain ⟨w,hwB,hwA⟩ := mem_closure_iff.mp hz.1 B hB hzB
      exact disjoint_left.mp hDis hwA hwB
  have hCompl : Disjoint Vᶜ Uᶜ := disjoint_left.mpr fun z hz hz' ↦ by
    have h : z ∈ U ∪ V := hCover.symm ▸ mem_univ z
    exact h.elim hz' hz
  obtain ⟨a,ha0,ha1,_⟩ := exists_continuous_zero_one_of_isClosed
    hV.isClosed_compl hU.isClosed_compl hCompl
  let u (z : X) := if z ∈ A then a z else 0
  let v (z : X) := if z ∈ A then a z - 1 else 0
  have hu : ContinuousOn u U :=
    ContinuousOn.if (fun z hz ↦ ha0 (fun hzV ↦ hOut z hz.2 ⟨hz.1,hzV⟩))
      a.continuous.continuousOn continuousOn_const
  have hv : ContinuousOn v V :=
    ContinuousOn.if (fun z hz ↦ sub_eq_zero.mpr (ha1 (fun hzU ↦ hOut z hz.2 ⟨hzU,hz.1⟩)))
      (a.continuous.sub continuous_const).continuousOn continuousOn_const
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  have hq : Continuous q := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.continuous
  have huv (z : X) : q (u z) = q (v z) := by
    by_cases hz : z ∈ A
    · simp only [u,v,ite_eq_left hz,q,AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
    · simp only [u,v,ite_eq_right hz]
  let F (z : X) := if z ∈ U then q (u z) else q (v z)
  have hFU : EqOn F (q ∘ u) U := fun z hz ↦ ite_eq_left hz
  have hFV : EqOn F (q ∘ v) V := by
    intro z _
    by_cases hz : z ∈ U
    · exact (ite_eq_left hz).trans (huv z)
    · exact ite_eq_right hz
  have hFC : Continuous F := by
    rw [← continuousOn_univ,← hCover]
    exact ((hq.comp_continuousOn hu).congr hFU).union_of_isOpen
      ((hq.comp_continuousOn hv).congr hFV) hU hV
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨g,⟨_,hG⟩,_⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨F,hFC⟩ x (u x) (hFU hx.1.1).symm
  have hRead : ∀ z, q (g z) = F z := fun z ↦ congrFun hG z
  have hInteger {T : Set X} {f : X → ℝ} (h : EqOn F (q ∘ f) T) (z : X) (hz : z ∈ T) :
      ∃ n : ℤ, (n : ℝ) = g z - f z := by
    have he : q (g z - f z) = 0 := by
      change ((g z - f z : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr ((hRead z).trans (h hz))
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
    exact ⟨n,by simpa only [zsmul_eq_mul,mul_one] using hn⟩
  have h1 := eq_of_continuousOn_int_range hUC (g.continuous.continuousOn.sub hu)
    (hInteger hFU) hx.1.1 hy.1.1
  have h2 := eq_of_continuousOn_int_range hVC (g.continuous.continuousOn.sub hv)
    (hInteger hFV) hx.1.2 hy.1.2
  have hxA : x ∈ A := hx
  have hyB : y ∈ B := hy
  have hyN : y ∉ A := fun h ↦ disjoint_left.mp hDis h hyB
  change g x - u x = g y - u y at h1
  change g x - v x = g y - v y at h2
  simp only [u, v, ite_eq_left hxA, ite_eq_right hyN] at h1 h2
  linarith

end LeanGeometry.Ilmanen1995
