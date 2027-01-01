module

public import LeanGeometry.Ilmanen1995.AnnularEndDecomposition
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Matching an entire radial end with a centered complex chart

An annulus approaches a point by properness. Connected smaller annuli
then stay in every prescribed neighborhood of that point. Conversely
the punctured chart cannot meet more than one annular component.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {θ : X → E} {Q : Set E} {q : E} {r : ℝ} {n : ℕ} {ψ : Fin n → 𝔻* → X}

/-- Discreteness handles the exceptional fibers of a proper parametrization. -/
public theorem finite_fibers_of_proper_of_discrete (hproper : IsProperMap θ)
    (hd : IsDiscrete (θ ⁻¹' Q))
    (hreg : ∀ y ∈ range θ \ Q, (θ ⁻¹' {y}).Finite) :
    ∀ y, (θ ⁻¹' {y}).Finite := by
  intro y
  by_cases h : y ∈ Q
  · exact (hproper.isCompact_preimage isCompact_singleton).finite
      (hd.mono (preimage_mono (singleton_subset_iff.mpr h)))
  by_cases hy : y ∈ range θ
  · exact hreg y ⟨hy,h⟩
  exact (show θ ⁻¹' {y} = ∅ from eq_empty_of_forall_notMem
    fun x hx ↦ hy ⟨x,hx⟩).symm ▸ finite_empty

/-- Every radial annulus has an accumulation point over its center. -/
public theorem exists_center_of_radial_annulus (hproper : IsProperMap θ)
    (i : Fin n) (hr : 0 < r) (hrad : ∀ j z, ‖θ (ψ j z)-q‖ = r*‖(z:ℂ)‖) :
    ∃ x, θ x = q ∧ x ∈ closure (range (ψ i)) := by
  have hq : q ∈ θ '' closure (range (ψ i)) := by
    apply closure_minimal (image_mono (f := θ) (subset_closure (s := range (ψ i))))
      (hproper.isClosedMap _ isClosed_closure)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min zero_lt_one (div_pos hε hr))
    have hn : ‖(b : ℂ)‖ = b := by simp [abs_of_pos hb]
    let z : 𝔻* := ⟨b,by
      refine ⟨mem_ball_zero_iff.mpr (hn.trans_lt (lt_min_iff.mp hb').1),?_⟩
      exact norm_pos_iff.mp (hn.symm ▸ hb : 0 < ‖(b:ℂ)‖)⟩
    refine ⟨θ (ψ i z),⟨_,mem_range_self z,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm,hrad,show ‖(z:ℂ)‖ = b from hn,mul_comm]
    exact (lt_div_iff₀ hr).mp (lt_min_iff.mp hb').2
  obtain ⟨x,hx,he⟩ := hq
  exact ⟨x,he,hx⟩

private theorem preconnected_smaller_annulus {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    IsPreconnected {z : 𝔻* | ‖(z:ℂ)‖ < b} := by
  let S := ball (0:ℂ) b \ {0}
  let : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_puncturedBall_complex hb)
  let f : S → 𝔻* := fun z ↦ ⟨z.val,ball_subset_ball hb' z.property.1,z.property.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have he : {z : 𝔻* | ‖(z:ℂ)‖ < b} = range f := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨z.val,mem_ball_zero_iff.mpr hz,z.property.2⟩,rfl⟩
    · rintro ⟨w,rfl⟩
      exact mem_ball_zero_iff.mp w.property.1
  rw [he]
  exact isPreconnected_range hf

variable [T2Space X]

private theorem annulus_stays_in_nhds (hproper : IsProperMap θ)
    (hfinite : (θ ⁻¹' {q}).Finite)
    (hr : 0 < r) (i : Fin n) (he : Continuous (ψ i))
    (hrad : ∀ z, ‖θ (ψ i z)-q‖ = r*‖(z:ℂ)‖)
    {x : X} (hxq : θ x = q) (hcl : x ∈ closure (range (ψ i)))
    {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ s > 0, ∀ z, θ (ψ i z) ∈ ball q s → ψ i z ∈ W := by
  let K := (θ ⁻¹' {q}) \ {x}
  have hK : K.Finite := hfinite.subset sdiff_subset
  obtain ⟨A,B,hA,hB,hxA,hKB,hd⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed (isCompact_singleton (x := x))
      hK.isCompact hK.isClosed (by simp [K])
  let V := A ∩ interior W
  have hV : IsOpen V := hA.inter isOpen_interior
  have hxV : x ∈ V := ⟨hxA (mem_singleton _),mem_interior_iff_mem_nhds.mpr hW⟩
  have hq : q ∈ (θ '' (V ∪ B)ᶜ)ᶜ := by
    rintro ⟨z,hz,hzq⟩
    by_cases hzx : z = x
    · exact hz (Or.inl (hzx.symm ▸ hxV))
    exact hz (Or.inr (hKB ⟨hzq,hzx⟩))
  obtain ⟨d,hd0,hd'⟩ := Metric.mem_nhds_iff.mp
    ((hproper.isClosedMap _ (hV.union hB).isClosed_compl).isOpen_compl.mem_nhds hq)
  let s := min d r
  have hs : 0 < s := lt_min hd0 hr
  let P := {z : 𝔻* | ‖(z:ℂ)‖ < s/r}
  have hP : IsPreconnected P :=
    preconnected_smaller_annulus (div_pos hs hr) ((div_le_one hr).mpr (min_le_right _ _))
  have hmem (z : 𝔻*) : z ∈ P ↔ θ (ψ i z) ∈ ball q s := by
    rw [mem_ball,dist_eq_norm,hrad,mul_comm,← lt_div_iff₀ hr]
    rfl
  have hc : ψ i '' P ⊆ V ∪ B := by
    rintro _ ⟨z,hz,rfl⟩
    by_contra hn
    exact hd' (ball_subset_ball (min_le_left d r) ((hmem z).mp hz)) ⟨_,hn,rfl⟩
  have hdis : Disjoint V B := hd.mono_left inter_subset_left
  have hcase := isPreconnected_iff_subset_of_disjoint.mp (hP.image _ he.continuousOn)
    V B hV hB hc (by rw [hdis.inter_eq,inter_empty])
  have hsmall : ψ i '' P ⊆ V := by
    refine hcase.resolve_right fun h ↦ ?_
    obtain ⟨_,⟨hzV,hzθ⟩,z,rfl⟩ := mem_closure_iff_nhds.mp hcl _
      (inter_mem (hV.mem_nhds hxV) (hproper.continuous.continuousAt.preimage_mem_nhds
        (ball_mem_nhds (θ x) hs)))
    rw [hxq] at hzθ
    exact disjoint_left.mp hdis hzV (h ⟨z,(hmem z).mpr hzθ,rfl⟩)
  exact ⟨s,hs,fun z hz ↦ interior_subset (hsmall ⟨z,(hmem z).mpr hz,rfl⟩).2⟩

private theorem chart_inside_annulus (hproper : IsProperMap θ)
    (hfinite : (θ ⁻¹' {q}).Finite) (hr : 0 < r)
    (he : ∀ j, IsOpenEmbedding (ψ j))
    (hd : Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))))
    (hcov : θ ⁻¹' (ball q r \ {q}) = ⋃ j, range (ψ j))
    (i : Fin n) {x : X} (hxq : θ x = q) (hcl : x ∈ closure (range (ψ i)))
    (e : OpenPartialHomeomorph X ℂ) (hx : x ∈ e.source) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ball (e x) R ⊆ e.target ∧
      e.symm '' (ball (e x) R \ {e x}) ⊆ range (ψ i) := by
  let K := θ ⁻¹' {q} \ {x}
  have hk : K.Finite := hfinite.subset sdiff_subset
  have hxt := e.map_source hx
  have hnear : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ Kᶜ ∧ θ (e.symm z) ∈ ball q r := by
    have hw : e.symm (e x) ∈ Kᶜ ∩ θ ⁻¹' ball q r := by
      rw [e.left_inv hx]
      exact ⟨by simp [K],by simp [hxq,hr]⟩
    exact inter_mem (e.open_target.mem_nhds hxt)
      ((e.symm.continuousAt hxt).preimage_mem_nhds
        ((hk.isClosed.isOpen_compl.inter (isOpen_ball.preimage hproper.continuous)).mem_nhds hw))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  filter_upwards [Ioo_mem_nhdsGT hδ] with R hR
  let P := ball (e x) R \ {e x}
  have hbt : ball (e x) R ⊆ e.target :=
    fun z hz ↦ (hball z (ball_subset_ball hR.2.le hz)).1
  refine ⟨hbt,?_⟩
  have hP : IsPreconnected (e.symm '' P) :=
    (isPreconnected_puncturedBall_complex hR.1).image _ (e.continuousOn_invFun.mono
      (sdiff_subset.trans hbt))
  let V := ⋃ j : Fin n, ⋃ (_ : j ≠ i), range (ψ j)
  have hV : IsOpen V := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (he j).isOpen_range
  have hdV : Disjoint (range (ψ i)) V := by
    refine disjoint_left.mpr fun z hz h ↦ ?_
    obtain ⟨j,hj,hz'⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (hd hj) hz' hz
  have hsub : e.symm '' P ⊆ range (ψ i) ∪ V := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨ht,hn,hb⟩ := hball z (ball_subset_ball hR.2.le hz.1)
    have hm : e.symm z ∈ θ ⁻¹' (ball q r \ {q}) := by
      refine ⟨hb,fun hq ↦ hn ⟨hq,?_⟩⟩
      intro h
      exact hz.2 ((e.right_inv ht).symm.trans (congrArg e h))
    rw [hcov] at hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    exact Or.inr (mem_iUnion₂.mpr ⟨j,h,hj⟩)
  have hcases := isPreconnected_iff_subset_of_disjoint.mp hP _ _
    (he i).isOpen_range hV hsub (by rw [hdV.inter_eq,inter_empty])
  refine hcases.resolve_right fun h ↦ ?_
  have hnh : e.symm '' ball (e x) R ∈ 𝓝 x :=
    (e.symm.isOpen_image_of_subset_source isOpen_ball hbt).mem_nhds
      ⟨e x,mem_ball_self hR.1,e.left_inv hx⟩
  obtain ⟨w,⟨z,hz,hw⟩,hw'⟩ := mem_closure_iff_nhds.mp hcl _ hnh
  have hwq : θ w ≠ q := by
    have hi : w ∈ θ ⁻¹' (ball q r \ {q}) := hcov.symm ▸ mem_iUnion.mpr ⟨i,hw'⟩
    exact hi.2
  have hne : z ≠ e x := by
    intro hzx
    exact hwq (by rw [← hw,hzx,e.left_inv hx,hxq])
  exact disjoint_left.mp hdV hw' (h ⟨z,⟨hz,hne⟩,hw⟩)

/-- On a sufficiently small centered disk and then a sufficiently small
ambient ball, every noncentral fiber agrees exactly with the full fiber
of the radial annulus. The ambient radius may depend on the disk. -/
public theorem annular_chart_fibers (hproper : IsProperMap θ)
    (hfinite : ∀ y, (θ ⁻¹' {y}).Finite) (hr : 0 < r)
    (he : ∀ j, IsOpenEmbedding (ψ j))
    (hrad : ∀ j z, ‖θ (ψ j z)-q‖ = r*‖(z:ℂ)‖)
    (hd : Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))))
    (hcov : θ ⁻¹' (ball q r \ {q}) = ⋃ j, range (ψ j))
    (i : Fin n) {x : X} (hxq : θ x = q) (hcl : x ∈ closure (range (ψ i)))
    (e : OpenPartialHomeomorph X ℂ) (hx : x ∈ e.source) :
    let G := fun z : ℂ ↦ θ (e.symm (z + e x)) - θ x
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ ball q s \ {q},
      Nat.card ↥((θ ∘ ψ i) ⁻¹' {y}) = Nat.card ↥(ball (0:ℂ) R ∩ G ⁻¹' {y-q}) ∧
        (ball (0:ℂ) R ∩ G ⁻¹' {y-q}).Finite := by
  intro G
  filter_upwards [self_mem_nhdsWithin,
    chart_inside_annulus hproper (hfinite q) hr he hd hcov i hxq hcl e hx] with R hR hchart
  let W := e.source ∩ e ⁻¹' ball (e x) R
  have hW : W ∈ 𝓝 x := inter_mem (e.open_source.mem_nhds hx)
    ((e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds (e x) hR))
  obtain ⟨d,hd0,hstay⟩ := annulus_stays_in_nhds hproper (hfinite q) hr i
    (he i).continuous (hrad i) hxq hcl hW
  filter_upwards [Ioo_mem_nhdsGT hd0] with s hs
  intro y hy
  let A := (θ ∘ ψ i) ⁻¹' {y}
  let B := ball (0:ℂ) R ∩ G ⁻¹' {y-q}
  let f (z : 𝔻*) := e (ψ i z) - e x
  have hsrc (z : 𝔻*) (hz : z ∈ A) : ψ i z ∈ W := by
    apply hstay
    rw [show θ (ψ i z) = y from hz]
    exact ball_subset_ball hs.2.le hy.1
  have hbij : BijOn f A B := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨hzs,hzb⟩ := hsrc z hz
      refine ⟨mem_ball_zero_iff.mpr (by rwa [show f z = _ from rfl, ← dist_eq_norm]),?_⟩
      change G (f z) = y-q
      simp only [G,f,sub_add_cancel,e.left_inv hzs,hxq,show θ (ψ i z) = y from hz]
    · intro z hz w hw h
      exact (he i).injective (e.injOn (hsrc z hz).1 (hsrc w hw).1 (sub_left_inj.mp h))
    · intro z hz
      have hb : z + e x ∈ ball (e x) R := by simpa [mem_ball] using hz.1
      have hval : θ (e.symm (z+e x)) = y := by
        have h : G z = y-q := hz.2
        simpa [G,hxq] using h
      have hn : z + e x ≠ e x := by
        intro h
        rw [h,e.left_inv hx,hxq] at hval
        exact hy.2 hval.symm
      obtain ⟨w,hw⟩ := hchart.2 (mem_image_of_mem _ (show z+e x ∈ ball (e x) R \ {e x}
        from ⟨hb,hn⟩))
      exact ⟨w,show θ (ψ i w) = y by rw [hw,hval],
        by simp only [f,hw,e.right_inv (hchart.1 hb),add_sub_cancel_right]⟩
  have hfin : A.Finite := (hfinite y).of_injOn
    (f := ψ i) (fun _ hz ↦ hz) (he i).injective.injOn
  refine ⟨Nat.card_congr (hbij.equiv f),?_⟩
  change B.Finite
  rw [← hbij.image_eq]
  exact hfin.image f

end LeanGeometry.Ilmanen1995
