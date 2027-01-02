module

public import LeanGeometry.Ilmanen1995.AnnularChartFibers
import all LeanGeometry.Ilmanen1995.AnnularChartFibers

/-! # Filled points correspond bijectively to the given radial annuli -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
    {θ : X → E} {q : E} {r : ℝ} {n : ℕ} {ψ : Fin n → 𝔻* → X}

private theorem exists_annulus_of_center (hproper : IsProperMap θ)
    (hfinite : (θ ⁻¹' {q}).Finite) (hr : 0 < r)
    (hcov : θ ⁻¹' (ball q r \ {q}) = ⋃ j, range (ψ j))
    {x : X} (hxq : θ x = q) (e : OpenPartialHomeomorph X ℂ) (hx : x ∈ e.source) :
    ∃ i, x ∈ closure (range (ψ i)) := by
  rw [← mem_iUnion, ← closure_iUnion_of_finite, ← hcov]
  rw [mem_closure_iff_nhds]
  intro W hW
  let K := θ ⁻¹' {q} \ {x}
  have hk : K.Finite := hfinite.subset sdiff_subset
  have hxt := e.map_source hx
  have hw : W ∩ Kᶜ ∩ θ ⁻¹' ball q r ∈ 𝓝 (e.symm (e x)) := by
    rw [e.left_inv hx]
    refine inter_mem (inter_mem hW (hk.isClosed.isOpen_compl.mem_nhds (by simp [K]))) ?_
    exact hproper.continuous.continuousAt.preimage_mem_nhds
      (by rw [hxq]; exact ball_mem_nhds _ hr)
  have hh : ∀ᶠ z in 𝓝[≠] e x,
      z ∈ e.target ∧ e.symm z ∈ W ∩ Kᶜ ∩ θ ⁻¹' ball q r ∧ z ≠ e x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (e.open_target.mem_nhds hxt),mem_nhdsWithin_of_mem_nhds
      ((e.symm.continuousAt hxt).preimage_mem_nhds hw)] with z hz ht hw'
    exact ⟨ht,hw',hz⟩
  obtain ⟨z,ht,⟨⟨hzW,hzK⟩,hzB⟩,hne⟩ := hh.exists
  refine ⟨e.symm z,hzW,hzB,fun h ↦ hzK ⟨h,?_⟩⟩
  intro hzx
  exact hne ((e.right_inv ht).symm.trans (congrArg e hzx))

/-- A radial annulus has at most one centre in the filled material fibre. -/
public theorem center_unique_of_annulus (hproper : IsProperMap θ)
    (hfinite : (θ ⁻¹' {q}).Finite) (hr : 0 < r) (i : Fin n)
    (he : Continuous (ψ i)) (hrad : ∀ z, ‖θ (ψ i z)-q‖ = r*‖(z:ℂ)‖)
    {x y : X} (hxq : θ x = q) (hcl : x ∈ closure (range (ψ i)))
    (hyq : θ y = q) (hcl' : y ∈ closure (range (ψ i))) : x = y := by
  by_contra hn
  obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation hn
  obtain ⟨s,hs,hstay⟩ := annulus_stays_in_nhds hproper hfinite hr i he hrad hxq hcl
    (hU.mem_nhds hx)
  have hb : θ ⁻¹' ball q s ∈ 𝓝 y := hproper.continuous.continuousAt.preimage_mem_nhds
    (by rw [hyq]; exact ball_mem_nhds _ hs)
  obtain ⟨_,⟨hzV,hzB⟩,z,rfl⟩ := mem_closure_iff_nhds.mp hcl' _
    (inter_mem (hV.mem_nhds hy) hb)
  exact disjoint_left.mp hd (hstay z hzB) hzV

/-- The annuli and the full fiber over the center have the same labels,
characterized by closure incidence. A chart is needed only over q. -/
public theorem exists_annular_center_equiv (hproper : IsProperMap θ)
    (hfinite : (θ ⁻¹' {q}).Finite) (hr : 0 < r)
    (he : ∀ j, IsOpenEmbedding (ψ j))
    (hrad : ∀ j z, ‖θ (ψ j z)-q‖ = r*‖(z:ℂ)‖)
    (hd : Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))))
    (hcov : θ ⁻¹' (ball q r \ {q}) = ⋃ j, range (ψ j))
    (hcharts : ∀ x, θ x = q → ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) :
    ∃ w : Fin n ≃ ↥(θ ⁻¹' {q}), ∀ i, (w i).val ∈ closure (range (ψ i)) := by
  choose x hxq hcl using fun i ↦ exists_center_of_radial_annulus hproper i hr hrad
  let w : Fin n → ↥(θ ⁻¹' {q}) := fun i ↦ ⟨x i,hxq i⟩
  have hi : Injective w := by
    intro i j hij
    have h : x i = x j := congrArg Subtype.val hij
    obtain ⟨e,hx⟩ := hcharts (x i) (hxq i)
    have hh (k : Fin n) (hk : x i ∈ closure (range (ψ k))) :=
      chart_inside_annulus hproper hfinite hr he hd hcov k (hxq i) hk e hx
    obtain ⟨R,hR,hi',hj'⟩ := ((show ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R from self_mem_nhdsWithin).and
      ((hh i (hcl i)).and (hh j (h.symm ▸ hcl j)))).exists
    by_contra hn
    let z := e (x i) + ((R/2 : ℝ) : ℂ)
    have hz : z ∈ ball (e (x i)) R \ {e (x i)} := by
      have hd' : dist z (e (x i)) = R/2 := by
        simp [z,dist_eq_norm,hR.le]
      exact ⟨hd'.trans_lt (half_lt_self hR),dist_pos.mp ((half_pos hR).trans_eq hd'.symm)⟩
    exact disjoint_left.mp (hd hn) (hi'.2 (mem_image_of_mem _ hz))
      (hj'.2 (mem_image_of_mem _ hz))
  have hs : Surjective w := by
    intro y
    obtain ⟨e,hy⟩ := hcharts y.val y.property
    obtain ⟨i,hyi⟩ := exists_annulus_of_center hproper hfinite hr hcov y.property e hy
    exact ⟨i,Subtype.ext (center_unique_of_annulus hproper hfinite hr i (he i).continuous
      (hrad i) (hxq i) (hcl i) y.property hyi)⟩
  exact ⟨Equiv.ofBijective w ⟨hi,hs⟩,hcl⟩

end LeanGeometry.Ilmanen1995
