module

public import LeanGeometry.Ilmanen1995.PlanarCrosscutIteration
import Mathlib.Analysis.Convex.Topology

/-! # Actual contact of sequential straight material cuts -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped Topology

/-- A new crosscut meets an older closed slit only at a new endpoint,
and both new endpoints cannot lie on the same old slit. -/
public theorem ProperPlanarCrosscutChain.earlier_contact_subsingleton
    {U : Set ℂ} {before after : List (ℂ × ℂ)} {p q : ℂ}
    (h : ProperPlanarCrosscutChain U (before ++ (p,q) :: after))
    (e : ℂ × ℂ) (he : e ∈ before) :
    segment ℝ p q ∩ segment ℝ e.1 e.2 ⊆ ({p,q} : Set ℂ) ∧
      (segment ℝ p q ∩ segment ℝ e.1 e.2).Subsingleton := by
  let V := planarCrosscutDomain U before
  have hOld : segment ℝ e.1 e.2 ⊆ Vᶜ := by
    intro x hx hz
    exact disjoint_left.mp ((planarCrosscutDomain_subset_avoiding U before).2 e he) hz hx
  have hCut : ProperPlanarCrosscut V p q := h.at_step
  have hSub : segment ℝ p q ∩ segment ℝ e.1 e.2 ⊆ ({p,q} : Set ℂ) := fun x hx ↦
    hCut.meets_complement ▸ ⟨hx.1,hOld hx.2⟩
  have hNo : ¬ (p ∈ segment ℝ e.1 e.2 ∧ q ∈ segment ℝ e.1 e.2) := by
    rintro ⟨hp,hq⟩
    exact hCut.different_components
      ((convex_segment (𝕜 := ℝ) e.1 e.2).isPreconnected.subset_connectedComponentIn hp hOld hq)
  refine ⟨hSub,?_⟩
  intro x hx y hy
  rcases (show x = p ∨ x = q from hSub hx) with hxp | hxq <;>
    rcases (show y = p ∨ y = q from hSub hy) with hyp | hyq
  · exact hxp.trans hyp.symm
  · exact (hNo ⟨hxp ▸ hx.2,hyq ▸ hy.2⟩).elim
  · exact (hNo ⟨hyp ▸ hy.2,hxq ▸ hx.2⟩).elim
  · exact hxq.trans hyq.symm

private theorem nonparallel_at_open_old_contact {p q u v : ℂ}
    (h : Disjoint (openSegment ℝ p q) (segment ℝ u v))
    (hp : p ∈ openSegment ℝ u v) (r : ℝ) : q-p ≠ r • (v-u) := by
  intro hr
  obtain ⟨s,hs,he⟩ := (openSegment_eq_image_lineMap ℝ u v).subset hp
  have hf : Continuous (fun t : ℝ ↦ s+t*r) := continuous_const.add (continuous_id.mul continuous_const)
  have h0 : s+(0 : ℝ)*r ∈ Ioo (0 : ℝ) 1 := by simpa only [zero_mul,add_zero] using hs
  have hN : ∀ᶠ t : ℝ in nhds 0, s+t*r ∈ Ioo (0 : ℝ) 1 :=
    hf.continuousAt.eventually (isOpen_Ioo.mem_nhds h0)
  have hP : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioo 0 1), t ∈ Ioo (0 : ℝ) 1 :=
    self_mem_nhdsWithin
  have hN' := hN.filter_mono (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Ioo 0 1) ≤ nhds 0)
  have hNe : NeBot (nhdsWithin (0 : ℝ) (Ioo 0 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).symm ▸
      left_mem_Icc.mpr zero_le_one)
  obtain ⟨t,ht,htt⟩ := (hP.and hN').exists
  have hEq : lineMap p q t = lineMap u v (s+t*r) := by
    have hp' : s • (v-u) + u = p := he
    change t • (q-p) + p = (s+t*r) • (v-u) + u
    rw [hr,← hp',add_smul,mul_smul]
    abel
  exact disjoint_left.mp h (lineMap_mem_openSegment ℝ p q ht)
    (hEq.symm ▸ lineMap_mem_segment ℝ u v (Ioo_subset_Icc_self htt))

/-- At an interior contact with an earlier straight slit, the new
straight slit cannot be parallel to the older one. This uses the
actual avoidance of the old segment. -/
public theorem ProperPlanarCrosscutChain.nonparallel_of_earlier_open_contact
    {U : Set ℂ} {before after : List (ℂ × ℂ)} {p q : ℂ}
    (h : ProperPlanarCrosscutChain U (before ++ (p,q) :: after))
    (e : ℂ × ℂ) (he : e ∈ before)
    {x : ℂ} (hx : x ∈ segment ℝ p q ∩ openSegment ℝ e.1 e.2) (r : ℝ) :
    q-p ≠ r • (e.2-e.1) := by
  have hAvoid := (h.openSegment_avoids_earlier).2 e he
  have hEndpoint := (h.earlier_contact_subsingleton e he).1
    (show x ∈ segment ℝ p q ∩ segment ℝ e.1 e.2 from ⟨hx.1,openSegment_subset_segment ℝ _ _ hx.2⟩)
  rcases (show x = p ∨ x = q from hEndpoint) with hxp | hxq
  · subst x
    exact nonparallel_at_open_old_contact hAvoid hx.2 r
  · subst x
    have hA : Disjoint (openSegment ℝ q p) (segment ℝ e.1 e.2) := (openSegment_symm ℝ p q) ▸ hAvoid
    intro hr
    apply nonparallel_at_open_old_contact hA hx.2 (-r)
    rw [neg_smul,← hr,neg_sub]

end LeanGeometry.Ilmanen1995
