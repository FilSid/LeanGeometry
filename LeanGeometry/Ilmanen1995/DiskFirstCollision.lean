module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

/-! # First collision of a locally injective projection

On a compact set, distinct points with the same projection are bounded away
from the diagonal. At a pair of least maximum radius, simultaneously lifting
a short inward segment contradicts minimality.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

/-- A local inward lift preserving the unique radius minimum suffices for
global injectivity on a compact set. -/
public theorem injOn_of_inward_lifts {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} {g : X → Y} {r : X → ℝ} {z : X}
    (hK : IsCompact K) (hg : Continuous g) (hr : Continuous r)
    (hz : ∀ x ∈ K, x ≠ z → r z < r x)
    (hl : ∀ x ∈ K, ∃ S ∈ 𝓝 x, InjOn g S)
    (H : ℝ → Y → Y)
    (h : ∀ x ∈ K, ∀ W ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ y ∈ K ∩ W, g y = H t (g x) ∧ r y ≤ r x ∧ (x ≠ z → r y < r x)) :
    InjOn g K := by
  let S := {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ g p.1 = g p.2 ∧ p.1 ≠ p.2}
  have hc : IsCompact S := by
    refine (hK.prod hK).of_isClosed_subset ?_ (fun _ hp ↦ ⟨hp.1,hp.2.1⟩)
    rw [← closure_subset_iff_isClosed]
    intro p hp
    have hk : p ∈ K ×ˢ K := closure_minimal
      (show S ⊆ K ×ˢ K from fun _ hu ↦ ⟨hu.1,hu.2.1⟩) (hK.prod hK).isClosed hp
    have he : g p.1 = g p.2 := closure_minimal (show S ⊆ {q : X × X | g q.1 = g q.2} from fun _ hu ↦ hu.2.2.1)
      (isClosed_eq (hg.comp continuous_fst) (hg.comp continuous_snd)) hp
    refine ⟨hk.1, hk.2, he, ?_⟩
    intro heq
    obtain ⟨W,hw,hi⟩ := hl _ hk.1
    have hw' : W ∈ 𝓝 p.2 := heq ▸ hw
    obtain ⟨u,hu,hu'⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
      (show ∀ᶠ q in 𝓝 p, q ∈ W ×ˢ W from prod_mem_nhds hw hw')).exists
    exact hu.2.2.2 (hi hu'.1 hu'.2 hu.2.2.1)
  intro x hx y hy hxy
  by_contra hne
  let m (p : X × X) := max (r p.1) (r p.2)
  have hm : Continuous m := (hr.comp continuous_fst).max (hr.comp continuous_snd)
  obtain ⟨⟨u,v⟩, ⟨hu,hv,he,hne'⟩, hmin⟩ := hc.exists_isMinOn
    ⟨(x,y), hx, hy, hxy, hne⟩ hm.continuousOn
  change g u = g v at he
  change u ≠ v at hne'
  obtain ⟨U,V,hU,hV,huU,hvV,hdis⟩ := t2_separation hne'
  obtain ⟨t, ⟨u',hu',he₁,h₁,h₁'⟩, ⟨v',hv',he₂,h₂,h₂'⟩⟩ :=
    ((h u hu _ (hU.mem_nhds huU)).and (h v hv _ (hV.mem_nhds hvV))).exists
  have hs : (u',v') ∈ S := ⟨hu'.1, hv'.1, by rw [he₁, he, he₂],
    fun (he' : u' = v') ↦ disjoint_left.mp hdis hu'.2 (he'.symm ▸ hv'.2)⟩
  refine (hmin hs).not_gt (max_lt ?_ ?_)
  · by_cases huz : u = z
    · exact lt_of_lt_of_le (h₁.trans_lt (huz.symm ▸ hz v hv (by exact fun hvz ↦ hne' (huz.trans hvz.symm))))
        (le_max_right _ _)
    exact (h₁' huz).trans_le (le_max_left _ _)
  · by_cases hvz : v = z
    · exact lt_of_lt_of_le (h₂.trans_lt (hvz.symm ▸ hz u hu (fun huz ↦ hne' (huz.trans hvz.symm))))
        (le_max_left _ _)
    exact (h₂' hvz).trans_le (le_max_right _ _)

end LeanGeometry.Ilmanen1995
