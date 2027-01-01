module

public import LeanGeometry.Ilmanen1995.RegularCut
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith

/-! # A minimax lemma for radial functions on punctured surfaces

Only compactness of bands strictly inside the target interval is required.
At a first merger of two sublevel components the level can consist neither
entirely of regular points nor of regular points and isolated strict minima.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {a b : ℝ}

private theorem earlier_connection [LocallyPathConnectedSpace X] (hf : Continuous f)
    {x y : X} {t : ℝ} (h : y ∈ connectedComponentIn (f ⁻¹' Iio t) x) :
    ∃ s < t, y ∈ connectedComponentIn (f ⁻¹' Iio s) x := by
  let D := connectedComponentIn (f ⁻¹' Iio t) x
  have hD : IsOpen D := (isOpen_Iio.preimage hf).connectedComponentIn
  have hxc : x ∈ D := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y, h⟩)
  obtain ⟨p, hp⟩ := (hD.isConnected_iff_isPathConnected.mp
    ⟨⟨x, hxc⟩, isPreconnected_connectedComponentIn⟩).joinedIn x hxc y h
  obtain ⟨z, hz, hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := unitInterval))
    (hf.comp p.continuous).continuousOn
  have hzt : f (p z) < t := connectedComponentIn_subset _ _ (hp z)
  obtain ⟨s, hzs, hst⟩ := exists_between hzt
  have hr : range p ⊆ f ⁻¹' Iio s := by
    rintro _ ⟨w, rfl⟩
    exact (hmax (mem_univ w)).trans_lt hzs
  exact ⟨s, hst, (isPreconnected_range p.continuous).subset_connectedComponentIn
    p.source_mem_range hr p.target_mem_range⟩

private theorem no_crossing [NormalSpace X] (hf : Continuous f)
    (hc : ∀ c d : ℝ, a < c → d < b → IsCompact (f ⁻¹' Icc c d))
    {x y : X} {c : ℝ} (ha : a < c) (hb : c < b)
    {A : Set X} (hA : IsClosed A) (hx : x ∈ A) (hy : y ∉ A) (hfy : f y ≤ c)
    (hrel : ∀ z ∈ A, ∀ᶠ w in 𝓝 z, f w ≤ c → w ∈ A) :
    ∃ d > c, ∀ t < d, y ∉ connectedComponentIn (f ⁻¹' Iio t) x := by
  have hcl : IsClosed ((f ⁻¹' Iic c) \ A) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    by_cases h : z ∈ A
    · filter_upwards [hrel z h] with w hw
      exact fun hw' ↦ hw'.2 (hw hw'.1)
    · have hz' : c < f z := lt_of_not_ge fun hle ↦ hz ⟨hle, h⟩
      filter_upwards [hf.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hz')] with w hw
      exact fun hw' ↦ (show c < f w from hw).not_ge hw'.1
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hcl disjoint_sdiff_right
  have hsub (w : X) (hw : f w ≤ c) : w ∈ U ∪ V := by
    by_cases h : w ∈ A
    · exact Or.inl (hAU h)
    exact Or.inr (hBV ⟨hw, h⟩)
  obtain ⟨d, hcd, hdb⟩ := exists_between hb
  have hgap : ∃ e > c, f ⁻¹' Iio e ⊆ U ∪ V := by
    let K := (f ⁻¹' Icc c d) \ (U ∪ V)
    have hK : IsCompact K := (hc c d ha hdb).inter_right (hU.union hV).isClosed_compl
    by_cases hne : K.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
      refine ⟨f z, lt_of_not_ge fun h ↦ hz.2 (hsub z h), ?_⟩
      intro w hw
      by_contra hn
      have hgt : c < f w := lt_of_not_ge fun h ↦ hn (hsub w h)
      exact (show f w < f z from hw).not_ge (hmin ⟨⟨hgt.le, le_trans (le_of_lt hw) hz.1.2⟩, hn⟩)
    refine ⟨d, hcd, ?_⟩
    intro w hw
    by_contra hn
    exact hne ⟨w, ⟨le_of_not_ge fun h ↦ hn (hsub w h), le_of_lt hw⟩, hn⟩
  obtain ⟨e, he, hcover⟩ := hgap
  refine ⟨e, he, ?_⟩
  intro t ht h
  have hx' : x ∈ connectedComponentIn (f ⁻¹' Iio t) x :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y, h⟩)
  have hsub' : connectedComponentIn (f ⁻¹' Iio t) x ⊆ U ∪ V :=
    (connectedComponentIn_subset _ _).trans ((preimage_mono (Iio_subset_Iio ht.le)).trans hcover)
  rcases isPreconnected_connectedComponentIn.subset_or_subset hU hV hUV hsub' with hu | hv
  · exact disjoint_left.mp hUV (hu h) (hBV ⟨hfy, hy⟩)
  exact disjoint_left.mp hUV (hAU hx) (hv hx')

variable [ChartedSpace Plane X] [IsManifold IP ∞ X]

private theorem regular_below (hf : ContMDiff IP IR ∞ f)
    {x : X} (hx : mvfderiv IP f x ≠ 0) :
    ∃ W : Set X, W ⊆ f ⁻¹' Iio (f x) ∧ IsPreconnected W ∧
      ∀ᶠ y in 𝓝 x, (f y < f x → y ∈ W) ∧ (f y ≤ f x → y ∈ closure W) := by
  obtain ⟨e, he, _, _, _, hcoord⟩ := exists_manifold_regular_product_chart (by decide)
    isOpen_univ hf.contMDiffOn (mem_univ x) hx
  obtain ⟨r, hr, ht⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source he)
  let B := Metric.ball (e x) r
  let L := Iio (f x) ×ˢ (univ : Set ℝ)
  let S := B ∩ L
  have hS : S ⊆ e.target := inter_subset_left.trans ht
  refine ⟨e.symm '' S, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    change f (e.symm w) < f x
    rw [← hcoord _ (e.map_target (hS hw)), e.right_inv (hS hw)]
    exact hw.2.1
  · have hconv : Convex ℝ S :=
      (convex_ball _ _).inter ((convex_Iio _).prod convex_univ)
    exact hconv.isPreconnected.image _ (e.continuousOn_symm.mono hS)
  · filter_upwards [e.open_source.mem_nhds he, (e.continuousAt he).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))] with y hy hyB
    constructor
    · intro h
      exact ⟨e y, ⟨hyB, by rw [← hcoord y hy] at h; exact ⟨h, mem_univ _⟩⟩, e.left_inv hy⟩
    · intro h
      have hL : e y ∈ closure L := by
        unfold L
        rw [closure_prod_eq, closure_Iio, closure_univ]
        exact ⟨(hcoord y hy).trans_le h, mem_univ _⟩
      have hcl : e y ∈ closure S := Metric.isOpen_ball.inter_closure ⟨hyB, hL⟩
      have h' := (e.symm.continuousAt (e.map_source hy)).continuousWithinAt.mem_closure_image hcl
      rwa [e.left_inv hy] at h'


/-- In a connected surface with compact intermediate bands, if every
critical point is a strict local minimum, any critical point is the unique
global minimum. The lower endpoint may be a puncture. -/
public theorem strict_global_minimum_of_critical [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (hf : ContMDiff IP IR ∞ f) (hr : ∀ x, f x ∈ Ioo a b)
    (hc : ∀ c d : ℝ, a < c → d < b → IsCompact (f ⁻¹' Icc c d))
    (hmin : ∀ z, mvfderiv IP f z = 0 → ∀ᶠ w in 𝓝 z, f w ≤ f z → w = z)
    {x : X} (hx : mvfderiv IP f x = 0) : ∀ y, y ≠ x → f x < f y := by
  let _ := ChartedSpace.locallyCompactSpace Plane X
  let _ := ChartedSpace.locallyPathConnectedSpace Plane X
  intro y hne
  by_contra! hle
  let G := {t : ℝ | y ∈ connectedComponentIn (f ⁻¹' Iio t) x}
  have hb : b ∈ G := by
    have hh : f ⁻¹' Iio b = univ := eq_univ_of_forall fun z ↦ (hr z).2
    change y ∈ connectedComponentIn (f ⁻¹' Iio b) x
    rw [hh, isPreconnected_univ.connectedComponentIn (mem_univ x)]
    exact mem_univ _
  have hneG : G.Nonempty := ⟨b, hb⟩
  have hbd : BddBelow G := ⟨f x, fun t ht ↦
    le_of_lt (show f x < t from connectedComponentIn_nonempty_iff.mp ⟨y, ht⟩)⟩
  let c := sInf G
  have hlt (t : ℝ) (ht : t ∈ G) : c < t := by
    obtain ⟨s, hs, hsy⟩ := earlier_connection hf.continuous ht
    exact (csInf_le hbd (show s ∈ G from hsy)).trans_lt hs
  have hreach (d : ℝ) (hd : c < d) : ∃ t ∈ G, t < d := exists_lt_of_csInf_lt hneG hd
  have hxc : f x < c := by
    by_contra! h
    obtain ⟨d, hd, hd'⟩ := no_crossing hf.continuous hc (hr x).1 (hr x).2
      isClosed_singleton (mem_singleton x) (show y ∉ {x} from hne) hle (by
        rintro z (rfl : z = x)
        exact hmin _ hx)
    obtain ⟨t, ht, htd⟩ := hreach d (h.trans_lt hd)
    exact hd' t htd ht
  let D := f ⁻¹' Iio c
  let A := connectedComponentIn D x
  have hAx : x ∈ A := mem_connectedComponentIn hxc
  have hAD : A ⊆ D := connectedComponentIn_subset _ _
  have hAo : IsOpen A := (isOpen_Iio.preimage hf.continuous).connectedComponentIn
  have hAD' : closure A ∩ D ⊆ A := by
    have hp : IsPreconnected (closure A ∩ D) := isPreconnected_connectedComponentIn.subset_closure
      (subset_inter subset_closure hAD) inter_subset_left
    exact hp.subset_connectedComponentIn ⟨subset_closure hAx, hxc⟩ inter_subset_right
  have hyA : y ∉ closure A := by
    intro hy
    exact (lt_irrefl c) (hlt c (hAD' ⟨hy, hle.trans_lt hxc⟩))
  have hrel : ∀ z ∈ closure A, ∀ᶠ w in 𝓝 z, f w ≤ c → w ∈ closure A := by
    intro z hz
    by_cases hz' : f z < c
    · filter_upwards [hAo.mem_nhds (hAD' ⟨hz, hz'⟩)] with w hw _
      exact subset_closure hw
    have hzc : f z = c := by
      apply le_antisymm _ (le_of_not_gt hz')
      exact closure_minimal (hAD.trans (preimage_mono Iio_subset_Iic_self))
        (isClosed_Iic.preimage hf.continuous) hz
    have hreg : mvfderiv IP f z ≠ 0 := by
      intro h
      obtain ⟨w, hw, he⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually (hmin z h)).exists
      have hlt' : f w < f z := (show f w < c from hAD hw).trans_eq hzc.symm
      exact hlt'.ne (congrArg f (he hlt'.le))
    obtain ⟨W, hW, hp, hw⟩ := regular_below hf hreg
    rw [hzc] at hW hw
    obtain ⟨w, hwA, hwin, _⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually hw).exists
    have hWA : W ⊆ A := by
      unfold A
      rw [connectedComponentIn_eq hwA]
      exact hp.subset_connectedComponentIn (hwin (hAD hwA)) hW
    filter_upwards [hw] with v hv hvc
    exact closure_mono hWA (hv.2 hvc)
  obtain ⟨d, hd, hd'⟩ := no_crossing hf.continuous hc ((hr x).1.trans hxc) (hlt b hb)
    isClosed_closure (subset_closure hAx) hyA (hle.trans hxc.le) hrel
  obtain ⟨t, ht, htd⟩ := hreach d hd
  exact hd' t htd ht

end LeanGeometry.Ilmanen1995
