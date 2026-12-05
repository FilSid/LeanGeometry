module

public import LeanGeometry.Ilmanen1995.MaterialSideLiftContinuity
public import LeanGeometry.Ilmanen1995.MaterialCutOpenFiniteGluing
import Mathlib.Analysis.Convex.Topology

/-! # Lift one actual convex coordinate shore -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

namespace MaterialBankGerm

variable {M : Type*} [TopologicalSpace M] {A : Set M} {x : M}

/-- A shore proven by a germ remains the selected shore after replacing
it by an eventually larger material subset. -/
public theorem isOn_of_eventually_subset {g : MaterialBankGerm A x} {s t : Set M}
    (hs : g.IsOn s) (hst : ∀ᶠ z in 𝓝 x, z ∈ s → z ∈ t) : g.IsOn t := by
  induction g using Quotient.inductionOn with
  | _ r =>
    have hSR : ∀ᶠ z in 𝓝 x, z ∈ r.val → z ∈ s := hs
    show ∀ᶠ z in 𝓝 x, z ∈ r.val → z ∈ t
    filter_upwards [hSR,hst] with z hz ht h
    exact ht (hz h)

/-- At a point of the actual closure of a bank, the bank selects a unique
germ when it remains connected on arbitrarily small neighborhoods there.
The proof uses actual intersecting open shores near the point. -/
public theorem existsUnique_isOn_of_connected_restrictions {y : M} {J : Type*}
    {ι : Type} (B : MaterialFaceLocalBanks A y J) (j : J)
    (C : MaterialCenteredBankFamily A x ι) (hxW : x ∈ B.window)
    (hxBank : x ∈ closure (B.bank j))
    (hSmall : ∀ W : Set M, IsOpen W → x ∈ W →
      ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsConnected (V ∩ B.bank j)) :
    ∃! g : MaterialBankGerm A x, g.IsOn (B.bank j) := by
  obtain ⟨V,hV,hxV,hVW,hConn⟩ := hSmall C.banks.window C.banks.isOpen_window C.banks.mem_window
  have hBA : B.bank j ⊆ A := (subset_iUnion B.bank j).trans (B.union_bank.symm ▸ inter_subset_right)
  have hSub : V ∩ B.bank j ⊆ C.banks.window ∩ A := inter_subset_inter hVW hBA
  obtain ⟨z,hz⟩ := hConn.nonempty
  obtain ⟨i,hi⟩ := mem_iUnion.mp (C.banks.union_bank.symm ▸ hSub hz)
  have hTo := hConn.isPreconnected.subset_connectedComponentIn hz hSub
  rw [C.banks.connectedComponentIn_window_eq_bank i hi] at hTo
  have hE : ∀ᶠ w in 𝓝 x, w ∈ B.bank j → w ∈ C.banks.bank i :=
    (show ∀ᶠ w in 𝓝 x, w ∈ V from hV.mem_nhds hxV).mono fun _ hw h ↦ hTo ⟨hw,h⟩
  let c := ofBank C i
  obtain ⟨k,hk,_⟩ := c.existsUnique_isOn_bank B hxW
  have hInc := (isOn_ofBank_iff C i).mp hk
  obtain ⟨w,hw,hwE,hwInc⟩ :=
    ((mem_closure_iff_frequently.mp hxBank).and_eventually (hE.and hInc)).exists
  have hkj : k = j := by
    by_contra h
    exact disjoint_left.mp (B.disjoint_bank h) (hwInc (hwE hw)) hw
  have hc : c.IsOn (B.bank j) := hkj ▸ hk
  exact ⟨c,hc,fun g hg ↦ g.eq_of_isOn_centered_bank C i (isOn_of_eventually_subset hg hE)⟩

end MaterialBankGerm

namespace MaterialOpenChart

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual convex coordinate shore has arbitrarily small connected
intersections near each point of its closure inside the chart. This
works at faces of rectangles and at genuine corners. -/
public theorem exists_connected_window_inter_image_convex
    (e : OpenPartialHomeomorph E M) {P : Set E} (hConvex : Convex ℝ P) (hP : P ⊆ e.source)
    {z : E} (hz : z ∈ e.source) (hzC : e z ∈ closure (e '' P))
    {W : Set M} (hW : IsOpen W) (hzW : e z ∈ W) :
    ∃ V : Set M, IsOpen V ∧ e z ∈ V ∧ V ⊆ W ∧ IsConnected (V ∩ e '' P) := by
  have hN : e.source ∩ e ⁻¹' W ∈ 𝓝 z :=
    inter_mem (e.open_source.mem_nhds hz) ((e.continuousAt hz).preimage_mem_nhds (hW.mem_nhds hzW))
  obtain ⟨δ,hδ,hδSub⟩ := Metric.mem_nhds_iff.mp hN
  let B := Metric.ball z δ
  have hBS : B ⊆ e.source := hδSub.trans inter_subset_left
  let V := e '' B
  have hV : IsOpen V := e.isOpen_image_of_subset_source Metric.isOpen_ball hBS
  have heV : e z ∈ V := mem_image_of_mem _ (Metric.mem_ball_self hδ)
  have hVSub : V ⊆ W := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hδSub hy).2
  have hEq : V ∩ e '' P = e '' (B ∩ P) := by
    refine subset_antisymm ?_ (image_inter_subset _ _ _)
    rintro _ ⟨⟨u,hu,rfl⟩,v,hv,he⟩
    have huv := e.injOn (hP hv) (hBS hu) he
    exact mem_image_of_mem _ ⟨hu,huv ▸ hv⟩
  have hPre : IsPreconnected (B ∩ P) := ((convex_ball z δ).inter hConvex).isPreconnected
  have hConn : IsConnected (V ∩ e '' P) := by
    refine ⟨?_,hEq.symm ▸ hPre.image e (e.continuousOn.mono (inter_subset_left.trans hBS))⟩
    obtain ⟨y,hy,hyp⟩ := mem_closure_iff.mp hzC V hV heV
    exact ⟨y,hy,hyp⟩
  exact ⟨V,hV,heV,hVSub,hConn⟩

end MaterialOpenChart

namespace MaterialCutOpen

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Set M}

/-- The actual lifted convex bank over any point of its physical closure
inside its window contains exactly one side. -/
public theorem existsUnique_isOn_of_convex_bank {y x : M} {J : Type*} {ι : Type}
    (B : MaterialFaceLocalBanks A y J) (i : J) (C : MaterialCenteredBankFamily A x ι)
    (hxW : x ∈ B.window) (hxCl : x ∈ closure (B.bank i))
    (e : OpenPartialHomeomorph E M) {P : Set E} (hP : Convex ℝ P) (hPS : P ⊆ e.source)
    (hRead : B.bank i = e '' P) (hxT : x ∈ e.target) :
    ∃! g : MaterialBankGerm A x, g.IsOn (B.bank i) := by
  apply MaterialBankGerm.existsUnique_isOn_of_connected_restrictions B i C hxW hxCl
  intro W hW hx
  have hx' : e (e.symm x) = x := e.right_inv hxT
  have hCoord : e (e.symm x) ∈ closure (e '' P) := hx'.symm ▸ hRead ▸ hxCl
  obtain ⟨V,hV,hxV,hVW,hConn⟩ := MaterialOpenChart.exists_connected_window_inter_image_convex
    e hP hPS (e.map_target hxT) hCoord hW (hx'.symm ▸ hx)
  rw [← hRead] at hConn
  exact ⟨V,hV,hx' ▸ hxV,hVW,hConn⟩

/-- On a compact portion of a genuine convex shore, the lifted patch is
homeomorphic to its physical closed portion by the actual projection.
This supplies a material coordinate chart for a single shore without
identifying any other side above its edge. -/
public theorem exists_bankPatch_project_homeomorph [T2Space M]
    {y : ↥(closure A)} {J : Type} (B : MaterialCenteredBankFamily A y.val J) (i : J)
    {K : Set ↥(closure A)} (hK : IsCompact K)
    (hKW : K ⊆ Subtype.val ⁻¹' B.banks.window)
    (hKB : K ⊆ Subtype.val ⁻¹' closure (B.banks.bank i))
    (hLocal : ∀ x : K, ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val.val ι))
    (hProper : IsProperMap (project : MaterialCutOpen A → ↥(closure A)))
    (e : OpenPartialHomeomorph E M) {P : Set E} (hP : Convex ℝ P) (hPS : P ⊆ e.source)
    (hRead : B.banks.bank i = e '' P) (hKT : K ⊆ Subtype.val ⁻¹' e.target) :
    ∃ H : ↥(bankPatch B K i) ≃ₜ K, ∀ p, (H p).val = p.val.project := by
  let f : ↥(bankPatch B K i) → K := fun p ↦ ⟨p.val.project,p.property.1⟩
  have hCont : Continuous f := (continuous_project.comp continuous_subtype_val).subtype_mk _
  have hUnique (x : K) : ∃! g : MaterialBankGerm A x.val.val, g.IsOn (B.banks.bank i) := by
    obtain ⟨ι,⟨C⟩⟩ := hLocal x
    exact existsUnique_isOn_of_convex_bank B.banks i C (hKW x.property) (hKB x.property)
      e hP hPS hRead (hKT x.property)
  have hInj : Injective f := by
    rintro ⟨⟨x,g⟩,hg⟩ ⟨⟨z,k⟩,hk⟩ he
    have hxK : x ∈ K := hg.1
    have hxz : x = z := congrArg Subtype.val he
    subst z
    obtain ⟨w,_,hw⟩ := hUnique ⟨x,hxK⟩
    exact Subtype.ext (congrArg (MaterialCutOpen.mk x) ((hw g hg.2.2).trans (hw k hk.2.2).symm))
  have hSurj : Surjective f := by
    intro x
    obtain ⟨g,hg,_⟩ := hUnique x
    exact ⟨⟨⟨x.val,g⟩,x.property,hKW x.property,hg⟩,rfl⟩
  let : CompactSpace ↥(bankPatch B K i) :=
    isCompact_iff_compactSpace.mp (isCompact_bankPatch B hKW hK i hProper)
  let H := (Equiv.ofBijective f ⟨hInj,hSurj⟩).toHomeomorphOfContinuousClosed hCont hCont.isClosedMap
  exact ⟨H,fun _ ↦ rfl⟩

end MaterialCutOpen

end LeanGeometry.Ilmanen1995
