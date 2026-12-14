module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.DiscreteSubset

/-! # Projection sheet count and single-sheet graphs -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff Topology

variable {M D : Type*} [TopologicalSpace M] [TopologicalSpace D]

/-- On a region with a covering projection, the actual natural
cardinality of the full material fiber is locally constant. -/
public theorem isLocallyConstant_card_fiber_of_isCoveringMapOn
    {g : M → D} {U : Set D} (h : IsCoveringMapOn g U) :
    IsLocallyConstant (fun y : U ↦ Nat.card ↥(g ⁻¹' {(y : D)})) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨hDisc,V,hxV,hV,hgV,H,hH⟩ := h x x.property
  refine ⟨Subtype.val ⁻¹' V,hV.preimage continuous_subtype_val,hxV,fun y hy ↦ ?_⟩
  let hyCov : IsEvenlyCovered g (y : D) ↥(g ⁻¹' {(x : D)}) :=
    ⟨hDisc,V,hy,hV,hgV,H,hH⟩
  exact (Nat.card_congr hyCov.fiberHomeomorph.toEquiv).symm

/-- If one fiber of a covering over a preconnected region is a singleton,
then every point in the region has a unique material preimage. -/
public theorem existsUnique_fiber_of_isCoveringMapOn_card_one
    {g : M → D} {U : Set D} (h : IsCoveringMapOn g U) (hU : IsPreconnected U)
    {y₀ : D} (hy₀ : y₀ ∈ U) (hOne : Nat.card ↥(g ⁻¹' {y₀}) = 1) :
    ∀ y ∈ U, ∃! x, g x = y := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  intro y hy
  have hCount : Nat.card ↥(g ⁻¹' {y}) = 1 :=
    ((isLocallyConstant_card_fiber_of_isCoveringMapOn h).apply_eq_of_preconnectedSpace
      ⟨y,hy⟩ ⟨y₀,hy₀⟩).trans hOne
  obtain ⟨x,hx⟩ := Nat.card_eq_one_iff_exists.mp hCount
  exact ⟨x,x.property,fun z hz ↦ congrArg Subtype.val (hx ⟨z,hz⟩)⟩

/-- A finite-sheeted covering over a preconnected region is surjective
there as soon as one fiber over the region is nonempty. -/
public theorem surjOn_of_isCoveringMapOn_of_finite_fibers
    {g : M → D} {U : Set D} (h : IsCoveringMapOn g U) (hU : IsPreconnected U)
    (hFinite : ∀ y ∈ U, (g ⁻¹' {y}).Finite)
    {x₀ : M} (hx₀ : g x₀ ∈ U) : SurjOn g (g ⁻¹' U) U := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hPos : 0 < Nat.card ↥(g ⁻¹' {g x₀}) := by
    let _ : Finite ↥(g ⁻¹' {g x₀}) := hFinite _ hx₀
    let _ : Nonempty ↥(g ⁻¹' {g x₀}) := ⟨⟨x₀,rfl⟩⟩
    exact Nat.card_pos
  intro y hy
  have hCount := (isLocallyConstant_card_fiber_of_isCoveringMapOn h).apply_eq_of_preconnectedSpace
    ⟨y,hy⟩ ⟨g x₀,hx₀⟩
  have hyPos : 0 < Nat.card ↥(g ⁻¹' {y}) := hCount.symm ▸ hPos
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hyPos).1
  exact ⟨x,(show g x ∈ U from hx.symm ▸ hy),hx⟩

/-- Restricting a projection to a compact material component still gives
a covering over the target region if every relevant preimage lies in
the interior of the component and is a local homeomorphism point. -/
public theorem isCoveringMapOn_domRestrict_of_compact
    [T2Space M] [T2Space D] {g : M → D} (hg : Continuous g)
    {K : Set M} (hK : IsCompact K) {U : Set D}
    (hInterior : K ∩ g ⁻¹' U ⊆ interior K)
    (hLocal : IsLocalHomeomorphOn g (K ∩ g ⁻¹' U)) :
    IsCoveringMapOn (K.domRestrict g) U := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply IsCoveringMapOn.of_isLocalHomeomorphOn (hg.comp continuous_subtype_val)
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2
  intro x hx
  have hxK : (x : M) ∈ K ∩ g ⁻¹' U := ⟨x.property,hx⟩
  obtain ⟨e, he, rfl⟩ := hLocal x hxK
  let e' := e.restrOpen (interior K) isOpen_interior
  let W := e'.source
  let V := (Subtype.val : K → M) ⁻¹' W
  have hW : W ⊆ K := fun _ hm ↦ interior_subset hm.2
  have hxW : (x : M) ∈ W := ⟨he,hInterior hxK⟩
  let E : V ≃ₜ W :=
    { toFun := fun p ↦ ⟨p.val.val,p.property⟩
      invFun := fun p ↦ ⟨⟨p.val,hW p.property⟩,p.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨V,(e'.open_source.preimage continuous_subtype_val).mem_nhds hxW,?_⟩
  exact e'.isOpenEmbedding_restrict.comp E.isOpenEmbedding

section Smooth

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {n : WithTop ℕ∞} {J : Type*}

/-- Inverse charts for a fixed projection are obtained from its actual
nonzero Jacobian in a material chart. The inverse is smooth at the
projected point. -/
private theorem exists_projection_inverse_chart (g : M → D)
    (a : J → OpenPartialHomeomorph M D) (hn : n ≠ 0)
    (hg : ∀ i, ContDiffOn ℝ n (g ∘ (a i).symm) (a i).target)
    {i : J} {x : M} (hx : x ∈ (a i).source)
    (hReg : (fderiv ℝ (g ∘ (a i).symm) (a i x)).det ≠ 0) :
    ∃ b : OpenPartialHomeomorph D D, a i x ∈ b.source ∧
      (b : D → D) = g ∘ (a i).symm ∧ g x ∈ b.target ∧
      b.symm (g x) = a i x ∧ ContDiffAt ℝ n b.symm (g x) := by
  let z := a i x
  let G := g ∘ (a i).symm
  have hG : ContDiffAt ℝ n G z :=
    (hg i).contDiffAt ((a i).open_target.mem_nhds ((a i).map_source hx))
  let L := (fderiv ℝ G z).toContinuousLinearEquivOfDetNeZero hReg
  have hD : HasFDerivAt G (L : D →L[ℝ] D) z := by
    simpa only [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      (hG.differentiableAt hn).hasFDerivAt
  let b := hG.toOpenPartialHomeomorph G hD hn
  have hb : (b : D → D) = G := hG.toOpenPartialHomeomorph_coe hD hn
  have hz : z ∈ b.source := hG.mem_toOpenPartialHomeomorph_source hD hn
  have hGz : G z = g x := by simp only [G,z,comp_apply,(a i).left_inv hx]
  refine ⟨b,hz,hb,?_,?_,?_⟩
  · rw [← hGz]
    exact hG.image_mem_toOpenPartialHomeomorph_target hD hn
  · rw [← hGz, ← hb]
    exact b.left_inv hz
  · rw [← hGz]
    exact hG.to_localInverse hD hn

private theorem isLocalHomeomorphOn_of_projection_charts
    (g : M → D) (a : J → OpenPartialHomeomorph M D) (hn : n ≠ 0)
    {T : Set M}
    (hCharts : ∀ x ∈ T, ∃ i, x ∈ (a i).source)
    (hg : ∀ i, ContDiffOn ℝ n (g ∘ (a i).symm) (a i).target)
    (hReg : ∀ i z, z ∈ (a i).target → (a i).symm z ∈ T →
      (fderiv ℝ (g ∘ (a i).symm) z).det ≠ 0) :
    IsLocalHomeomorphOn g T := by
  apply IsLocalHomeomorphOn.mk
  intro x hx
  obtain ⟨i,hi⟩ := hCharts x hx
  have hRegx := hReg i (a i x) ((a i).map_source hi) (by rwa [(a i).left_inv hi])
  obtain ⟨b,hbx,hb,_,_,_⟩ := exists_projection_inverse_chart g a hn hg hi hRegx
  refine ⟨(a i).trans b, ⟨hi,hbx⟩, ?_⟩
  intro y hy
  change g y = b (a i y)
  rw [hb, comp_apply, (a i).left_inv hy.1]

omit [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
private theorem finite_fibers_of_compact_covering
    [T2Space M] [CompactSpace M] (g : M → D) (hCont : Continuous g)
    {U : Set D} (hc : IsCoveringMapOn g U) :
    ∀ y ∈ U, (g ⁻¹' {y}).Finite := by
  intro y hy
  let _ : DiscreteTopology ↥(g ⁻¹' {y}) := (hc y hy).discreteTopology_fiber
  have hC : IsCompact (g ⁻¹' {y}) := (isClosed_singleton.preimage hCont).isCompact
  let _ : CompactSpace ↥(g ⁻¹' {y}) := isCompact_iff_compactSpace.mp hC
  have hFin : (univ : Set ↥(g ⁻¹' {y})).Finite := isCompact_univ.finite_of_discrete
  let _ : Finite ↥(g ⁻¹' {y}) := finite_univ_iff.mp hFin
  exact Set.toFinite _

/-- A continuous projection from compact material is a covering on the
region whose preimages are interior chart points with invertible
projection derivative. Its fibers there are finite. -/
public theorem isCoveringMapOn_and_finite_fibers_of_compact_projection
    [T2Space M] [CompactSpace M]
    (g : M → D) (hCont : Continuous g) (U : Set D)
    (a : J → OpenPartialHomeomorph M D) (hn : n ≠ 0)
    (hCharts : ∀ x, g x ∈ U → ∃ i, x ∈ (a i).source)
    (hg : ∀ i, ContDiffOn ℝ n (g ∘ (a i).symm) (a i).target)
    (hReg : ∀ i z, z ∈ (a i).target → g ((a i).symm z) ∈ U →
      (fderiv ℝ (g ∘ (a i).symm) z).det ≠ 0) :
    IsCoveringMapOn g U ∧ ∀ y ∈ U, (g ⁻¹' {y}).Finite := by
  have hc : IsCoveringMapOn g U :=
    IsCoveringMapOn.of_isLocalHomeomorphOn hCont (isLocalHomeomorphOn_of_projection_charts g a hn hCharts hg hReg)
  exact ⟨hc, finite_fibers_of_compact_covering g hCont hc⟩

/-- The fixed projection of a compact subset of a material surface is a
finite-sheeted covering over a region avoided by its boundary, provided
the projected derivative is invertible at each relevant material point. -/
public theorem isCoveringMapOn_and_finite_fibers_of_compact_subset_projection
    [T2Space M] (g : M → D) (hCont : Continuous g)
    {K : Set M} (hK : IsCompact K) {U : Set D}
    (hInterior : K ∩ g ⁻¹' U ⊆ interior K)
    (a : J → OpenPartialHomeomorph M D) (hn : n ≠ 0)
    (hCharts : ∀ x ∈ K ∩ g ⁻¹' U, ∃ i, x ∈ (a i).source)
    (hg : ∀ i, ContDiffOn ℝ n (g ∘ (a i).symm) (a i).target)
    (hReg : ∀ i z, z ∈ (a i).target → (a i).symm z ∈ K ∩ g ⁻¹' U →
      (fderiv ℝ (g ∘ (a i).symm) z).det ≠ 0) :
    IsCoveringMapOn (K.domRestrict g) U ∧ ∀ y ∈ U, ((K.domRestrict g) ⁻¹' {y}).Finite := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hL := isLocalHomeomorphOn_of_projection_charts g a hn hCharts hg hReg
  have hc := isCoveringMapOn_domRestrict_of_compact hCont hK hInterior hL
  exact ⟨hc, finite_fibers_of_compact_covering (K.domRestrict g) (hCont.comp continuous_subtype_val) hc⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_smooth_graph_of_unique_projection_in_set
    (F : M → E) (P : E →L[ℝ] D) (B : D →L[ℝ] E)
    (hPB : P.comp B = ContinuousLinearMap.id ℝ D)
    {K : Set M} {U : Set D} (hU : IsOpen U)
    (hInterior : K ∩ (P ∘ F) ⁻¹' U ⊆ interior K)
    (a : J → OpenPartialHomeomorph M D) (hn : n ≠ 0)
    (hCharts : ∀ x ∈ K ∩ (P ∘ F) ⁻¹' U, ∃ i, x ∈ (a i).source)
    (hF : ∀ i, ContDiffOn ℝ n (F ∘ (a i).symm) (a i).target)
    (hReg : ∀ i z, z ∈ (a i).target → (a i).symm z ∈ K ∩ (P ∘ F) ⁻¹' U →
      (fderiv ℝ (P ∘ F ∘ (a i).symm) z).det ≠ 0)
    (hFib : ∀ y ∈ U, ∃! x, x ∈ K ∧ P (F x) = y) :
    ∃ u : D → E, ContDiffOn ℝ n u U ∧ (∀ y ∈ U, P (u y) = 0) ∧
      F '' (K ∩ (P ∘ F) ⁻¹' U) = (fun y ↦ B y + u y) '' U := by
  classical
  let g := P ∘ F
  have hg (i : J) : ContDiffOn ℝ n (g ∘ (a i).symm) (a i).target :=
    P.contDiff.contDiffOn.comp (hF i) (fun _ _ ↦ mem_univ _)
  change ∀ y ∈ U, ∃! x, x ∈ K ∧ g x = y at hFib
  choose sectionMap hSec hUnique using hFib
  let H (y : D) : E := if hy : y ∈ U then F (sectionMap y hy) else 0
  have hH (y : D) (hy : y ∈ U) : H y = F (sectionMap y hy) := dite_eq_left hy
  have hHs : ContDiffOn ℝ n H U := by
    intro y hy
    let x := sectionMap y hy
    have hxy : g x = y := (hSec y hy).2
    have hxK : x ∈ K ∩ g ⁻¹' U := ⟨(hSec y hy).1,show g x ∈ U from hxy.symm ▸ hy⟩
    obtain ⟨i,hi⟩ := hCharts x hxK
    have hRegx := hReg i (a i x) ((a i).map_source hi) (by rwa [(a i).left_inv hi])
    obtain ⟨b,_,hb,hbt,hbx,hbs⟩ := exists_projection_inverse_chart g a hn hg hi hRegx
    have hBY : b.symm y = a i x := hxy ▸ hbx
    have hBC : ContDiffAt ℝ n b.symm y := hxy ▸ hbs
    have hChartAt : ContDiffAt ℝ n (F ∘ (a i).symm) (b.symm y) :=
      (hF i).contDiffAt ((a i).open_target.mem_nhds (hBY.symm ▸ (a i).map_source hi))
    have hMatCont : ContinuousAt (((a i).symm : D → M) ∘ b.symm) y :=
      ((a i).symm.continuousAt (hBY.symm ▸ (a i).map_source hi)).comp hBC.continuousAt
    have hMatY : (a i).symm (b.symm y) = x := by rw [hBY, (a i).left_inv hi]
    have hNearK : ∀ᶠ z in 𝓝 y, (a i).symm (b.symm z) ∈ interior K :=
      hMatCont.eventually (isOpen_interior.mem_nhds (show (a i).symm (b.symm y) ∈ interior K by
        rw [hMatY]
        exact hInterior hxK))
    have hLocal : H =ᶠ[𝓝 y] ((F ∘ (a i).symm) ∘ b.symm) := by
      filter_upwards [hU.mem_nhds hy,b.open_target.mem_nhds (hxy ▸ hbt),hNearK] with z hz hzB hzK
      have hgEq : g ((a i).symm (b.symm z)) = z := by
        change (g ∘ (a i).symm) (b.symm z) = z
        rw [← hb, b.right_inv hzB]
      exact (hH z hz).trans (congrArg F (hUnique z hz _ ⟨interior_subset hzK,hgEq⟩).symm)
    exact ((hChartAt.comp y hBC).congr_of_eventuallyEq hLocal).contDiffWithinAt
  let u (y : D) := H y - B y
  refine ⟨u,hHs.sub B.contDiff.contDiffOn,?_,?_⟩
  · intro y hy
    have hRight : P (B y) = y := DFunLike.congr_fun hPB y
    rw [show u y = H y - B y from rfl, map_sub, hRight, hH y hy]
    change g (sectionMap y hy) - y = 0
    rw [(hSec y hy).2, sub_self]
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hMem : g x ∈ U := hx.2
      refine ⟨g x,hMem,?_⟩
      change B (g x) + (H (g x) - B (g x)) = F x
      rw [add_sub_cancel, hH (g x) hMem]
      exact congrArg F (hUnique (g x) hMem x ⟨hx.1,rfl⟩).symm
    · rintro ⟨y,hy,rfl⟩
      refine ⟨sectionMap y hy, ?_, ?_⟩
      · exact ⟨(hSec y hy).1, show g (sectionMap y hy) ∈ U from (hSec y hy).2.symm ▸ hy⟩
      · change F (sectionMap y hy) = B y + (H y - B y)
        rw [add_sub_cancel, hH y hy]

/-- A compact material projection with no critical points over an open
preconnected region and one fiber of cardinality one is a single smooth
graph over that region. The graph is expressed using a fixed linear right
inverse of the projection and takes its values in the projection kernel. -/
public theorem exists_smooth_graph_of_compact_projection_card_one
    [T2Space M] [CompactSpace M]
    (F : M → E) (hCont : Continuous F) (P : E →L[ℝ] D) (B : D →L[ℝ] E)
    (hPB : P.comp B = ContinuousLinearMap.id ℝ D)
    {U : Set D} (hU : IsOpen U) (hConn : IsPreconnected U)
    (a : J → OpenPartialHomeomorph M D) (hn : n ≠ 0)
    (hCharts : ∀ x, P (F x) ∈ U → ∃ i, x ∈ (a i).source)
    (hF : ∀ i, ContDiffOn ℝ n (F ∘ (a i).symm) (a i).target)
    (hReg : ∀ i z, z ∈ (a i).target → P (F ((a i).symm z)) ∈ U →
      (fderiv ℝ (P ∘ F ∘ (a i).symm) z).det ≠ 0)
    {y₀ : D} (hy₀ : y₀ ∈ U) (hOne : Nat.card ↥((P ∘ F) ⁻¹' {y₀}) = 1) :
    ∃ u : D → E, ContDiffOn ℝ n u U ∧ (∀ y ∈ U, P (u y) = 0) ∧
      F '' ((P ∘ F) ⁻¹' U) = (fun y ↦ B y + u y) '' U := by
  let g := P ∘ F
  have hg (i : J) : ContDiffOn ℝ n (g ∘ (a i).symm) (a i).target :=
    P.contDiff.contDiffOn.comp (hF i) (fun _ _ ↦ mem_univ _)
  obtain ⟨hCov,_⟩ := isCoveringMapOn_and_finite_fibers_of_compact_projection
    g (P.continuous.comp hCont) U a hn hCharts hg hReg
  have hFib : ∀ y ∈ U, ∃! x, x ∈ (univ : Set M) ∧ g x = y := by
    simpa only [mem_univ, true_and] using existsUnique_fiber_of_isCoveringMapOn_card_one hCov hConn hy₀ hOne
  simpa only [univ_inter] using
    exists_smooth_graph_of_unique_projection_in_set F P B hPB hU (by simp)
      a hn (fun x hx ↦ hCharts x hx.2) hF (fun i z hz h ↦ hReg i z hz h.2) hFib

/-- Single-sheet graph on a compact material component of a possibly
noncompact surface. The boundary is excluded by the interior hypothesis.
The input singleton cardinal is that of the projected fiber inside the
actual compact component. -/
public theorem exists_smooth_graph_of_compact_subset_projection_card_one
    [T2Space M]
    (F : M → E) (hCont : Continuous F) (P : E →L[ℝ] D) (B : D →L[ℝ] E)
    (hPB : P.comp B = ContinuousLinearMap.id ℝ D)
    {K : Set M} (hK : IsCompact K) {U : Set D} (hU : IsOpen U) (hConn : IsPreconnected U)
    (hInterior : K ∩ (P ∘ F) ⁻¹' U ⊆ interior K)
    (a : J → OpenPartialHomeomorph M D) (hn : n ≠ 0)
    (hCharts : ∀ x ∈ K ∩ (P ∘ F) ⁻¹' U, ∃ i, x ∈ (a i).source)
    (hF : ∀ i, ContDiffOn ℝ n (F ∘ (a i).symm) (a i).target)
    (hReg : ∀ i z, z ∈ (a i).target → (a i).symm z ∈ K ∩ (P ∘ F) ⁻¹' U →
      (fderiv ℝ (P ∘ F ∘ (a i).symm) z).det ≠ 0)
    {y₀ : D} (hy₀ : y₀ ∈ U) (hOne : Nat.card ↥(K ∩ (P ∘ F) ⁻¹' {y₀}) = 1) :
    ∃ u : D → E, ContDiffOn ℝ n u U ∧ (∀ y ∈ U, P (u y) = 0) ∧
      F '' (K ∩ (P ∘ F) ⁻¹' U) = (fun y ↦ B y + u y) '' U := by
  let g := P ∘ F
  have hg (i : J) : ContDiffOn ℝ n (g ∘ (a i).symm) (a i).target :=
    P.contDiff.contDiffOn.comp (hF i) (fun _ _ ↦ mem_univ _)
  obtain ⟨hCov,_⟩ := isCoveringMapOn_and_finite_fibers_of_compact_subset_projection
    g (P.continuous.comp hCont) hK hInterior a hn hCharts hg hReg
  let e : ↥((K.domRestrict g) ⁻¹' {y₀}) ≃ ↥(K ∩ g ⁻¹' {y₀}) :=
    { toFun := fun x ↦ ⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x ↦ ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hOne' : Nat.card ↥((K.domRestrict g) ⁻¹' {y₀}) = 1 := (Nat.card_congr e).trans hOne
  apply exists_smooth_graph_of_unique_projection_in_set F P B hPB hU hInterior a hn hCharts hF hReg
  intro y hy
  obtain ⟨x,hx,hxUnique⟩ := existsUnique_fiber_of_isCoveringMapOn_card_one hCov hConn hy₀ hOne' y hy
  exact ⟨x.val,⟨x.property,hx⟩,fun z hz ↦ congrArg Subtype.val (hxUnique ⟨z,hz.1⟩ hz.2)⟩

end Smooth
end LeanGeometry.Ilmanen1995
