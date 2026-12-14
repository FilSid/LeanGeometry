module

public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.DiscreteSubset

/-! # Local sheets of a proper immersed material surface -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem isEmbedding_of_projection_sheet (S : ProperImmersedSurfaceSlice M E)
    (L : E →L[ℝ] Plane) (e : OpenPartialHomeomorph M Plane)
    (h : EqOn e (L ∘ S.position) e.source) :
    IsEmbedding (e.source.domRestrict S.position) := by
  have he : IsEmbedding (e.source.domRestrict (e : M → Plane)) :=
    e.toPartialHomeomorph.isEmbedding_restrict
  have hEq : L ∘ e.source.domRestrict S.position = e.source.domRestrict (e : M → Plane) :=
    funext fun x ↦ (h x.property).symm
  exact IsEmbedding.of_comp (S.proper.continuous.comp continuous_subtype_val) L.continuous
    (hEq.symm ▸ he)

/-- The inverse function theorem applied after projection to the tangent
plane supplies an embedded material neighborhood at each immersed point.
The projection is expressed in the original chart's planar coordinates. -/
public theorem exists_local_projection_sheet (S : ProperImmersedSurfaceSlice M E) (x : M) :
    ∃ (i : ℕ) (L : E →L[ℝ] Plane) (e : OpenPartialHomeomorph M Plane),
      x ∈ e.source ∧ e.source ⊆ (S.charts i).source ∧
      EqOn e (L ∘ S.position) e.source ∧
      IsEmbedding (e.source.domRestrict S.position) := by
  obtain ⟨i,hix⟩ := S.cover x
  let a := S.charts i
  let z := a x
  let F := S.position ∘ S.inverse i
  have hz : z ∈ a.target := a.map_source hix
  have hF : ContDiffAt ℝ 2 F z := (S.smooth i).contDiffAt (a.open_target.mem_nhds hz)
  let D := fderiv ℝ F z
  have hBasis : (frame : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j
    fin_cases j <;> simp
  have hD : Injective D :=
    LinearMap.injective_of_linearIndependent (f := D.toLinearMap)
      (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent i z hz)
  let T := LinearMap.range D.toLinearMap
  let A : Plane ≃ₗ[ℝ] T := LinearEquiv.ofInjective D.toLinearMap hD
  let L : E →L[ℝ] Plane := A.symm.toLinearMap.toContinuousLinearMap.comp T.orthogonalProjectionOnto
  have hLeft (w : Plane) : L (D w) = w := by
    change A.symm (T.orthogonalProjectionOnto (D w)) = w
    have h : T.orthogonalProjectionOnto (D w) = A w :=
      T.orthogonalProjectionOnto_mem_subspace_eq_self (A w)
    rw [h, A.symm_apply_apply]
  let G := L ∘ F
  have hG : ContDiffAt ℝ 2 G z := L.contDiff.contDiffAt.comp z hF
  have hG' : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ Plane).toContinuousLinearMap z := by
    have hLin : L.comp D = (ContinuousLinearEquiv.refl ℝ Plane).toContinuousLinearMap := by
      exact ContinuousLinearMap.ext hLeft
    exact hLin ▸ L.hasFDerivAt.comp z (hF.differentiableAt (by norm_num)).hasFDerivAt
  let B := hG.toOpenPartialHomeomorph G hG' (by norm_num)
  let e := a.trans B
  have he : x ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hix,hG.mem_toOpenPartialHomeomorph_source hG' (by norm_num)⟩
  have heSub : e.source ⊆ a.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_subset_left
  have hEq : EqOn e (L ∘ S.position) e.source := by
    intro m hm
    have ha : m ∈ a.source := heSub hm
    have hPin : S.inverse i (a m) = m :=
      (S.inverse_eq i (a.map_source ha)).trans (a.left_inv ha)
    change B (a m) = L (S.position m)
    rw [show (B : Plane → Plane) = G from hG.toOpenPartialHomeomorph_coe hG' (by norm_num)]
    change L (S.position (S.inverse i (a m))) = L (S.position m)
    rw [hPin]
  exact ⟨i,L,e,he,heSub,hEq,isEmbedding_of_projection_sheet S L e hEq⟩

private theorem source_inter_fiber_eq_singleton (S : ProperImmersedSurfaceSlice M E)
    {y : E} {x : M} {U : Set M} (hx : x ∈ S.position ⁻¹' {y}) (hU : x ∈ U)
    (hEmb : IsEmbedding (U.domRestrict S.position)) : U ∩ S.position ⁻¹' {y} = {x} := by
  ext m
  constructor
  · rintro ⟨hmU,hm⟩
    have hSame : S.position m = S.position x :=
      (mem_singleton_iff.mp hm).trans (mem_singleton_iff.mp hx).symm
    exact mem_singleton_iff.mpr (congrArg Subtype.val (hEmb.injective
      (show U.domRestrict S.position ⟨m,hmU⟩ = U.domRestrict S.position ⟨x,hU⟩ from hSame)))
  · intro hm
    rw [mem_singleton_iff.mp hm]
    exact ⟨hU,hx⟩

/-- Every ambient fiber of a proper immersed material surface is finite.
Local embedded sheets isolate each material point, and properness makes
the fiber compact. -/
public theorem finite_position_fiber (S : ProperImmersedSurfaceSlice M E) (y : E) :
    (S.position ⁻¹' {y}).Finite := by
  let P := S.position ⁻¹' {y}
  have hC : IsCompact P := S.proper.isCompact_preimage isCompact_singleton
  have hD : IsDiscrete P := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨_,_,e,hxE,_,_,hEmb⟩ := S.exists_local_projection_sheet x
    exact ⟨e.source,e.open_source,source_inter_fiber_eq_singleton S hx hxE hEmb⟩
  let _ : DiscreteTopology P := isDiscrete_iff_discreteTopology.mp hD
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hC
  have hFin : (univ : Set P).Finite := isCompact_univ.finite_of_discrete
  let _ : Finite P := finite_univ_iff.mp hFin
  exact Set.toFinite P

variable [T2Space M]

/-- At every ambient center, one disjoint embedded sheet per material
fiber point accounts for the entire preimage of each sufficiently small
ambient ball. The closed-ball preimage fits in the same chart sources. -/
public theorem exists_finite_local_sheets_preimage_ball (S : ProperImmersedSurfaceSlice M E) (y : E) :
    let P := S.position ⁻¹' {y}
    P.Finite ∧
    ∃ (r : ℝ) (i : P → ℕ) (L : P → E →L[ℝ] Plane) (e : P → OpenPartialHomeomorph M Plane),
      0 < r ∧ Pairwise (Disjoint on (fun x ↦ (e x).source)) ∧
      (∀ x : P, (x : M) ∈ (e x).source ∧ (e x).source ⊆ (S.charts (i x)).source ∧
        EqOn (e x) (L x ∘ S.position) (e x).source ∧
        IsEmbedding ((e x).source.domRestrict S.position) ∧
        (e x).source ∩ P = {(x : M)}) ∧
      S.position ⁻¹' Metric.closedBall y r ⊆ ⋃ x : P, (e x).source ∧
      ∀ δ ≤ r, S.position ⁻¹' Metric.ball y δ =
        ⋃ x : P, (e x).source ∩ S.position ⁻¹' Metric.ball y δ := by
  classical
  intro P
  have hFin : P.Finite := S.finite_position_fiber y
  obtain ⟨U,hU,hSep⟩ := hFin.t2_separation
  choose i L e hx hSub hProj hEmb using fun x : P ↦ S.exists_local_projection_sheet (x : M)
  let c (x : P) := (e x).restrOpen (U x) (hU x).2
  have hSource (x : P) : (c x).source = (e x).source ∩ U x :=
    OpenPartialHomeomorph.restrOpen_source ..
  have hpt (x : P) : (x : M) ∈ (c x).source := by
    rw [hSource]
    exact ⟨hx x,(hU x).1⟩
  have hSep' : Pairwise (Disjoint on (fun x ↦ (c x).source)) := by
    intro x z hne
    have hv : (x : M) ≠ (z : M) := fun h ↦ hne (Subtype.ext h)
    rw [Function.onFun, hSource, hSource]
    exact (hSep x.property z.property hv).mono inter_subset_right inter_subset_right
  have hData (x : P) : (x : M) ∈ (c x).source ∧ (c x).source ⊆ (S.charts (i x)).source ∧
      EqOn (c x) (L x ∘ S.position) (c x).source ∧
      IsEmbedding ((c x).source.domRestrict S.position) ∧ (c x).source ∩ P = {(x : M)} := by
    have hsm : (c x).source ⊆ (e x).source := by rw [hSource]; exact inter_subset_left
    have hEq : EqOn (c x) (L x ∘ S.position) (c x).source :=
      fun m hm ↦ hProj x (hsm hm)
    have hE := isEmbedding_of_projection_sheet S (L x) (c x) hEq
    exact ⟨hpt x,hsm.trans (hSub x),hEq,hE,source_inter_fiber_eq_singleton S x.property (hpt x) hE⟩
  let W := ⋃ x : P, (c x).source
  have hW : IsOpen W := isOpen_iUnion fun x ↦ (c x).open_source
  have hPy : y ∉ S.position '' Wᶜ := by
    rintro ⟨x,hxOutside,hxy⟩
    exact hxOutside (mem_iUnion.mpr ⟨⟨x,mem_singleton_iff.mpr hxy⟩,hpt _⟩)
  obtain ⟨a,ha,haSub⟩ := Metric.mem_nhds_iff.mp
    ((S.proper.isClosedMap _ hW.isClosed_compl).isOpen_compl.mem_nhds hPy)
  let r := a / 2
  have hr : 0 < r := half_pos ha
  have hBall : S.position ⁻¹' Metric.closedBall y r ⊆ W := by
    intro x hx
    have hInside : S.position x ∈ Metric.ball y a :=
      Metric.closedBall_subset_ball (half_lt_self ha) hx
    by_contra hn
    exact haSub hInside ⟨x,hn,rfl⟩
  refine ⟨hFin,r,i,L,c,hr,hSep',hData,hBall,?_⟩
  intro δ hδ
  ext x
  constructor
  · intro hxB
    have hxC : x ∈ S.position ⁻¹' Metric.closedBall y r :=
      (Metric.closedBall_subset_closedBall hδ) (Metric.ball_subset_closedBall hxB)
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hBall hxC)
    exact mem_iUnion.mpr ⟨z,hz,hxB⟩
  · intro hxB
    obtain ⟨_,_,h⟩ := mem_iUnion.mp hxB
    exact h

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
