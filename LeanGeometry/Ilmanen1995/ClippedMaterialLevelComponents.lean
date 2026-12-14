module

public import LeanGeometry.Ilmanen1995.CurvatureControlledLevelLength
public import Mathlib.Topology.Connected.Clopen
import LeanGeometry.Ilmanen1995.TransverseCornerCharts

/-! # Connected components of a regular material level cut by a ball -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

/-- A compact set has finitely many connected components if each point
lies in an ambient open neighborhood whose intersection with the set is
preconnected. -/
public theorem finite_connectedComponents_of_isCompact_local_preconnected
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hLocal : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ K)) :
    Finite (ConnectedComponents K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hOpen (x : K) : IsOpen (connectedComponent x) := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨U, hU, hqU, hUK⟩ := hLocal q q.property
    let V := (Subtype.val : K → X) ⁻¹' U
    have hV : IsPreconnected V := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [Subtype.image_preimage_coe, inter_comm]
      exact hUK
    refine Filter.mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hqU) ?_
    rw [connectedComponent_eq hq]
    exact hV.subset_connectedComponent hqU
  let : DiscreteTopology (ConnectedComponents K) := ConnectedComponents.discreteTopology_iff.mpr hOpen
  exact finite_of_compact_of_discrete

private theorem isPreconnected_preimage_in_source
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (d : OpenPartialHomeomorph X Y)
    {A : Set Y} (hA : IsPreconnected A) (hAt : A ⊆ d.target) :
    IsPreconnected (d.source ∩ d ⁻¹' A) := by
  have he : d.source ∩ d ⁻¹' A = d.symm '' A := by
    ext z
    constructor
    · intro hz
      exact ⟨d z, hz.2, d.left_inv hz.1⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨d.map_target (hAt hw), by
        change d (d.symm w) ∈ A
        rwa [d.right_inv (hAt hw)]⟩
  rw [he]
  exact hA.image _ (d.continuousOn_symm.mono hAt)

/-- A vertical level clipped by a smooth sublevel is locally an interval
when the vertical derivative is nonzero at the clipping boundary. -/
public theorem exists_open_preconnected_verticalLevel_sublevel
    {U : Set Plane} (hU : IsOpen U) {g : Plane → ℝ} (hg : ContDiffOn ℝ 1 g U)
    {a s b : ℝ} (hx : (a, s) ∈ U) (hgb : g (a, s) ≤ b)
    (hCross : g (a, s) = b → fderiv ℝ g (a, s) (0, 1) ≠ 0) :
    ∃ V : Set Plane, IsOpen V ∧ (a, s) ∈ V ∧ V ⊆ U ∧
      IsPreconnected (V ∩ {z : Plane | z.1 = a ∧ g z ≤ b}) := by
  rcases hgb.lt_or_eq with hlt | heq
  · have hOpen : IsOpen (U ∩ g ⁻¹' Iio b) :=
      hg.continuousOn.isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds ⟨hx, hlt⟩)
    let V := Metric.ball a r ×ˢ Metric.ball s r
    have hV : V ⊆ U ∩ g ⁻¹' Iio b := by simpa only [V, ball_prod_same] using hBall
    refine ⟨V, Metric.isOpen_ball.prod Metric.isOpen_ball,
      ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩, hV.trans inter_subset_left, ?_⟩
    have hEq : V ∩ {z : Plane | z.1 = a ∧ g z ≤ b} = {a} ×ˢ Metric.ball s r := by
      ext z
      constructor
      · intro hz
        exact ⟨hz.2.1, hz.1.2⟩
      · intro hz
        have ha : z.1 = a := hz.1
        have hzV : z ∈ V := ⟨ha.symm ▸ Metric.mem_ball_self hr, hz.2⟩
        exact ⟨hzV, ha, (show g z < b from (hV hzV).2).le⟩
    rw [hEq, Real.ball_eq_Ioo]
    exact isPreconnected_singleton.prod isPreconnected_Ioo
  · let f : Plane → ℝ := Prod.fst
    have hf : ContDiffOn ℝ 1 f U := contDiff_fst.contDiffOn
    have hdf : fderiv ℝ f (a, s) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
    have hreg : fderiv ℝ f (a, s) ≠ 0 := by
      rw [hdf]
      intro hh
      have h := DFunLike.congr_fun hh ((1, 0) : Plane)
      norm_num at h
    have hIndep : LinearIndependent ℝ ![fderiv ℝ f (a, s), fderiv ℝ g (a, s)] :=
      linearIndependent_pair_of_covector_transverse hreg
        (by rw [hdf]; rfl) (hCross heq)
    have hdim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
    obtain ⟨d, r, hr, hxd, hdu, htarget, _, hCoordinates, _, _⟩ :=
      exists_rectangular_chart_of_independent_scalar_differentials hdim (by norm_num : (1 : ℕ∞ω) ≠ 0)
        hU hx hf hg hIndep
    let J := Ioo (-r) r ∩ Iic (0 : ℝ)
    let A : Set Plane := {0} ×ˢ J
    have hat : A ⊆ d.target := by
      rw [htarget]
      intro z hz
      have hz0 : z.1 = 0 := hz.1
      exact ⟨hz0.symm ▸ ⟨neg_neg_of_pos hr, hr⟩, hz.2.1⟩
    have hA : IsPreconnected A :=
      isPreconnected_singleton.prod (((convex_Ioo (-r) r).inter (convex_Iic 0)).isPreconnected)
    refine ⟨d.source, d.open_source, hxd, hdu, ?_⟩
    have he : d.source ∩ {z : Plane | z.1 = a ∧ g z ≤ b} = d.source ∩ d ⁻¹' A := by
      ext z
      refine ⟨fun hz ↦ ⟨hz.1, ?_⟩, fun hz ↦ ⟨hz.1, ?_⟩⟩
      · have ht : d z ∈ Ioo (-r) r ×ˢ Ioo (-r) r := htarget ▸ d.map_source hz.1
        have hc := hCoordinates hz.1
        change d z = (z.1 - a, g z - g (a, s)) at hc
        have h1 : (d z).1 = 0 := by rw [hc, hz.2.1, sub_self]
        have h2 : (d z).2 ≤ 0 := by rw [hc, heq]; exact sub_nonpos.mpr hz.2.2
        exact ⟨h1, ht.2, h2⟩
      · have hc := hCoordinates hz.1
        change d z = (z.1 - a, g z - g (a, s)) at hc
        have h1 : (d z).1 = 0 := hz.2.1
        have h2 : (d z).2 ≤ 0 := hz.2.2.2
        rw [hc] at h1 h2
        exact ⟨sub_eq_zero.mp h1, heq ▸ sub_nonpos.mp h2⟩
    rw [he]
    exact isPreconnected_preimage_in_source d hA hat

namespace RegularMaterialScalarLevel

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {f : M → ℝ}

/-- Each actual regular material level has finitely many components after
clipping to a compact ambient closed ball whose sphere it meets transversely.
The transversality test is evaluated on the vertical coordinate in the
level's own product charts. -/
public theorem finite_connectedComponents_preimage_closedBall
    (L : RegularMaterialScalarLevel S f) (hf : Continuous f) (y : E) (r : ℝ)
    (hCross : ∀ i s, (L.value, s) ∈ (L.charts i).target →
      ‖S.position (L.inverse i (L.value, s)) - y‖ = r →
        fderiv ℝ (fun z ↦ ‖S.position (L.inverse i z) - y‖ ^ 2) (L.value, s) (0, 1) ≠ 0) :
    Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall y r ∩ f ⁻¹' {L.value})) := by
  let K := S.position ⁻¹' Metric.closedBall y r ∩ f ⁻¹' {L.value}
  have hK : IsCompact K :=
    (S.proper.isCompact_preimage (isCompact_closedBall y r)).inter_right
      (isClosed_singleton.preimage hf)
  apply finite_connectedComponents_of_isCompact_local_preconnected hK
  intro x hx
  have hxLevel : f x = L.value := hx.2
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (L.full_regular_level hx.2)
  let e := L.charts i
  let p := L.inverse i
  let g (z : Plane) := ‖S.position (p z) - y‖ ^ 2
  have hg : ContDiffOn ℝ 1 g e.target :=
    ((L.position_smooth i).sub contDiffOn_const).norm_sq ℝ
  have hcoord : (e x).1 = L.value := ((L.product_charts i).2.2 hxi).trans hxLevel
  let s := (e x).2
  have heq : (L.value, s) = e x := Prod.ext hcoord.symm rfl
  have htarget : (L.value, s) ∈ e.target := heq.symm ▸ e.map_source hxi
  have hpx : p (L.value, s) = x :=
    ((L.product_charts i).2.1 htarget).trans (heq.symm ▸ e.left_inv hxi)
  have hxNorm : ‖S.position x - y‖ ≤ r := by
    have hm : S.position x ∈ Metric.closedBall y r := hx.1
    rwa [Metric.mem_closedBall, dist_eq_norm] at hm
  have hr : 0 ≤ r := (norm_nonneg _).trans hxNorm
  have hgb : g (L.value, s) ≤ r ^ 2 := by
    change ‖S.position (p (L.value, s)) - y‖ ^ 2 ≤ r ^ 2
    rw [hpx]
    exact pow_le_pow_left₀ (norm_nonneg _) hxNorm 2
  have ht : g (L.value, s) = r ^ 2 → fderiv ℝ g (L.value, s) (0, 1) ≠ 0 := by
    intro h
    apply hCross i s htarget
    exact (sq_eq_sq₀ (norm_nonneg _) hr).mp h
  obtain ⟨V, hV, hmem, hVU, hConn⟩ :=
    exists_open_preconnected_verticalLevel_sublevel e.open_target hg htarget hgb ht
  let W := e.source ∩ e ⁻¹' V
  have hxW : x ∈ W := ⟨hxi, show e x ∈ V from heq ▸ hmem⟩
  refine ⟨W, e.isOpen_inter_preimage hV, hxW, ?_⟩
  let A := V ∩ {z : Plane | z.1 = L.value ∧ g z ≤ r ^ 2}
  have hA : A ⊆ e.target := inter_subset_left.trans hVU
  have hset : W ∩ K = e.source ∩ e ⁻¹' A := by
    ext q
    change ((q ∈ e.source ∧ e q ∈ V) ∧ (q ∈ S.position ⁻¹' Metric.closedBall y r ∧
      f q = L.value)) ↔ q ∈ e.source ∧ e q ∈ V ∧ ((e q).1 = L.value ∧ g (e q) ≤ r ^ 2)
    have hInv (hq : q ∈ e.source) : p (e q) = q :=
      ((L.product_charts i).2.1 (e.map_source hq)).trans (e.left_inv hq)
    have hClip (hq : q ∈ e.source) :
        q ∈ S.position ⁻¹' Metric.closedBall y r ↔ g (e q) ≤ r ^ 2 := by
      change S.position q ∈ Metric.closedBall y r ↔ ‖S.position (p (e q)) - y‖ ^ 2 ≤ r ^ 2
      rw [hInv hq, Metric.mem_closedBall, dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) hr).symm
    refine ⟨fun h ↦ ⟨h.1.1, h.1.2, ?_, (hClip h.1.1).mp h.2.1⟩,
      fun h ↦ ⟨⟨h.1, h.2.1⟩, (hClip h.1).mpr h.2.2.2, ?_⟩⟩
    · exact ((L.product_charts i).2.2 h.1.1).trans h.2.2
    · exact ((L.product_charts i).2.2 h.1).symm.trans h.2.2.1
  rw [hset]
  exact isPreconnected_preimage_in_source e hConn hA

end RegularMaterialScalarLevel

end LeanGeometry.Ilmanen1995
