module

public import LeanGeometry.Ilmanen1995.TransverseCornerCharts
public import LeanGeometry.Ilmanen1995.PrescribedBoundaryCircleArrangement
import LeanGeometry.Ilmanen1995.RegularProductCharts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Crossing charts of mixed material curve arrangements -/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped InnerProductSpace Topology Real

/-- A chart at a crossing with an actual signed level for each of the two
coordinate axes. The graph in the source consists exactly of the two axes. -/
public structure MaterialLevelCrossing {ι M : Type*} [TopologicalSpace M]
    (B : ι → Set M) (p q : ι) (x : M) (F G : M → ℝ) where
  chart : OpenPartialHomeomorph M (ℝ × ℝ)
  radius : ℝ
  radius_pos : 0 < radius
  mem_source : x ∈ chart.source
  target_eq : chart.target = Ioo (-radius) radius ×ˢ Ioo (-radius) radius
  center : chart x = 0
  coordinate_eq : EqOn chart (fun z ↦ (F z, G z)) chart.source
  axes : ∀ z ∈ chart.source, (z ∈ B p ↔ (chart z).1 = 0) ∧ (z ∈ B q ↔ (chart z).2 = 0)
  graph : ∀ z ∈ chart.source, z ∈ (⋃ k, B k) ↔ (chart z).1 = 0 ∨ (chart z).2 = 0

/-- Interchanging the signed levels interchanges the two chart coordinates
and keeps the same material neighborhood. -/
@[expose] public def MaterialLevelCrossing.swap {ι M : Type*} [TopologicalSpace M]
    {B : ι → Set M} {p q : ι} {x : M} {F G : M → ℝ}
    (d : MaterialLevelCrossing B p q x F G) : MaterialLevelCrossing B q p x G F := by
  let s := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
  let a := d.chart.trans s
  have hsource : a.source = d.chart.source := by
    rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  have happ (z : M) : a z = ((d.chart z).2, (d.chart z).1) := rfl
  refine ⟨a, d.radius, d.radius_pos, hsource.symm ▸ d.mem_source, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      univ_inter, d.target_eq]
    ext z
    change (z.2 ∈ Ioo (-d.radius) d.radius ∧ z.1 ∈ Ioo (-d.radius) d.radius) ↔ _
    exact and_comm
  · rw [happ, d.center]
    rfl
  · intro z hz
    rw [happ, d.coordinate_eq (hsource ▸ hz)]
  · intro z hz
    rw [happ]
    exact (d.axes z (hsource ▸ hz)).symm
  · intro z hz
    rw [happ]
    exact (d.graph z (hsource ▸ hz)).trans or_comm

/-- The swap of the two signed coordinates keeps the chart source. -/
public theorem MaterialLevelCrossing.swap_source {ι M : Type*} [TopologicalSpace M]
    {B : ι → Set M} {p q : ι} {x : M} {F G : M → ℝ}
    (d : MaterialLevelCrossing B p q x F G) : d.swap.chart.source = d.chart.source := by
  change (d.chart.trans (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph).source = _
  rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ]

/-- In the crossing chart, the components of the chart complement are
the four open connected signed quadrants. -/
public theorem MaterialLevelCrossing.quadrants {ι M : Type*} [TopologicalSpace M]
    {B : ι → Set M} {p q : ι} {x : M} {F G : M → ℝ}
    (d : MaterialLevelCrossing B p q x F G) :
    let Q (s : Bool × Bool) := d.chart.symm '' (rectangularChartHalf d.radius s.1 ×ˢ
      rectangularChartHalf d.radius s.2)
    (∀ s, IsOpen (Q s) ∧ IsConnected (Q s)) ∧ Pairwise (Disjoint on Q) ∧
      d.chart.source \ (⋃ k, B k) = ⋃ s, Q s := by
  intro Q
  obtain ⟨hQ, hDisj, hCover⟩ := rectangularChart_quadrants d.chart d.radius_pos d.target_eq
  refine ⟨hQ, hDisj, ?_⟩
  rw [← hCover]
  ext z
  constructor
  · intro hz
    exact ⟨hz.1, not_or.mp fun h ↦ hz.2 ((d.graph z hz.1).mpr h)⟩
  · intro hz
    exact ⟨hz.1, fun h ↦ (not_or.mpr hz.2) ((d.graph z hz.1).mp h)⟩

/-- The half-open range of a continuous period is a closed subset of a
Hausdorff material space. -/
public theorem isClosed_halfOpen_period_image {M : Type*} [TopologicalSpace M] [T2Space M]
    {β : ℝ → M} (hβ : Continuous β) {l u : ℝ} (hlu : l < u) (hseam : β u = β l) :
    IsClosed (β '' Ioc l u) := by
  have hImage : β '' Icc l u = β '' Ioc l u := by
    apply subset_antisymm ?_ (image_mono Ioc_subset_Icc_self)
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · exact ⟨u, ⟨hlu, le_rfl⟩, hseam.trans (congrArg β h)⟩
    · exact ⟨t, ⟨h, ht.2⟩, rfl⟩
  rw [← hImage]
  exact (isCompact_Icc.image hβ).isClosed

/-- Membership in a material coordinate circle is the vanishing of the
signed squared radius on the chart source. -/
public theorem mem_material_circle_iff_sqNorm {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (htarget : Metric.sphere c r ⊆ e.target) {z : M} (hz : z ∈ e.source) :
    z ∈ e.symm '' Metric.sphere c r ↔ ‖e z - c‖ ^ 2 = r ^ 2 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [e.right_inv (htarget hw)]
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    rw [hw]
  · intro h
    refine ⟨e z, ?_, e.left_inv hz⟩
    rw [Metric.mem_sphere, dist_eq_norm]
    have hAbs := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr] at hAbs

private theorem exists_material_level_crossing_of_radial_transversality
    {ι M : Type*} [Finite ι] [TopologicalSpace M]
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (B : ι → Set M) (hB : ∀ k, IsClosed (B k)) {p q : ι} (hpq : p ≠ q)
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) {r : ℝ}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (hxe : x ∈ e.source)
    (hxp : x ∈ B p) (hxq : x ∈ B q)
    (hq : ∀ z ∈ U ∩ e.source, z ∈ B q ↔ ‖e z - c‖ ^ 2 = r ^ 2)
    (hNoThird : ∀ k, k ≠ p → k ≠ q → x ∉ B k)
    (F : M → ℝ) (hF : ContDiffOn ℝ n (F ∘ e.symm) e.target)
    (hFreg : fderiv ℝ (F ∘ e.symm) (e x) ≠ 0)
    (hp : ∀ z ∈ U ∩ e.source, z ∈ B p ↔ F z = 0)
    {β : ℝ → M} {t : ℝ} (hβ : Continuous β) (hβx : β t = x)
    (hβp : ∀ᶠ s in 𝓝 t, β s ∈ B p)
    (hβdiff : DifferentiableAt ℝ (e ∘ β) t)
    (htrans : ⟪e (β t) - c, deriv (e ∘ β) t⟫_ℝ ≠ 0) :
    ∃ d : MaterialLevelCrossing B p q x F (fun z ↦ ‖e z - c‖ ^ 2 - r ^ 2),
      d.chart.source ⊆ U ∩ e.source ∧
        ContDiffOn ℝ n (d.chart ∘ e.symm) (e '' d.chart.source) ∧
        ContDiffOn ℝ n (e ∘ d.chart.symm) d.chart.target := by
  have hFx : (F ∘ e.symm) (e x) = 0 := by
    simpa only [Function.comp_apply, e.left_inv hxe] using (hp x ⟨hx, hxe⟩).mp hxp
  have hFx' : F x = 0 := (hp x ⟨hx, hxe⟩).mp hxp
  have hGx : ‖e x - c‖ ^ 2 = r ^ 2 :=
    (hq x ⟨hx, hxe⟩).mp hxq
  have hV : ∀ᶠ s in 𝓝 t, β s ∈ U ∩ e.source := by
    apply hβ.continuousAt.preimage_mem_nhds
    exact (hU.inter e.open_source).mem_nhds (hβx.symm ▸ ⟨hx, hxe⟩)
  have hLevel : ((F ∘ e.symm) ∘ (e ∘ β)) =ᶠ[𝓝 t]
      fun _ ↦ (F ∘ e.symm) (e x) := by
    filter_upwards [hV, hβp] with s hs hsβ
    simpa only [comp_apply, e.left_inv hs.2, e.left_inv hxe, hFx'] using (hp (β s) hs).mp hsβ
  have hIndep := linearIndependent_fderiv_norm_sq_of_transverse_level_curve
    (congrArg e hβx)
    ((hF.contDiffAt (e.open_target.mem_nhds (e.map_source hxe))).differentiableAt hn)
    hβdiff hLevel hFreg htrans
  have hG : ContDiffOn ℝ n (fun z : ℂ ↦ ‖z - c‖ ^ 2) e.target :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ : ContDiff ℝ n (fun z : ℂ ↦ ‖z - c‖ ^ 2)).contDiffOn
  obtain ⟨d, R, hR, hxd, hsub, hbox, hcenter, hcoord, hD, hInv, haxes, hGraph, _⟩ :=
    exists_transverse_material_corner_chart Complex.finrank_real_complex hn B hB hpq e hU hx hxe
      hNoThird hF hG hIndep
      (fun z hz ↦ by simpa only [comp_apply, e.left_inv hz.2, e.left_inv hxe, hFx'] using hp z hz)
      (fun z hz ↦ by rw [hGx]; exact hq z hz)
  refine ⟨⟨d, R, hR, hxd, hbox, hcenter, ?_, haxes, hGraph⟩, hsub, hD, hInv⟩
  intro z hz
  simpa only [comp_apply, e.left_inv (hsub hz).2, e.left_inv hxe, hFx', sub_zero, hGx] using hcoord hz

/-- A regular signed level crossed transversely by a material coordinate
circle has a centered box chart. Its components are the signed level and
squared radius themselves, and the other finitely many closed traces are
absent from the chart. The tangent test is evaluated on a real curve of
the signed level, in the chart in which the coordinate circle was chosen. -/
public theorem exists_material_level_circle_crossing
    {ι M : Type*} [Finite ι] [TopologicalSpace M]
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (B : ι → Set M) (hB : ∀ k, IsClosed (B k)) {p q : ι} (hpq : p ≠ q)
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (htarget : Metric.sphere c r ⊆ e.target)
    (hq : B q = e.symm '' Metric.sphere c r) {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) (hxp : x ∈ B p) (hxq : x ∈ B q)
    (hNoThird : ∀ k, k ≠ p → k ≠ q → x ∉ B k)
    (F : M → ℝ) (hF : ContDiffOn ℝ n (F ∘ e.symm) e.target)
    (hFreg : fderiv ℝ (F ∘ e.symm) (e x) ≠ 0)
    (hp : ∀ z ∈ U ∩ e.source, z ∈ B p ↔ F z = 0)
    {β : ℝ → M} {t : ℝ} (hβ : Continuous β) (hβx : β t = x)
    (hβp : ∀ᶠ s in 𝓝 t, β s ∈ B p)
    (hβdiff : DifferentiableAt ℝ (e ∘ β) t)
    (htrans : ⟪e (β t) - c, deriv (e ∘ β) t⟫_ℝ ≠ 0) :
    ∃ d : MaterialLevelCrossing B p q x F (fun z ↦ ‖e z - c‖ ^ 2 - r ^ 2),
      d.chart.source ⊆ U ∩ e.source ∧
        ContDiffOn ℝ n (d.chart ∘ e.symm) (e '' d.chart.source) ∧
        ContDiffOn ℝ n (e ∘ d.chart.symm) d.chart.target := by
  have hxe : x ∈ e.source := by
    rw [hq] at hxq
    obtain ⟨w, hw, rfl⟩ := hxq
    exact e.map_target (htarget hw)
  exact exists_material_level_crossing_of_radial_transversality hn B hB hpq e c hU hx hxe
    hxp hxq (fun z hz ↦ hq.symm ▸ mem_material_circle_iff_sqNorm e c hr.le htarget hz.2)
    hNoThird F hF hFreg hp hβ hβx hβp hβdiff htrans

private theorem material_circle_parameter_mem_sphere (c : ℂ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) : c + r • Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, ← Circle.coe_exp, Circle.norm_coe, mul_one]

/-- At a transverse crossing of two actual coordinate circles, both chart
coordinates are their signed squared radii. Smooth compatibility of the
original charts is used both to find the tangent of the first circle in
the second chart and to prove regularity of the first circle's radius there. -/
public theorem exists_material_circle_circle_crossing
    {ι M : Type*} [Finite ι] [TopologicalSpace M]
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (B : ι → Set M) (hB : ∀ k, IsClosed (B k)) {p q : ι} (hpq : p ≠ q)
    (ep eq : OpenPartialHomeomorph M ℂ) (cp cq : ℂ) {rp rq : ℝ}
    (hrp : 0 < rp) (hrq : 0 < rq)
    (htp : Metric.sphere cp rp ⊆ ep.target) (htq : Metric.sphere cq rq ⊆ eq.target)
    (hp : B p = ep.symm '' Metric.sphere cp rp)
    (hq : B q = eq.symm '' Metric.sphere cq rq)
    (hPQ : ContDiffOn ℝ n (ep.symm.trans eq : ℂ → ℂ) (ep.symm.trans eq).source)
    (hQP : ContDiffOn ℝ n (eq.symm.trans ep : ℂ → ℂ) (eq.symm.trans ep).source)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (hxp : x ∈ B p) (hxq : x ∈ B q)
    (hNoThird : ∀ k, k ≠ p → k ≠ q → x ∉ B k)
    (htrans : ∀ t ∈ Icc (-π) π, materialCoordinateCircle ep cp rp t ∈ B q →
      ⟪eq (materialCoordinateCircle ep cp rp t) - cq,
        deriv (eq ∘ materialCoordinateCircle ep cp rp) t⟫_ℝ ≠ 0) :
    ∃ d : MaterialLevelCrossing B p q x (fun z ↦ ‖ep z - cp‖ ^ 2 - rp ^ 2)
      (fun z ↦ ‖eq z - cq‖ ^ 2 - rq ^ 2),
      d.chart.source ⊆ U ∩ (eq.source ∩ ep.source) ∧
        ContDiffOn ℝ n (d.chart ∘ eq.symm) (eq '' d.chart.source) ∧
        ContDiffOn ℝ n (eq ∘ d.chart.symm) d.chart.target := by
  have hxp' : x ∈ ep.source := by
    obtain ⟨w, hw, rfl⟩ := hp ▸ hxp
    exact ep.map_target (htp hw)
  have hxq' : x ∈ eq.source := by
    obtain ⟨w, hw, rfl⟩ := hq ▸ hxq
    exact eq.map_target (htq hw)
  let a := eq.restrOpen ep.source ep.open_source
  let φ := eq.symm.trans ep
  have hxa : x ∈ a.source := ⟨hxq', hxp'⟩
  have hAt : eq x ∈ φ.source := by
    refine ⟨eq.map_source hxq', ?_⟩
    change eq.symm (eq x) ∈ ep.source
    rwa [eq.left_inv hxq']
  have hφx : φ (eq x) = ep x := by
    change ep (eq.symm (eq x)) = ep x
    rw [eq.left_inv hxq']
  have hAt' : ep x ∈ φ.target := hφx ▸ φ.map_source hAt
  have hDφ : DifferentiableAt ℝ φ (eq x) := (hQP.contDiffAt (φ.open_source.mem_nhds hAt)).differentiableAt hn
  have hDφinv : DifferentiableAt ℝ φ.symm (ep x) :=
    (hPQ.contDiffAt (φ.open_target.mem_nhds hAt')).differentiableAt hn
  have hBij : Bijective (fderiv ℝ φ (eq x)) :=
    bijective_fderiv_symm_of_differentiableAt φ.symm hAt
      (by change DifferentiableAt ℝ φ.symm (φ (eq x)); rwa [hφx]) hDφ
  let F (z : M) := ‖ep z - cp‖ ^ 2 - rp ^ 2
  have hF : ContDiffOn ℝ n (F ∘ a.symm) a.target :=
    ((hQP.sub contDiffOn_const).norm_sq ℝ).sub contDiffOn_const
  have hFreg : fderiv ℝ (F ∘ a.symm) (a x) ≠ 0 := by
    have hDer := ((hDφ.hasFDerivAt.sub_const cp).norm_sq).sub_const (rp ^ 2)
    have hNorm : ‖ep x - cp‖ = rp := by
      obtain ⟨w, hw, rfl⟩ := hp ▸ hxp
      rw [ep.right_inv (htp hw)]
      exact (dist_eq_norm _ _).symm.trans (Metric.mem_sphere.mp hw)
    obtain ⟨v, hv⟩ := hBij.surjective (φ (eq x) - cp)
    intro hzero
    have hzero' := DFunLike.congr_fun (hDer.fderiv.symm.trans hzero) v
    simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply, hv,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, hφx, hNorm, two_smul] at hzero'
    exact (ne_of_gt (show 0 < rp ^ 2 + rp ^ 2 by positivity)) hzero'
  let β := materialCoordinateCircle ep cp rp
  obtain ⟨hβ, _, _, hImage⟩ := materialCoordinateCircle_period ep cp hrp htp
  obtain ⟨t, ht, hβx⟩ : x ∈ β '' Ioc (-π) π := (hImage.trans hp.symm).symm ▸ hxp
  have hβp (s : ℝ) : β s ∈ B p :=
    hp.symm ▸ mem_image_of_mem _ (material_circle_parameter_mem_sphere cp hrp s)
  let w (s : ℝ) := cp + rp • Complex.exp ((s : ℂ) * Complex.I)
  have hwt : w t ∈ (ep.symm.trans eq).source :=
    ⟨htp (material_circle_parameter_mem_sphere cp hrp t), by change β t ∈ eq.source; rwa [hβx]⟩
  have hw : DifferentiableAt ℝ w t := by
    dsimp [w]
    fun_prop
  have hβdiff : DifferentiableAt ℝ (a ∘ β) t :=
    ((hPQ.contDiffAt ((ep.symm.trans eq).open_source.mem_nhds hwt)).differentiableAt hn).comp t hw
  exact exists_material_level_crossing_of_radial_transversality hn B hB hpq a cq hU hx hxa
    hxp hxq (fun z hz ↦ hq.symm ▸ mem_material_circle_iff_sqNorm eq cq hrq.le htq hz.2.1)
    hNoThird F hF hFreg
    (fun z hz ↦ (hp.symm ▸ mem_material_circle_iff_sqNorm ep cp hrp.le htp hz.2.2).trans sub_eq_zero.symm)
    hβ hβx (Filter.Eventually.of_forall hβp) hβdiff
    (htrans t (Ioc_subset_Icc_self ht) (by change β t ∈ B q; rwa [hβx]))

end LeanGeometry.Ilmanen1995
