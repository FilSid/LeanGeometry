module

public import LeanGeometry.Ilmanen1995.RegularEdgeSideCorridor
public import LeanGeometry.Ilmanen1995.TransverseCornerCharts
import all LeanGeometry.Ilmanen1995.CrossingVisitTrim -- to evaluate the inset endpoint
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Endpoint seams of inset curves with signed edge collars -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Metric Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

private theorem continuous_affineConnector :
    Continuous (fun x : (Plane × Plane) × ℝ ↦ lineMap x.1.1 x.1.2 x.2) := by
  simp_rw [lineMap_apply_module']
  fun_prop

/-- Near the initial endpoint of an affine connector, a strictly
positive derivative persists uniformly under small changes of both
endpoints. The derivative is tested in the limiting chord direction. -/
public theorem eventually_affineConnector_start_strictMono
    {p q : Plane} {U : Set Plane} (hU : IsOpen U) (hp : p ∈ U)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hout : 0 < fderiv ℝ f p (q-p)) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ᶠ z in 𝓝 (p,q),
        MapsTo (lineMap z.1 z.2) (Icc 0 η) U ∧
        StrictMonoOn (fun t ↦ f (lineMap z.1 z.2 t)) (Icc 0 η) := by
  let F (x : (Plane × Plane) × ℝ) := lineMap x.1.1 x.1.2 x.2
  let O := F ⁻¹' U
  have hO : IsOpen O := hU.preimage continuous_affineConnector
  let g (x : (Plane × Plane) × ℝ) := fderiv ℝ f (F x) (x.1.2-x.1.1)
  have hg : ContinuousOn g O :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).comp continuous_affineConnector.continuousOn
      (fun _ hx ↦ hx)).clm_apply (by fun_prop)
  have hPos := hg.isOpen_inter_preimage hO (isOpen_Ioi (a := (0 : ℝ)))
  have hPt : ((p,q),0) ∈ O ∩ g ⁻¹' Ioi 0 := by
    simpa only [O,F,g,mem_inter_iff,mem_preimage,mem_Ioi,lineMap_apply_zero] using And.intro hp hout
  obtain ⟨A,hA,C,hC,hSub⟩ := mem_nhds_prod_iff.mp (hPos.mem_nhds hPt)
  obtain ⟨w,hw,hBall⟩ := Metric.mem_nhds_iff.mp hC
  let η := min (w/2) (1/2)
  have hη : 0 < η := lt_min (half_pos hw) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨η,hη,hη1,?_⟩
  filter_upwards [hA] with z hz
  have hzPos (t : ℝ) (ht : t ∈ Icc 0 η) : (z,t) ∈ O ∩ g ⁻¹' Ioi 0 := by
    apply hSub
    refine ⟨hz,hBall (Metric.mem_ball.mpr ?_)⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hw)
  have hMap : MapsTo (lineMap z.1 z.2) (Icc 0 η) U := fun t ht ↦ (hzPos t ht).1
  refine ⟨hMap,?_⟩
  have hd (t : ℝ) (ht : t ∈ Icc 0 η) :
      HasDerivAt (fun t ↦ f (lineMap z.1 z.2 t)) (g (z,t)) t := by
    have hfd := ((hf.contDiffAt (hU.mem_nhds (hMap ht))).differentiableAt
      (by simp)).hasFDerivAt
    exact hfd.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  exact strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ g (z,t)) (convex_Icc _ _)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ (hzPos t (interior_subset ht)).2)

/-- Perturbing the two endpoints of a chord preserves containment of
its parametrization on any fixed compact set of parameters in an open
region. -/
public theorem eventually_affineConnector_mapsTo_compact
    {p q : Plane} {K : Set ℝ} (hK : IsCompact K)
    {V : Set Plane} (hV : IsOpen V) (hMap : MapsTo (lineMap p q) K V) :
    ∀ᶠ z in 𝓝 (p,q), MapsTo (lineMap z.1 z.2) K V := by
  apply hK.eventually_forall_of_forall_eventually
  intro t ht
  exact continuous_affineConnector.continuousAt (hV.mem_nhds (hMap ht))

/-- A cutoff can only meet a perturbed chord at its initial endpoint.
Near that endpoint the cutoff coordinate strictly increases. On the
remaining compact portion, openness preserves the original avoidance. -/
public theorem eventually_affineConnector_avoids_cutoff
    {p q : Plane} {U V : Set Plane} (hU : IsOpen U) (hp : p ∈ U)
    (hV : IsOpen V) {f : Plane → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hout : 0 < fderiv ℝ f p (q-p)) {r : ℝ}
    (hBeyond : ∀ z ∈ U, r < f z → z ∈ V)
    (hCore : MapsTo (lineMap p q) (Ioc (0 : ℝ) 1) V) :
    ∀ᶠ z in 𝓝 (p,q), f z.1 = r → MapsTo (lineMap z.1 z.2) (Ioc (0 : ℝ) 1) V := by
  obtain ⟨η,hη,_,hLong⟩ := eventually_affineConnector_start_strictMono hU hp hf hout
  have hMiddle : MapsTo (lineMap p q) (Icc η 1) V :=
    fun t ht ↦ hCore ⟨hη.trans_le ht.1,ht.2⟩
  filter_upwards [hLong,eventually_affineConnector_mapsTo_compact isCompact_Icc hV hMiddle]
    with z hz hRest hCut t ht
  by_cases hEnd : t ≤ η
  · have htI : t ∈ Icc 0 η := ⟨ht.1.le,hEnd⟩
    have hlt := hz.2 (show (0 : ℝ) ∈ Icc 0 η from ⟨le_rfl,hη.le⟩) htI ht.1
    change f (lineMap z.1 z.2 0) < f (lineMap z.1 z.2 t) at hlt
    rw [lineMap_apply_zero,hCut] at hlt
    exact hBeyond _ (hz.1 htI) hlt
  · exact hRest ⟨(lt_of_not_ge hEnd).le,ht.2⟩

/-- The coordinate along a crossing ray, with positive values in its
outgoing direction. The first label selects the axis. -/
@[expose] public def crossingSignedLongitudinal (ray : Bool × Bool) : Plane →L[ℝ] ℝ :=
  let L := if ray.1 then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ
  if ray.2 then L else -L

private def crossingTransverse (axis : Bool) : Plane →L[ℝ] ℝ :=
  if axis then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem crossingLongitudinal_ne_zero_of_axis {ray : Bool × Bool}
    {v : Plane} (hv : v ≠ 0) (hAxis : crossingTransverse ray.1 v = 0) :
    crossingSignedLongitudinal ray v ≠ 0 := by
  rcases ray with ⟨axis,positive⟩
  rcases v with ⟨x,y⟩
  cases axis <;> cases positive <;>
    simp_all [crossingSignedLongitudinal,crossingTransverse,Prod.ext_iff]

/-- A genuine C¹ coordinate change taking the core locally into a
crossing axis has nonzero longitudinal derivative there. When the core
runs outward along the ray, that derivative has positive sign. -/
public theorem crossingSignedLongitudinal_fderiv_pos_of_outward_core
    (e : OpenPartialHomeomorph Plane Plane)
    (he : ContDiffOn ℝ 1 e e.source) (hei : ContDiffOn ℝ 1 e.symm e.target)
    {p q : Plane} (hp : p ∈ e.source) (hpq : p ≠ q) (ray : Bool × Bool)
    (hAxis : ∀ᶠ t in 𝓝 (0 : ℝ), (if ray.1 then (e (lineMap p q t)).1
      else (e (lineMap p q t)).2) = 0)
    (hOut : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      crossingSignedLongitudinal ray (e p) < crossingSignedLongitudinal ray (e (lineMap p q t))) :
    0 < fderiv ℝ (fun z ↦ crossingSignedLongitudinal ray (e z)) p (q-p) := by
  let v := fderiv ℝ e p (q-p)
  let γ (t : ℝ) := e (lineMap p q t)
  let P := crossingSignedLongitudinal ray
  let T := crossingTransverse ray.1
  have heD := ((he.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hγ : HasDerivAt γ v 0 := by
    have hAt : HasFDerivAt (fun z : Plane ↦ e z) (fderiv ℝ e p) (lineMap p q (0 : ℝ)) := by
      simpa only [lineMap_apply_zero] using heD
    exact hAt.comp_hasDerivAt (0 : ℝ) hasDerivAt_lineMap
  have heiD := ((hei.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt
    (by simp)).hasFDerivAt
  have hInvD : HasDerivAt (e.symm ∘ γ) (fderiv ℝ e.symm (e p) v) 0 := by
    have hγ0 : γ 0 = e p := congrArg e (lineMap_apply_zero p q)
    have h := heiD
    rw [← hγ0] at h
    have hd := h.comp_hasDerivAt 0 hγ
    rw [hγ0] at hd
    exact hd
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), lineMap p q t ∈ e.source := by
    apply lineMap_continuous.continuousAt
    simpa only [lineMap_apply_zero] using e.open_source.mem_nhds hp
  have hInvEq : (e.symm ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ lineMap p q t :=
    hNear.mono (fun _ ht ↦ e.left_inv ht)
  have hv : v ≠ 0 := by
    intro hv
    have h := (hInvD.congr_of_eventuallyEq hInvEq.symm).unique hasDerivAt_lineMap
    rw [hv,map_zero] at h
    exact hpq (sub_eq_zero.mp h.symm).symm
  have hTD : HasDerivAt (fun t ↦ T (γ t)) (T v) 0 :=
    T.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hTEq : (fun t ↦ T (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hAxis] with t ht
    cases h : ray.1 <;> simpa [T,γ,crossingTransverse,h] using ht
  have hTv := (hTD.congr_of_eventuallyEq hTEq.symm).unique (hasDerivAt_const 0 (0 : ℝ))
  have hPv : P v ≠ 0 := crossingLongitudinal_ne_zero_of_axis hv hTv
  have hPD : HasDerivAt (fun t ↦ P (γ t)) (P v) 0 :=
    P.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hPos : 0 < P v := by
    by_contra! hNeg
    have hLt : P v < 0 := lt_of_le_of_ne hNeg hPv
    have hSide := (eventually_mem_rectangularChartHalf_of_hasDerivAt hPD hPv
      (by norm_num : (0 : ℝ) < 1)).1
    have hFalse : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [hSide,hOut] with t ht hOut'
      have ht' : P (γ t) - P (γ 0) ∈ Ioo (-1 : ℝ) 0 := by
        simpa [rectangularChartHalf,hLt.not_gt] using ht
      have hOut'' : P (γ 0) < P (γ t) := by
        simpa only [γ,P,lineMap_apply_zero] using hOut'
      exact (sub_pos.mpr hOut'').not_gt ht'.2
    obtain ⟨_,h⟩ := hFalse.exists
    exact h
  change 0 < fderiv ℝ (P ∘ e) p (q-p)
  rw [(P.hasFDerivAt.comp p heD).fderiv]
  exact hPos


/-- The closed material square used to cut back the curves at a crossing. -/
@[expose] public def crossingCutoffSquare {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) (r : ℝ) : Set M :=
  e.symm '' (Icc (-r) r ×ˢ Icc (-r) r)

private theorem crossingCutoff_coordinates {R r : ℝ} (hr : r < R) :
    Icc (-r) r ×ˢ Icc (-r) r ⊆ Ioo (-R) R ×ˢ Ioo (-R) R := by
  have h : Icc (-r) r ⊆ Ioo (-R) R :=
    fun _ hz ↦ ⟨(neg_lt_neg hr).trans_le hz.1,hz.2.trans_lt hr⟩
  exact prod_mono h h

private theorem crossingSignedLongitudinal_le_of_mem_square {r : ℝ} {z : Plane}
    (hz : z ∈ Icc (-r) r ×ˢ Icc (-r) r) (ray : Bool × Bool) :
    crossingSignedLongitudinal ray z ≤ r := by
  rcases ray with ⟨axis,positive⟩
  cases axis <;> cases positive <;> simp [crossingSignedLongitudinal]
  · exact neg_le.mp hz.1.1
  · exact hz.1.2
  · exact neg_le.mp hz.2.1
  · exact hz.2.2

private theorem mem_square_of_crossingLongitudinal {r : ℝ} {z : Plane}
    (hr : 0 ≤ r) (ray : Bool × Bool)
    (hAx : (if ray.1 then z.1 else z.2) = 0)
    (hPos : 0 ≤ crossingSignedLongitudinal ray z)
    (hLe : crossingSignedLongitudinal ray z ≤ r) :
    z ∈ Icc (-r) r ×ˢ Icc (-r) r := by
  rcases ray with ⟨axis,positive⟩
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr,hr⟩
  cases axis <;> cases positive <;> simp [crossingSignedLongitudinal] at hAx hPos hLe
  · exact ⟨⟨neg_le.mp hLe,hPos.trans hr⟩,hAx.symm ▸ h0⟩
  · exact ⟨⟨h0.1.trans hPos,hLe⟩,hAx.symm ▸ h0⟩
  · exact ⟨hAx.symm ▸ h0,⟨neg_le.mp hLe,hPos.trans hr⟩⟩
  · exact ⟨hAx.symm ▸ h0,⟨h0.1.trans hPos,hLe⟩⟩

/-- The entire chord beyond its starting point avoids the closed
crossing square, uniformly over nearby endpoints that start at the
cutoff coordinate. C¹ regularity of the genuine overlapping charts
and the actual core's avoidance and graph trace supply transversality. -/
public theorem eventually_regularEdgeChord_avoids_crossingSquare
    {ι M : Type*} [TopologicalSpace M] [T2Space M]
    {B : ι → Set M} {S : Set M} {Q : ι → Bool → Set M} {v : M} {owner : Bool → ι}
    (e : MaterialGraphCrossingChart B S Q v owner) (d : OpenPartialHomeomorph Plane M)
    {p q : Plane} (hpq : p ≠ q) (ray : Bool × Bool)
    {r : ℝ} (hr : 0 < r) (hrR : r < e.radius)
    (hAt : p ∈ (d.trans e.chart).source)
    (hSmooth : ContDiffOn ℝ 1 (d.trans e.chart) (d.trans e.chart).source)
    (hInv : ContDiffOn ℝ 1 (d.trans e.chart).symm (d.trans e.chart).target)
    (hCut : crossingSignedLongitudinal ray (e.chart (d p)) = r)
    (hGraph : ∀ᶠ t in 𝓝 (0 : ℝ), d (lineMap p q t) ∈ B (owner ray.1))
    (hCore : ∀ t ∈ Ioc (0 : ℝ) 1, lineMap p q t ∈ d.source ∧
      d (lineMap p q t) ∉ crossingCutoffSquare e.chart r) :
    ∀ᶠ z in 𝓝 (p,q), crossingSignedLongitudinal ray (e.chart (d z.1)) = r →
      ∀ t ∈ Ioc (0 : ℝ) 1, lineMap z.1 z.2 t ∈ d.source ∧
        d (lineMap z.1 z.2 t) ∉ crossingCutoffSquare e.chart r := by
  let E := d.trans e.chart
  let K := crossingCutoffSquare e.chart r
  let F (z : Plane) := crossingSignedLongitudinal ray (E z)
  let V := d.source ∩ d ⁻¹' Kᶜ
  have hBox : Icc (-r) r ×ˢ Icc (-r) r ⊆ e.chart.target :=
    e.target_eq.symm ▸ crossingCutoff_coordinates hrR
  have hK : IsClosed K :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (e.chart.continuousOn_symm.mono hBox)).isClosed
  have hV : IsOpen V := d.continuousOn.isOpen_inter_preimage d.open_source hK.isOpen_compl
  have hF : ContDiffOn ℝ 1 F E.source :=
    (crossingSignedLongitudinal ray).contDiff.comp_contDiffOn hSmooth
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), lineMap p q t ∈ E.source := by
    apply lineMap_continuous.continuousAt
    simpa only [lineMap_apply_zero] using E.open_source.mem_nhds hAt
  have hAx : ∀ᶠ t in 𝓝 (0 : ℝ), (if ray.1 then (E (lineMap p q t)).1
      else (E (lineMap p q t)).2) = 0 := by
    filter_upwards [hNear,hGraph] with t ht htB
    have htC : d (lineMap p q t) ∈ e.chart.source := ht.2
    have h := (e.trace ray.1 _ htC).mp htB
    cases hB : ray.1 <;> simpa [E,hB] using h
  have hAtC : F p = r := hCut
  have hF0 : ContinuousAt F (lineMap p q (0 : ℝ)) := by
    simpa only [lineMap_apply_zero] using hF.continuousOn.continuousAt (E.open_source.mem_nhds hAt)
  have hFC : ContinuousAt (fun t ↦ F (lineMap p q t)) (0 : ℝ) :=
    hF0.comp (lineMap_continuous.continuousAt : ContinuousAt (lineMap p q) (0 : ℝ))
  have hPos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < F (lineMap p q t) := by
    have hUC : F (lineMap p q (0 : ℝ)) ∈ Ioi (0 : ℝ) := by
      rw [lineMap_apply_zero,hAtC]
      exact hr
    exact hFC (isOpen_Ioi.mem_nhds hUC)
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Ioc_self
  have hOut : ∀ᶠ t in 𝓝[>] (0 : ℝ), F p < F (lineMap p q t) := by
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,hAx.filter_mono nhdsWithin_le_nhds,
      hPos.filter_mono nhdsWithin_le_nhds,hI] with t ht htAx htPos htI
    rw [hAtC]
    by_contra! hn
    have hq := mem_square_of_crossingLongitudinal hr.le ray htAx htPos.le hn
    have hTC : d (lineMap p q t) ∈ e.chart.source := ht.2
    exact (hCore t htI).2 ⟨E (lineMap p q t),hq,e.chart.left_inv hTC⟩
  have hDer : 0 < fderiv ℝ F p (q-p) :=
    crossingSignedLongitudinal_fderiv_pos_of_outward_core E hSmooth hInv hAt hpq ray hAx hOut
  have hBeyond (z : Plane) (hz : z ∈ E.source) (hzF : r < F z) : z ∈ V := by
    refine ⟨hz.1,?_⟩
    rintro ⟨w,hw,hEq⟩
    have hLong := crossingSignedLongitudinal_le_of_mem_square hw ray
    have hW : E z = w := by
      change e.chart (d z) = w
      rw [← hEq,e.chart.right_inv (hBox hw)]
    exact hzF.not_ge (show F z ≤ r by simpa only [F,hW] using hLong)
  exact eventually_affineConnector_avoids_cutoff E.open_source hAt hV hF hDer hBeyond hCore


private theorem crossingOffsetRayPoint_mem_square {r δ : ℝ}
    (hδ : 0 ≤ δ) (hδr : δ ≤ r) (ray : Bool × Bool) (side : Bool) :
    crossingOffsetRayPoint r δ ray side ∈ Icc (-r) r ×ˢ Icc (-r) r := by
  rw [crossingOffsetRayPoint_eq_coordinates]
  have hCoord (b : Bool) {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
      (if b then s else -s) ∈ Icc (-r) r := by
    cases b
    · exact ⟨neg_le_neg hsr,(neg_nonpos.mpr hs).trans (hδ.trans hδr)⟩
    · exact ⟨(neg_nonpos.mpr (hδ.trans hδr)).trans hs,hsr⟩
  have h1 := hCoord ray.2 (hδ.trans hδr) (le_refl r)
  have h2 := hCoord side hδ hδr
  cases ray.1
  · exact ⟨h1,h2⟩
  · exact ⟨h2,h1⟩

private theorem crossingOffsetRayPoint_longitudinal (r δ : ℝ)
    (ray : Bool × Bool) (side : Bool) :
    crossingSignedLongitudinal ray (crossingOffsetRayPoint r δ ray side) = r := by
  rw [crossingOffsetRayPoint_eq_coordinates]
  rcases ray with ⟨axis,positive⟩
  cases axis <;> cases positive <;> simp [crossingSignedLongitudinal]

/-- In the collar, the actual offset endpoint of a crossing converges
to the chosen core anchor. For small positive offsets it lies on the
original closed square and at the exact longitudinal cutoff coordinate. -/
public theorem crossingOffsetRayPoint_in_regularEdgeCollar
    {ι M : Type*} [TopologicalSpace M]
    {B : ι → Set M} {S : Set M} {Q : ι → Bool → Set M} {v : M} {owner : Bool → ι}
    (e : MaterialGraphCrossingChart B S Q v owner) (d : OpenPartialHomeomorph Plane M)
    {p : Plane} {r : ℝ} (hr : 0 < r) (hrR : r < e.radius) (ray : Bool × Bool) (side : Bool)
    (hp : p ∈ d.source)
    (hAnchor : e.chart.symm (crossingOffsetRayPoint r 0 ray side) = d p) :
    let P (δ : ℝ) := e.chart.symm (crossingOffsetRayPoint r δ ray side)
    let z (δ : ℝ) := d.symm (P δ)
    z 0 = p ∧ ContinuousAt z 0 ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), z δ ∈ d.source ∧ d (z δ) = P δ ∧
        P δ ∈ crossingCutoffSquare e.chart r ∧
        crossingSignedLongitudinal ray (e.chart (d (z δ))) = r := by
  intro P z
  change P 0 = d p at hAnchor
  have hP := (crossingOffsetRayPoint_materialSide_germ e hr hrR ray side).1
  have hStart : z 0 = p := by
    change d.symm (P 0) = p

    rw [hAnchor,d.left_inv hp]
  have hTarget : P 0 ∈ d.target := hAnchor.symm ▸ d.map_source hp
  have hC : ContinuousAt z 0 :=
    (d.continuousOn_symm.continuousAt (d.open_target.mem_nhds hTarget)).comp hP
  have hNear : ∀ᶠ δ in 𝓝 (0 : ℝ), P δ ∈ d.target :=
    hP (d.open_target.mem_nhds hTarget)
  refine ⟨hStart,hC,?_⟩
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT hr] with δ hD hδ
  have hBox := crossingOffsetRayPoint_mem_square hδ.1.le hδ.2.le ray side
  have hSrc : crossingOffsetRayPoint r δ ray side ∈ e.chart.target :=
    e.target_eq.symm ▸ crossingCutoff_coordinates hrR hBox
  have hEq : d (z δ) = P δ := d.right_inv hD
  refine ⟨d.map_target hD,hEq,⟨_,hBox,rfl⟩,?_⟩
  rw [hEq]
  change crossingSignedLongitudinal ray (e.chart
    (e.chart.symm (crossingOffsetRayPoint r δ ray side))) = r
  rw [e.chart.right_inv hSrc]
  exact crossingOffsetRayPoint_longitudinal r δ ray side


private theorem crossingLongitudinal_eq_at_offset_anchor
    {ι M : Type*} [TopologicalSpace M]
    {B : ι → Set M} {S : Set M} {Q : ι → Bool → Set M} {v : M} {owner : Bool → ι}
    (e : MaterialGraphCrossingChart B S Q v owner) {x : M}
    {r : ℝ} (hr : 0 < r) (hrR : r < e.radius) (ray : Bool × Bool) (side : Bool)
    (hx : e.chart.symm (crossingOffsetRayPoint r 0 ray side) = x) :
    crossingSignedLongitudinal ray (e.chart x) = r := by
  have hBox := crossingOffsetRayPoint_mem_square le_rfl hr.le ray side
  have hTarget : crossingOffsetRayPoint r 0 ray side ∈ e.chart.target :=
    e.target_eq.symm ▸ crossingCutoff_coordinates hrR hBox
  rw [← hx,e.chart.right_inv hTarget]
  exact crossingOffsetRayPoint_longitudinal r 0 ray side


/-- Every point of the actual inset segment belongs to its closed
crossing square. -/
public theorem crossingTrim_range_subset_cutoffSquare {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (quad : Bool × Bool) :
    range (fun t : Icc (0 : ℝ) 1 ↦ e.symm (crossingTrimPoint r δ quad t.val)) ⊆
      crossingCutoffSquare e r := by
  rintro _ ⟨t,rfl⟩
  exact mem_image_of_mem _ (crossingTrimPoint_geometry hδ hδr (lt_add_one r) quad t.property).2.1

/-- The offset endpoint on either side of a ray is the first or last
endpoint of the corresponding actual inset segment. -/
public theorem crossingTrimPoint_offset_endpoint (r δ : ℝ) (ray : Bool × Bool) (side : Bool) :
    crossingTrimPoint r δ (crossingChartRayQuadrant ray side) (if ray.1 then 1 else 0) =
      crossingOffsetRayPoint r δ ray side := by
  rw [crossingOffsetRayPoint_eq_coordinates]
  rcases ray with ⟨axis,positive⟩
  cases axis <;> cases positive <;> cases side <;>
    simp [crossingTrimPoint,crossingChartRayQuadrant,signedCoordinate]

private theorem inter_eq_singleton_of_subset {M : Type*} {A B K : Set M} {x : M}
    (h : A ∩ K = {x}) (hBK : B ⊆ K) (hx : x ∈ B) : A ∩ B = {x} := by
  apply Subset.antisymm
  · rw [← h]
    exact inter_subset_inter_right _ hBK
  · have hxA : x ∈ A := (show x ∈ A ∩ K by rw [h]; exact mem_singleton x).1
    exact singleton_subset_iff.mpr ⟨hxA,hx⟩

/-- The proper affine collar segment with the two actual crossing
offset endpoints meets each closed crossing square only at its
corresponding endpoint. The hypotheses concern the original core:
it stays outside the squares after leaving their seam points and
follows each incident trace on the chart overlap. -/
public theorem eventually_regularEdgeConnector_crossingSquare_seams
    {ι M : Type*} [TopologicalSpace M] [T2Space M]
    {B : ι → Set M} {S : Set M} {Q : ι → Bool → Set M} {v₀ v₁ : M} {owner₀ owner₁ : Bool → ι}
    (e₀ : MaterialGraphCrossingChart B S Q v₀ owner₀)
    (e₁ : MaterialGraphCrossingChart B S Q v₁ owner₁)
    (d : OpenPartialHomeomorph Plane M) (ray₀ ray₁ : Bool × Bool) (side : Bool)
    {p q : Plane} (hpq : p ≠ q)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₀R : r₀ < e₀.radius) (hr₁R : r₁ < e₁.radius)
    (hP : p ∈ (d.trans e₀.chart).source) (hQ : q ∈ (d.trans e₁.chart).source)
    (hC₀ : ContDiffOn ℝ 1 (d.trans e₀.chart) (d.trans e₀.chart).source)
    (hI₀ : ContDiffOn ℝ 1 (d.trans e₀.chart).symm (d.trans e₀.chart).target)
    (hC₁ : ContDiffOn ℝ 1 (d.trans e₁.chart) (d.trans e₁.chart).source)
    (hI₁ : ContDiffOn ℝ 1 (d.trans e₁.chart).symm (d.trans e₁.chart).target)
    (hP₀ : e₀.chart.symm (crossingOffsetRayPoint r₀ 0 ray₀ side) = d p)
    (hQ₀ : e₁.chart.symm (crossingOffsetRayPoint r₁ 0 ray₁ side) = d q)
    (hGraph₀ : ∀ᶠ t in 𝓝 (0 : ℝ), d (lineMap p q t) ∈ B (owner₀ ray₀.1))
    (hGraph₁ : ∀ᶠ t in 𝓝 (0 : ℝ), d (lineMap q p t) ∈ B (owner₁ ray₁.1))
    (hCore₀ : ∀ t ∈ Ioc (0 : ℝ) 1, lineMap p q t ∈ d.source ∧
      d (lineMap p q t) ∉ crossingCutoffSquare e₀.chart r₀)
    (hCore₁ : ∀ t ∈ Ioc (0 : ℝ) 1, lineMap q p t ∈ d.source ∧
      d (lineMap q p t) ∉ crossingCutoffSquare e₁.chart r₁) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      let x := e₀.chart.symm (crossingOffsetRayPoint r₀ δ ray₀ side)
      let y := e₁.chart.symm (crossingOffsetRayPoint r₁ δ ray₁ side)
      let A (t : Icc (0 : ℝ) 1) := d (lineMap (d.symm x) (d.symm y) t.val)
      A ⟨0,by simp⟩ = x ∧ A ⟨1,by simp⟩ = y ∧
      Topology.IsClosedEmbedding A ∧ IsProperMap A ∧
      range A ∩ crossingCutoffSquare e₀.chart r₀ = {x} ∧
      range A ∩ crossingCutoffSquare e₁.chart r₁ = {y} ∧
      range A ∩ range (fun t : Icc (0 : ℝ) 1 ↦
        e₀.chart.symm (crossingTrimPoint r₀ δ (crossingChartRayQuadrant ray₀ side) t.val)) = {x} ∧
      range A ∩ range (fun t : Icc (0 : ℝ) 1 ↦
        e₁.chart.symm (crossingTrimPoint r₁ δ (crossingChartRayQuadrant ray₁ side) t.val)) = {y} := by
  let x (δ : ℝ) := e₀.chart.symm (crossingOffsetRayPoint r₀ δ ray₀ side)
  let y (δ : ℝ) := e₁.chart.symm (crossingOffsetRayPoint r₁ δ ray₁ side)
  let z (δ : ℝ) := d.symm (x δ)
  let w (δ : ℝ) := d.symm (y δ)
  obtain ⟨hz₀,hzC,hzN⟩ := crossingOffsetRayPoint_in_regularEdgeCollar e₀ d hr₀ hr₀R
    ray₀ side hP.1 hP₀
  obtain ⟨hw₀,hwC,hwN⟩ := crossingOffsetRayPoint_in_regularEdgeCollar e₁ d hr₁ hr₁R
    ray₁ side hQ.1 hQ₀
  change z 0 = p at hz₀
  change w 0 = q at hw₀
  have hZW : Tendsto (fun δ ↦ (z δ,w δ)) (𝓝[>] (0 : ℝ)) (𝓝 (p,q)) := by
    have hT : ContinuousAt (fun δ ↦ (z δ,w δ)) (0 : ℝ) := hzC.prodMk hwC
    simpa only [hz₀,hw₀] using hT.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hWZ : Tendsto (fun δ ↦ (w δ,z δ)) (𝓝[>] (0 : ℝ)) (𝓝 (q,p)) := by
    have hT : ContinuousAt (fun δ ↦ (w δ,z δ)) (0 : ℝ) := hwC.prodMk hzC
    simpa only [hz₀,hw₀] using hT.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hAvoid₀ := eventually_regularEdgeChord_avoids_crossingSquare e₀ d hpq ray₀ hr₀ hr₀R hP hC₀ hI₀
    (crossingLongitudinal_eq_at_offset_anchor e₀ hr₀ hr₀R ray₀ side hP₀) hGraph₀ hCore₀
  have hAvoid₁ := eventually_regularEdgeChord_avoids_crossingSquare e₁ d hpq.symm ray₁ hr₁ hr₁R hQ hC₁ hI₁
    (crossingLongitudinal_eq_at_offset_anchor e₁ hr₁ hr₁R ray₁ side hQ₀) hGraph₁ hCore₁
  have hNe : ∀ᶠ δ in 𝓝[>] (0 : ℝ), z δ ≠ w δ :=
    hZW.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hpq)
  filter_upwards [hzN,hwN,hZW.eventually hAvoid₀,hWZ.eventually hAvoid₁,hNe,
    Ioo_mem_nhdsGT hr₀,Ioo_mem_nhdsGT hr₁] with δ hz hw ha₀ ha₁ hne hδ₀ hδ₁
  have hAv₀ := ha₀ hz.2.2.2
  have hAv₁ := ha₁ hw.2.2.2
  let A (t : Icc (0 : ℝ) 1) := d (lineMap (z δ) (w δ) t.val)
  have hIn (t : Icc (0 : ℝ) 1) : lineMap (z δ) (w δ) t.val ∈ d.source := by
    rcases t.property.1.eq_or_lt with ht | ht
    · simp only [← ht,lineMap_apply_zero]
      exact hz.1
    · exact (hAv₀ _ ⟨ht,t.property.2⟩).1
  have hLeft : A ⟨0,by simp⟩ = x δ := by simpa only [A,lineMap_apply_zero] using hz.2.1
  have hRight : A ⟨1,by simp⟩ = y δ := by simpa only [A,lineMap_apply_one] using hw.2.1
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hA : Continuous A := d.continuousOn.comp_continuous
    (lineMap_continuous.comp continuous_subtype_val) hIn
  have hEmb : Topology.IsClosedEmbedding A := hA.isClosedEmbedding (fun s t hh ↦
    Subtype.ext (lineMap_injective ℝ hne (d.injOn (hIn s) (hIn t) hh)))
  have hSeam₀ : range A ∩ crossingCutoffSquare e₀.chart r₀ = {x δ} := by
    ext a
    constructor
    · rintro ⟨⟨t,rfl⟩,ht⟩
      have h := t.property.1.eq_or_lt
      have ht0 : (t : ℝ) = 0 :=
        (h.resolve_right (fun hpos ↦ (hAv₀ _ ⟨hpos,t.property.2⟩).2 ht)).symm
      have hte : t = ⟨0,by simp⟩ := Subtype.ext ht0
      exact hte.symm ▸ mem_singleton_iff.mpr hLeft
    · rintro rfl
      exact ⟨⟨⟨0,by simp⟩,hLeft⟩,hz.2.2.1⟩
  have hSeam₁ : range A ∩ crossingCutoffSquare e₁.chart r₁ = {y δ} := by
    ext a
    constructor
    · rintro ⟨⟨t,rfl⟩,ht⟩
      have ht1 : (t : ℝ) = 1 := t.property.2.eq_or_lt.resolve_right (fun ht1 ↦ by
        have hT : 1-t.val ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht1,sub_le_self _ t.property.1⟩
        have hEq : lineMap (w δ) (z δ) (1-t.val) = lineMap (z δ) (w δ) t.val := by
          rw [← lineMap_apply_one_sub,sub_sub_cancel]
        exact (hAv₁ _ hT).2 (hEq.symm ▸ ht))
      have hte : t = ⟨1,by simp⟩ := Subtype.ext ht1
      exact hte.symm ▸ mem_singleton_iff.mpr hRight
    · rintro rfl
      exact ⟨⟨⟨1,by simp⟩,hRight⟩,hw.2.2.1⟩

  refine ⟨hLeft,hRight,hEmb,hEmb.isProperMap,hSeam₀,hSeam₁,?_,?_⟩
  · apply inter_eq_singleton_of_subset hSeam₀
      (crossingTrim_range_subset_cutoffSquare e₀.chart hδ₀.1 hδ₀.2 _)
    refine ⟨⟨if ray₀.1 then 1 else 0,by split <;> simp⟩,?_⟩
    exact congrArg e₀.chart.symm (crossingTrimPoint_offset_endpoint r₀ δ ray₀ side)
  · apply inter_eq_singleton_of_subset hSeam₁
      (crossingTrim_range_subset_cutoffSquare e₁.chart hδ₁.1 hδ₁.2 _)
    refine ⟨⟨if ray₁.1 then 1 else 0,by split <;> simp⟩,?_⟩
    exact congrArg e₁.chart.symm (crossingTrimPoint_offset_endpoint r₁ δ ray₁ side)


/-- The very same affine segment used for the two exact crossing seams
stays inside the signed collar when its ends choose the same physical
edge and side. Thus seam and incidence conclusions can be used together. -/
public theorem eventually_regularEdgeConnector_crossingSquare_signed_range
    {ι M : Type*} [TopologicalSpace M]
    {B : ι → Set M} {S : Set M} {Q : ι → Bool → Set M} {v₀ v₁ : M} {owner₀ owner₁ : Bool → ι}
    (e₀ : MaterialGraphCrossingChart B S Q v₀ owner₀)
    (e₁ : MaterialGraphCrossingChart B S Q v₁ owner₁)
    (d : OpenPartialHomeomorph Plane M) (ray₀ ray₁ : Bool × Bool) (side : Bool)
    (hOwner : owner₀ ray₀.1 = owner₁ ray₁.1)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₀R : r₀ < e₀.radius) (hr₁R : r₁ < e₁.radius)
    {l a b u ε : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hε : 0 < ε)
    (hS : Icc l u ×ˢ Icc (-ε) ε ⊆ d.source)
    (hSign : ∀ z ∈ Icc l u ×ˢ Icc (-ε) ε,
      d z ∈ Q (owner₀ ray₀.1) side ↔ if side then 0 < z.2 else z.2 < 0)
    (hP₀ : e₀.chart.symm (crossingOffsetRayPoint r₀ 0 ray₀ side) = d (a,0))
    (hQ₀ : e₁.chart.symm (crossingOffsetRayPoint r₁ 0 ray₁ side) = d (b,0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      let x := e₀.chart.symm (crossingOffsetRayPoint r₀ δ ray₀ side)
      let y := e₁.chart.symm (crossingOffsetRayPoint r₁ δ ray₁ side)
      let A (t : Icc (0 : ℝ) 1) := d (lineMap (d.symm x) (d.symm y) t.val)
      range A ⊆ d '' (Icc l u ×ˢ regularEdgeOffsetSide ε side) := by
  let x (δ : ℝ) := e₀.chart.symm (crossingOffsetRayPoint r₀ δ ray₀ side)
  let y (δ : ℝ) := e₁.chart.symm (crossingOffsetRayPoint r₁ δ ray₁ side)
  let z (δ : ℝ) := d.symm (x δ)
  let w (δ : ℝ) := d.symm (y δ)
  let R := Ioo l u ×ˢ Ioo (-ε) ε
  have hR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hSub : R ⊆ Icc l u ×ˢ Icc (-ε) ε := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have haR : (a,0) ∈ R := ⟨ha,neg_lt_zero.mpr hε,hε⟩
  have hbR : (b,0) ∈ R := ⟨hb,neg_lt_zero.mpr hε,hε⟩
  obtain ⟨hz₀,hzC,hzN⟩ := crossingOffsetRayPoint_in_regularEdgeCollar e₀ d hr₀ hr₀R
    ray₀ side (hS (hSub haR)) hP₀
  obtain ⟨hw₀,hwC,hwN⟩ := crossingOffsetRayPoint_in_regularEdgeCollar e₁ d hr₁ hr₁R
    ray₁ side (hS (hSub hbR)) hQ₀
  change z 0 = (a,0) at hz₀
  change w 0 = (b,0) at hw₀
  have hzR₀ : z 0 ∈ R := hz₀.symm ▸ haR
  have hwR₀ : w 0 ∈ R := hw₀.symm ▸ hbR
  have hzR : ∀ᶠ δ in 𝓝 (0 : ℝ), z δ ∈ R := hzC (hR.mem_nhds hzR₀)
  have hwR : ∀ᶠ δ in 𝓝 (0 : ℝ), w δ ∈ R := hwC (hR.mem_nhds hwR₀)
  have hxP := (crossingOffsetRayPoint_materialSide_germ e₀ hr₀ hr₀R ray₀ side).2
  have hyP := (crossingOffsetRayPoint_materialSide_germ e₁ hr₁ hr₁R ray₁ side).2
  filter_upwards [hzR.filter_mono nhdsWithin_le_nhds,hwR.filter_mono nhdsWithin_le_nhds,
    hzN,hwN,hxP,hyP] with δ hz hw hzN' hwN' hx hy
  have hSide (k : Plane) (hk : k ∈ R) (hQ : d k ∈ Q (owner₀ ray₀.1) side) :
      k ∈ Icc l u ×ˢ regularEdgeOffsetSide ε side := by
    have hs := (hSign k (hSub hk)).mp hQ
    refine ⟨(hSub hk).1,?_⟩
    cases side
    · exact ⟨hk.2.1,hs⟩
    · exact ⟨hs,hk.2.2⟩
  have hzQ := hSide (z δ) hz (hzN'.2.1.symm ▸ hx)
  have hwQ := hSide (w δ) hw (hwN'.2.1.symm ▸ hOwner.symm ▸ hy)
  have hC : Convex ℝ (regularEdgeOffsetSide ε side) := by
    cases side <;> exact convex_Ioo _ _
  change range (fun t : Icc (0 : ℝ) 1 ↦ d (lineMap (z δ) (w δ) t.val)) ⊆
    d '' (Icc l u ×ˢ regularEdgeOffsetSide ε side)
  rintro _ ⟨t,rfl⟩
  exact mem_image_of_mem _ (((convex_Icc l u).prod hC).lineMap_mem hzQ hwQ t.property)

end LeanGeometry.Ilmanen1995
