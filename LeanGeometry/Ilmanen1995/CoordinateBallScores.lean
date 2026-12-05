module

public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Smooth scores for round coordinate discs

The score is squared Euclidean radius on a reserved coordinate disc and is
constant off a larger disc. The transition region introduces no sublevels or
level components at the radii used for choosing the circles.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

/-- Round coordinates for a product chart. The complex norm is Euclidean
and so its metric balls are round, including when the product norm is a max norm. -/
@[expose] public noncomputable def materialComplexChart {M : Type*} [TopologicalSpace M]
    (a : OpenPartialHomeomorph M Plane) : OpenPartialHomeomorph M ℂ :=
  a.trans Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph

@[simp] public theorem materialComplexChart_source {M : Type*} [TopologicalSpace M]
    (a : OpenPartialHomeomorph M Plane) : (materialComplexChart a).source = a.source := by
  simp [materialComplexChart]

private noncomputable def cappedRadius (b R t : ℝ) : ℝ :=
  let w := Real.smoothTransition ((t-b^2)/(R^2-b^2))
  (1-w)*t + w*R^2

private theorem contDiff_cappedRadius (b R : ℝ) : ContDiff ℝ 2 (cappedRadius b R) := by
  let w (t : ℝ) := Real.smoothTransition ((t-b^2)/(R^2-b^2))
  have hw : ContDiff ℝ 2 w :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ((contDiff_const.sub hw).mul contDiff_id).add (hw.mul contDiff_const)

private theorem cappedRadius_eq_of_le {b R t : ℝ} (h : b^2 < R^2) (ht : t ≤ b^2) :
    cappedRadius b R t = t := by
  unfold cappedRadius
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr h.le))]
  ring

private theorem cappedRadius_eq_of_ge {b R t : ℝ} (h : b^2 < R^2) (ht : R^2 ≤ t) :
    cappedRadius b R t = R^2 := by
  unfold cappedRadius
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith))]
  ring

private theorem lt_cappedRadius_of_lt {b R t : ℝ} (h : b^2 < R^2) (ht : b^2 < t) :
    b^2 < cappedRadius b R t := by
  let w := Real.smoothTransition ((t-b^2)/(R^2-b^2))
  have hw : 0 ≤ w := Real.smoothTransition.nonneg _
  have hw' : w ≤ 1 := Real.smoothTransition.le_one _
  have hmin : b^2 < min t (R^2) := lt_min ht h
  have hLower : min t (R^2) ≤ cappedRadius b R t := by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left t (R^2)) (sub_nonneg.mpr hw')
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right t (R^2)) hw
    change min t (R^2) ≤ (1-w)*t + w*R^2
    linarith [h₁,h₂]
  exact hmin.trans_le hLower

/-- A globally defined score for a round coordinate disc. Its cutoff
flattens the squared radius to the constant R² before leaving the chart. -/
public noncomputable def coordinateBallScore {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (b R : ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ e.source then cappedRadius b R (dist (e x) c ^ 2) else R^2

private theorem contDiff_dist_complex_sq (c : ℂ) :
    ContDiff ℝ 2 (fun z : ℂ ↦ dist z c ^ 2) := by
  have h₁ : ContDiff ℝ 2 (fun z : ℂ ↦ (z-c).re) :=
    Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have h₂ : ContDiff ℝ 2 (fun z : ℂ ↦ (z-c).im) :=
    Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have hEq : (fun z : ℂ ↦ dist z c ^ 2) = fun z ↦
      (z-c).re * (z-c).re + (z-c).im * (z-c).im := by
    funext z
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hEq]
  exact (h₁.mul h₁).add (h₂.mul h₂)

private theorem coordinateBallScore_eq_outside_closedBall
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M ℂ) (c : ℂ)
    {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R) (hT : Metric.closedBall c R ⊆ e.target)
    {x : M} (hx : x ∉ e.symm '' Metric.closedBall c R) :
    coordinateBallScore e c b R x = R^2 := by
  unfold coordinateBallScore
  split_ifs with hxs
  · have hxD : R < dist (e x) c := by
      rw [e.symm_image_eq_source_inter_preimage hT] at hx
      exact lt_of_not_ge (fun h ↦ hx ⟨hxs, h⟩)
    exact cappedRadius_eq_of_ge ((sq_lt_sq₀ hb (hb.trans hbR.le)).mpr hbR)
      ((sq_le_sq₀ (hb.trans hbR.le) dist_nonneg).mpr hxD.le)
  · rfl

private theorem isClosed_material_closedBall
    {M : Type*} [TopologicalSpace M] [T2Space M] (e : OpenPartialHomeomorph M ℂ)
    {c : ℂ} {R : ℝ} (hT : Metric.closedBall c R ⊆ e.target) :
    IsClosed (e.symm '' Metric.closedBall c R) :=
  ((isCompact_closedBall c R).image_of_continuousOn (e.continuousOn_symm.mono hT)).isClosed

/-- The global score agrees with squared radius on the reserved closed
disc and has exactly the claimed open sublevels, closed sublevels, and
level sets throughout the allowed range of radii. -/
public theorem coordinateBallScore_sets
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M ℂ) (c : ℂ)
    {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R) (hT : Metric.closedBall c R ⊆ e.target) :
    let f := coordinateBallScore e c b R
    EqOn f (fun x ↦ dist (e x) c ^ 2) (e.symm '' Metric.closedBall c b) ∧
    EqOn f (fun _ ↦ R^2) (e.symm '' Metric.closedBall c R)ᶜ ∧
    ∀ r ∈ Icc 0 b,
      {x | f x < r^2} = e.symm '' Metric.ball c r ∧
      {x | f x ≤ r^2} = e.symm '' Metric.closedBall c r ∧
      {x | f x = r^2} = e.symm '' Metric.sphere c r := by
  intro f
  have hB : b^2 < R^2 := (sq_lt_sq₀ hb (hb.trans hbR.le)).mpr hbR
  have hBT := (Metric.closedBall_subset_closedBall hbR.le).trans hT
  have hExact (x : M) (hx : x ∈ e.source) (ht : dist (e x) c ≤ b) :
      f x = dist (e x) c ^ 2 := by
    change coordinateBallScore e c b R x = _
    rw [coordinateBallScore, ite_eq_left hx,
      cappedRadius_eq_of_le hB ((sq_le_sq₀ dist_nonneg hb).mpr ht)]
  have hBig (x : M) (hx : x ∈ e.source) (ht : b < dist (e x) c) : b^2 < f x := by
    change _ < coordinateBallScore e c b R x
    rw [coordinateBallScore, ite_eq_left hx]
    exact lt_cappedRadius_of_lt hB ((sq_lt_sq₀ hb dist_nonneg).mpr ht)
  refine ⟨?_,fun _ hx ↦ coordinateBallScore_eq_outside_closedBall e c hb hbR hT hx,?_⟩
  · rw [e.symm_image_eq_source_inter_preimage hBT]
    exact fun x hx ↦ hExact x hx.1 hx.2
  · intro r hr
    have hRT := (Metric.closedBall_subset_closedBall hr.2).trans hBT
    have hrSq : r^2 ≤ b^2 := (sq_le_sq₀ hr.1 hb).mpr hr.2
    have hBall := e.symm_image_eq_source_inter_preimage (Metric.ball_subset_closedBall.trans hRT)
    have hClosed := e.symm_image_eq_source_inter_preimage hRT
    have hSphere := e.symm_image_eq_source_inter_preimage (Metric.sphere_subset_closedBall.trans hRT)
    rw [hBall,hClosed,hSphere]
    have hAll (x : M) :
        (f x < r^2 ↔ x ∈ e.source ∧ dist (e x) c < r) ∧
        (f x ≤ r^2 ↔ x ∈ e.source ∧ dist (e x) c ≤ r) ∧
        (f x = r^2 ↔ x ∈ e.source ∧ dist (e x) c = r) := by
      by_cases hx : x ∈ e.source
      · by_cases ht : dist (e x) c ≤ b
        · rw [hExact x hx ht]
          simp only [hx,true_and,sq_lt_sq₀ dist_nonneg hr.1,sq_le_sq₀ dist_nonneg hr.1,
            sq_eq_sq₀ dist_nonneg hr.1, and_self]
        · have hfr := hrSq.trans_lt (hBig x hx (lt_of_not_ge ht))
          have hdr := hr.2.trans_lt (lt_of_not_ge ht)
          simp [hx,not_lt_of_ge hfr.le,not_le_of_gt hfr,ne_of_gt hfr,
            not_lt_of_ge hdr.le,not_le_of_gt hdr,ne_of_gt hdr]
      · have hfr : r^2 < f x := by
          change _ < coordinateBallScore e c b R x
          rw [coordinateBallScore, ite_eq_right hx]
          exact hrSq.trans_lt hB
        simp [hx,not_lt_of_ge hfr.le,not_le_of_gt hfr,ne_of_gt hfr]
    exact ⟨Set.ext (fun x ↦ (hAll x).1),Set.ext (fun x ↦ (hAll x).2.1),
      Set.ext (fun x ↦ (hAll x).2.2)⟩

/-- Global continuity follows because the chart expression is continuous
on the chart and constant near every point off its source. -/
public theorem continuous_coordinateBallScore
    {M : Type*} [TopologicalSpace M] [T2Space M] (e : OpenPartialHomeomorph M ℂ) (c : ℂ)
    {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R) (hT : Metric.closedBall c R ⊆ e.target) :
    Continuous (coordinateBallScore e c b R) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ e.source
  · have hC' : Continuous (fun z : ℂ ↦ cappedRadius b R (dist z c ^ 2)) :=
      (contDiff_cappedRadius b R).continuous.comp (contDiff_dist_complex_sq c).continuous
    have hC : ContinuousAt (fun y : M ↦ cappedRadius b R (dist (e y) c ^ 2)) x :=
      hC'.continuousAt.comp_of_eq (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)) rfl
    apply hC.congr
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [coordinateBallScore,ite_eq_left hy]
  · have hx' : x ∈ (e.symm '' Metric.closedBall c R)ᶜ := by
      rw [e.symm_image_eq_source_inter_preimage hT]
      exact fun hs ↦ hx hs.1
    apply (continuousAt_const : ContinuousAt (fun _ : M ↦ R^2) x).congr
    filter_upwards [(isClosed_material_closedBall e hT).isOpen_compl.mem_nhds hx'] with y hy
    exact (coordinateBallScore_eq_outside_closedBall e c hb hbR hT hy).symm

/-- The score is C² on any overlapping coordinate chart with a C²
transition. Off the score chart the larger coordinate ball has closed
material image, so the constant value extends smoothly. -/
public theorem contDiffOn_coordinateBallScore_comp_inverse
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M ℂ) (a : OpenPartialHomeomorph M Plane) (c : ℂ)
    {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R) (hT : Metric.closedBall c R ⊆ e.target)
    (hTrans : ContDiffOn ℝ 2 (e ∘ a.symm) (a.symm.trans e).source)
    {p : Plane → M} (hp : EqOn p a.symm a.target) :
    ContDiffOn ℝ 2 (coordinateBallScore e c b R ∘ p) a.target := by
  refine ContDiffOn.congr (f := coordinateBallScore e c b R ∘ a.symm) ?_ ?_
  · intro z hz
    by_cases hx : a.symm z ∈ e.source
    · have hz' : z ∈ (a.symm.trans e).source := ⟨hz,hx⟩
      have hOpen : (a.symm.trans e).source ∈ 𝓝 z := (a.symm.trans e).open_source.mem_nhds hz'
      have hD := (contDiff_dist_complex_sq c).comp_contDiffOn hTrans
      have hC := (contDiff_cappedRadius b R).comp_contDiffOn hD
      apply ContDiffAt.contDiffWithinAt
      apply ((hC z hz').contDiffAt hOpen).congr_of_eventuallyEq
      filter_upwards [hOpen] with y hy
      have hy' : a.symm y ∈ e.source := hy.2
      simp only [comp_apply, coordinateBallScore, ite_eq_left hy']
    · let K := e.symm '' Metric.closedBall c R
      have hClosed : IsClosed K := isClosed_material_closedBall e hT
      have hx' : a.symm z ∈ Kᶜ := by
        rintro ⟨y, hy,heq⟩
        exact hx (heq ▸ e.map_target (hT hy))
      have hNear : ∀ᶠ w in 𝓝 z, a.symm w ∈ Kᶜ :=
        (a.continuousAt_symm hz).preimage_mem_nhds (hClosed.isOpen_compl.mem_nhds hx')
      apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const (c := R^2)).congr_of_eventuallyEq
      filter_upwards [hNear] with y hy
      exact coordinateBallScore_eq_outside_closedBall e c hb hbR hT hy
  · intro z hz
    exact congrArg (coordinateBallScore e c b R) (hp hz)

/-- The coordinate score is C² in every actual chart of a C² material
atlas, using its prescribed total inverse representative on the target. -/
public theorem contDiffOn_coordinateBallScore_materialAtlas
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    (a : ι → OpenPartialHomeomorph M Plane) (p : ι → Plane → M)
    (hp : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (hTrans : ∀ j i, ContDiffOn ℝ 2 ((a j).symm.trans (a i)) ((a j).symm.trans (a i)).source)
    {i : ι} (c : ℂ) {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R)
    (hT : Metric.closedBall c R ⊆ (materialComplexChart (a i)).target) (j : ι) :
    ContDiffOn ℝ 2 (coordinateBallScore (materialComplexChart (a i)) c b R ∘ p j) (a j).target := by
  apply contDiffOn_coordinateBallScore_comp_inverse (materialComplexChart (a i)) (a j) c hb hbR hT
    _ (hp j)
  have hSource : ((a j).symm.trans (materialComplexChart (a i))).source =
      ((a j).symm.trans (a i)).source := by
    simp only [OpenPartialHomeomorph.trans_source,materialComplexChart_source]
  rw [hSource]
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hTrans j i)

/-- A finite family of actual atlas charts supplies smaller round
coordinate discs covering a compact material set. Each disc has a
nonempty window of larger selectable radii and a C² score with the exact
round open and closed sublevels and circle levels in that window. -/
public theorem exists_finite_coordinateBallScore_cover
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    (a : ι → OpenPartialHomeomorph M Plane) (p : ι → Plane → M)
    (hp : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (hTrans : ∀ j i, ContDiffOn ℝ 2 ((a j).symm.trans (a i)) ((a j).symm.trans (a i)).source)
    (hCover : ∀ x, ∃ j, x ∈ (a j).source) {K : Set M} (hK : IsCompact K) :
    ∃ (m : ℕ) (j : Fin m → ι) (c : Fin m → ℂ) (a₀ b R : Fin m → ℝ),
      let e := fun i ↦ materialComplexChart (a (j i))
      let f := fun i ↦ coordinateBallScore (e i) (c i) (b i) (R i)
      (K ⊆ ⋃ i, (e i).symm '' Metric.ball (c i) (a₀ i)) ∧
      ∀ i, 0 < a₀ i ∧ a₀ i < b i ∧ b i < R i ∧
        Metric.closedBall (c i) (R i) ⊆ (e i).target ∧
        Continuous (f i) ∧
        (∀ k, ContDiffOn ℝ 2 (f i ∘ p k) (a k).target) ∧
        EqOn (f i) (fun x ↦ dist (e i x) (c i) ^ 2) ((e i).symm '' Metric.closedBall (c i) (b i)) ∧
        EqOn (f i) (fun _ ↦ R i ^ 2) ((e i).symm '' Metric.closedBall (c i) (R i))ᶜ ∧
        ∀ r ∈ Icc 0 (b i),
          {x | f i x < r^2} = (e i).symm '' Metric.ball (c i) r ∧
          {x | f i x ≤ r^2} = (e i).symm '' Metric.closedBall (c i) r ∧
          {x | f i x = r^2} = (e i).symm '' Metric.sphere (c i) r := by
  classical
  choose idx hIdx using fun x : K ↦ hCover x.val
  let e (x : K) := materialComplexChart (a (idx x))
  let c (x : K) := e x x.val
  have hMem (x : K) : x.val ∈ (e x).source := by simpa [e] using hIdx x
  have hExists (x : K) : ∃ R : ℝ, 0 < R ∧ Metric.closedBall (c x) R ⊆ (e x).target := by
    obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp
      ((e x).open_target.mem_nhds ((e x).map_source (hMem x)))
    exact ⟨d/2,half_pos hd,(Metric.closedBall_subset_ball (half_lt_self hd)).trans hD⟩
  choose R hR hTarget using hExists
  let a₀ (x : K) := R x / 4
  let b (x : K) := R x / 2
  let V (x : K) := (e x).symm '' Metric.ball (c x) (a₀ x)
  have hInner (x : K) : 0 < a₀ x := div_pos (hR x) (by norm_num)
  have hA (x : K) : a₀ x < b x := by dsimp [a₀,b]; linarith [hR x]
  have hB (x : K) : b x < R x := half_lt_self (hR x)
  have hV (x : K) : IsOpen (V x) :=
    (e x).isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall
        ((hA x).trans (hB x)).le).trans (hTarget x)))
  have hxV (x : K) : x.val ∈ V x :=
    ⟨c x,Metric.mem_ball_self (hInner x),(e x).left_inv (hMem x)⟩
  have hCover' : K ⊆ ⋃ x : K, V x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover V hV hCover'
  let m := Fintype.card (↥t)
  let d : Fin m ≃ (↥t) := (Fintype.equivFin _).symm
  let k (i : Fin m) : K := (d i).val
  have hkCover : K ⊆ ⋃ i, V (k i) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨d.symm ⟨y,hy⟩,by simpa only [k,Equiv.apply_symm_apply] using hxy⟩
  refine ⟨m,idx ∘ k,c ∘ k,a₀ ∘ k,b ∘ k,R ∘ k,hkCover,fun i ↦ ?_⟩
  let y := k i
  have hb : 0 ≤ b y := (hInner y).le.trans (hA y).le
  refine ⟨hInner y,hA y,hB y,hTarget y,
    continuous_coordinateBallScore (e y) (c y) hb (hB y) (hTarget y),?_,
    coordinateBallScore_sets (e y) (c y) hb (hB y) (hTarget y)⟩
  exact contDiffOn_coordinateBallScore_materialAtlas a p hp hTrans (c y) hb (hB y) (hTarget y)

end LeanGeometry.Ilmanen1995
