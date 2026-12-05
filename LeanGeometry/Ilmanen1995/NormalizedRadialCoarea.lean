module

public import LeanGeometry.Ilmanen1995.MaterialRadialCoarea
public import LeanGeometry.Ilmanen1995.CountableAreaScaling
public import LeanGeometry.Ilmanen1995.PartitionFlux
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Coarea on the normalized material annulus

A globally smooth modification of the radial function near the center permits
using the original compatible material atlas. On the transition annulus
both the level sets and the gradient are those of the unmodified radius.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [NormedAddCommGroup E]

/-- Smooth away the radial function near the origin, keeping the squared
radius unchanged above one half. -/
@[expose] public noncomputable def smoothAnnularRadius (x : E) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + (1 - Real.smoothTransition (2 * ‖x‖ ^ 2)) / 2)

private theorem smoothAnnularRadius_radicand_pos (x : E) :
    0 < ‖x‖ ^ 2 + (1 - Real.smoothTransition (2 * ‖x‖ ^ 2)) / 2 := by
  by_cases hx : x = 0
  · subst x
    simp [Real.smoothTransition.zero]
  · have hNorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hθ := Real.smoothTransition.le_one (2 * ‖x‖ ^ 2)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hNorm) (div_nonneg (sub_nonneg.mpr hθ) (by norm_num))

/-- The center-regularized radius is smooth globally. -/
public theorem contDiff_smoothAnnularRadius [InnerProductSpace ℝ E] {n : ℕ∞} :
    ContDiff ℝ n (smoothAnnularRadius : E → ℝ) := by
  have hSq : ContDiff ℝ n (fun x : E ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hTwo : ContDiff ℝ n (fun _ : E ↦ (2 : ℝ)) := contDiff_const
  have hθ := Real.smoothTransition.contDiff.comp (hTwo.mul hSq)
  exact (hSq.add ((contDiff_const.sub hθ).div_const 2)).sqrt
    (fun x ↦ (smoothAnnularRadius_radicand_pos x).ne')

/-- The smoothing leaves the unit exterior unchanged. -/
public theorem smoothAnnularRadius_eq_norm (x : E) (hx : 1 ≤ ‖x‖) :
    smoothAnnularRadius x = ‖x‖ := by
  have hs : 1 ≤ 2 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  simp only [smoothAnnularRadius, Real.smoothTransition.one_of_one_le hs, sub_self, zero_div,
    add_zero, Real.sqrt_sq (norm_nonneg _)]

private theorem smoothAnnularRadius_le_one (x : E) (hx : ‖x‖ ≤ 1) :
    smoothAnnularRadius x ≤ 1 := by
  apply (Real.sqrt_le_iff).2
  refine ⟨zero_le_one, ?_⟩
  change ‖x‖ ^ 2 + (1 - Real.smoothTransition (2 * ‖x‖ ^ 2)) / 2 ≤ (1 : ℝ) ^ 2
  by_cases hs : 1 ≤ 2 * ‖x‖ ^ 2
  · rw [Real.smoothTransition.one_of_one_le hs, sub_self, zero_div, add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  · linarith [Real.smoothTransition.nonneg (2 * ‖x‖ ^ 2), not_le.mp hs]

/-- The closed cuts at radii above one have unchanged material sublevels. -/
public theorem smoothAnnularRadius_le_iff (x : E) {u : ℝ} (hu : 1 ≤ u) :
    smoothAnnularRadius x ≤ u ↔ ‖x‖ ≤ u := by
  by_cases hx : 1 ≤ ‖x‖
  · rw [smoothAnnularRadius_eq_norm x hx]
  · exact iff_of_true ((smoothAnnularRadius_le_one x (not_le.mp hx).le).trans hu)
      ((not_le.mp hx).le.trans hu)

/-- At a radius above one the smoothed and original fibers coincide. -/
public theorem smoothAnnularRadius_eq_iff (x : E) {u : ℝ} (hu : 1 < u) :
    smoothAnnularRadius x = u ↔ ‖x‖ = u := by
  by_cases hx : 1 ≤ ‖x‖
  · rw [smoothAnnularRadius_eq_norm x hx]
  · exact iff_of_false ((smoothAnnularRadius_le_one x (not_le.mp hx).le).trans_lt hu).ne
      ((not_le.mp hx).trans hu).ne

private theorem planeFrame_eq_basis : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
  funext i
  fin_cases i <;> simp

variable [InnerProductSpace ℝ E]

/-- A spatial scalar field has a canonical ambient gradient on the
compatible material atlas. Its overlap identity and continuity use the
actual immersed chart gradient. -/
public theorem exists_continuous_material_gradient [TopologicalSpace M]
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ i, (a i).source) = univ)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (p : ℕ → Plane → M) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : M → E) (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target)
    (hImm : ∀ i z, z ∈ (a i).target → Injective (fderiv ℝ (F ∘ p i) z))
    (f : M → ℝ) (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ p i) (a i).target) :
    ∃ G : M → E, Continuous G ∧ ∀ i z, z ∈ (a i).target →
      G (p i z) = Huisken1990.chartGradient (F ∘ p i) frame (f ∘ p i) z := by
  classical
  have hAnchor (x : M) : ∃ i, x ∈ (a i).source :=
    mem_iUnion.mp (hCover.symm ▸ mem_univ x)
  choose j hj using hAnchor
  let Gchart (i : ℕ) := Huisken1990.chartGradient (F ∘ p i) frame (f ∘ p i)
  let G : M → E := fun x ↦ Gchart (j x) (a (j x) x)
  have hChart (i : ℕ) (x : M) (hx : x ∈ (a i).source) : G x = Gchart i (a i x) := by
    have hz := (a i).map_source hx
    have hN := (a i).open_target.mem_nhds hz
    exact chartGradient_eq_of_material_chart_overlap (a (j x)) (a i) (hInv (j x)) (hInv i)
      (ha (j x) i) (ha i (j x)) ⟨hj x, hx⟩
      (((hF i).differentiableOn (by norm_num)).differentiableAt hN)
      (((hf i).differentiableOn one_ne_zero).differentiableAt hN) (hImm i _ hz)
  refine ⟨G, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro x
    let i := j x
    have hx : x ∈ (a i).source := hj x
    have hz : a i x ∈ (a i).target := (a i).map_source hx
    have hN := (a i).open_target.mem_nhds hz
    have hFz : ContDiffAt ℝ 2 (F ∘ p i) (a i x) := (hF i _ hz).contDiffAt hN
    have hfz : ContDiffAt ℝ 1 (f ∘ p i) (a i x) := (hf i _ hz).contDiffAt hN
    have hv (l : Fin 2) : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ (F ∘ p i) z (frame l)) (a i x) :=
      (hFz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hLi : LinearIndependent ℝ (fun l ↦ fderiv ℝ (F ∘ p i) (a i x) (frame l)) := by
      rw [planeFrame_eq_basis]
      exact (Module.Basis.finTwoProd ℝ).linearIndependent.map' (fderiv ℝ (F ∘ p i) (a i x)).toLinearMap
        (LinearMap.ker_eq_bot.mpr (hImm i _ hz))
    let Uterm (l : Fin 2) (z : Plane) := fderiv ℝ (f ∘ p i) z (frame l) •
      Huisken1990.dualTangent (fun k ↦ fderiv ℝ (F ∘ p i) z (frame k)) l
    have hU (l : Fin 2) : ContinuousAt (Uterm l) (a i x) :=
      ((hfz.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt.smul
        (Huisken1990.contDiffAt_dualTangent hv hLi l).continuousAt
    have hG : ContinuousAt (Gchart i) (a i x) := by
      have hEq : Gchart i = Uterm 0 + Uterm 1 := funext fun z ↦ by
        simp only [Gchart, Huisken1990.chartGradient, Fin.sum_univ_two, Pi.add_apply, Uterm]
      rw [hEq]
      exact (hU 0).add (hU 1)
    apply (hG.comp (((a i).continuousOn x hx).continuousAt ((a i).open_source.mem_nhds hx))).congr
    exact ((a i).open_source.eventually_mem hx).mono fun y hy ↦ (hChart i y hy).symm
  · intro i z hz
    rw [hChart i (p i z) (by rw [hInv i hz]; exact (a i).map_target hz), hInv i hz, (a i).right_inv hz]

private theorem coareaAreaDensity_sub_const (F : Plane → E) (V : Set Plane) (y : E) :
    coareaAreaDensity (fun z ↦ F z - y) V = coareaAreaDensity F V := by
  simp only [coareaAreaDensity, Huisken1990.surfaceDensity, fderiv_sub_const]

/-- Centering and dilating the immersion multiplies every chart's Gram area
by the square of the dilation factor. This is an equality of material
measures and retains any immersion multiplicity. -/
public theorem normalized_gramArea_restrict [MeasurableSpace M]
    (μ : Measure M) (U : Set M) (V : Set Plane) (p : Plane → M) (hp : Measurable p)
    (F : M → E) (hμ : μ.restrict U = (volume.withDensity (coareaAreaDensity (F ∘ p) V)).map p)
    (y : E) (c : ℝ) :
    (ENNReal.ofReal (c ^ 2) • μ).restrict U =
      (volume.withDensity (coareaAreaDensity (fun z ↦ c • (F (p z) - y)) V)).map p := by
  rw [Measure.restrict_smul, hμ, coareaAreaDensity_smul, coareaAreaDensity_sub_const,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, Measure.map_smul _ hp.aemeasurable]
  rfl

/-- The actual radial coarea on the annulus of a dilated and recentered
material immersion. The area on the left is the original Gram measure
times `r⁻²`; the right uses the induced arclength in the normalized
immersion. Both the slice measures and the gradient weight vanish outside
the transition annulus. -/
public theorem exists_normalized_material_radial_coarea
    [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [MeasurableSpace E] [BorelSpace E]
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ i, (a i).source) = univ)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : M → E) (hFM : Measurable F) (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target)
    (hImm : ∀ i z, z ∈ (a i).target → Injective (fderiv ℝ (F ∘ p i) z))
    (μ : Measure M) (hμ : ∀ i, μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i))
    (y : E) {r : ℝ} (hr : 0 < r) :
    let Fr (x : M) := r⁻¹ • (F x - y)
    let ρ (x : M) := ‖F x - y‖ / r
    let μr := ENNReal.ofReal ((r⁻¹) ^ 2) • μ
    ∃ (g : M → ℝ≥0∞) (e : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M)
      (slice : ℝ → Measure M),
      Measurable g ∧
      (∀ i z, z ∈ (a i).target → ρ (p i z) ∈ Ioo 1 2 →
        g (p i z) = ENNReal.ofReal ‖Huisken1990.chartGradient (Fr ∘ p i) frame (ρ ∘ p i) z‖) ∧
      (∀ i, Measurable (q i) ∧ EqOn (q i) (e i).symm (e i).target ∧
        (∀ x ∈ (e i).source, ρ x ∈ Ioo 1 2 → (e i x).1 = ρ x)) ∧
      (∀ i, ContDiffOn ℝ 1 (Fr ∘ q i) (e i).target) ∧
      (∀ i j, ContDiffOn ℝ 1 ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source) ∧
      (∀ i z, z ∈ (e i).target →
        LinearIndependent ℝ (fun l : Fin 2 ↦ fderiv ℝ (Fr ∘ q i) z (frame l))) ∧
      (∀ i u, u ∈ Ioo 1 2 → (slice u).restrict (e i).source =
        (volume.withDensity (fun s ↦ coareaSliceDensity (Fr ∘ q i) (e i).target (u, s))).map
          (fun s ↦ q i (u, s))) ∧
      (∀ u, (slice u).restrict ((⋃ i, (e i).source) ∩ ρ ⁻¹' {u}) = slice u) ∧
      (∀ u, (slice u).restrict (ρ ⁻¹' {u}) = slice u) ∧
      (∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) 2)), ρ ⁻¹' {u} ⊆ ⋃ i, (e i).source) ∧
      (∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) 2)), ∀ x ∈ ρ ⁻¹' {u},
        ∃ i, x ∈ (a i).source ∧ fderiv ℝ (ρ ∘ p i) (a i x) ≠ 0) ∧
      (∀ i, EqOn (Prod.fst ∘ e i) ((smoothAnnularRadius : E → ℝ) ∘ Fr) (e i).source) ∧
      (∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (e j)) ((a i).symm.trans (e j)).source) ∧
      (∀ i j, ContDiffOn ℝ 1 ((e i).symm.trans (a j)) ((e i).symm.trans (a j)).source) ∧
      ∀ w : M → ℝ≥0∞, Measurable w →
        Measurable (fun u ↦ ∫⁻ x, w x ∂slice u) ∧
        (∫⁻ x, w x * g x ∂μr) = ∫⁻ u : ℝ, ∫⁻ x, w x ∂slice u := by
  classical
  intro Fr ρ μr
  let f := (smoothAnnularRadius : E → ℝ) ∘ Fr
  have hFrM : Measurable Fr :=
    (continuous_const.smul (continuous_id.sub continuous_const) :
      Continuous (fun v : E ↦ r⁻¹ • (v - y))).measurable.comp hFM
  have hFr (i : ℕ) : ContDiffOn ℝ 2 (Fr ∘ p i) (a i).target :=
    (contDiffOn_const.smul ((hF i).sub contDiffOn_const))
  have hFrImm (i : ℕ) (z : Plane) (hz : z ∈ (a i).target) :
      Injective (fderiv ℝ (Fr ∘ p i) z) := by
    have hDer : fderiv ℝ (Fr ∘ p i) z = r⁻¹ • fderiv ℝ (F ∘ p i) z := by
      change fderiv ℝ (fun v ↦ r⁻¹ • ((F ∘ p i) v - y)) z = _
      have hd := ((hF i).differentiableOn (by norm_num)).differentiableAt ((a i).open_target.mem_nhds hz)
      rw [fderiv_fun_const_smul (hd.sub_const y), fderiv_sub_const]
    rw [hDer]
    exact (smul_right_injective E (inv_ne_zero hr.ne')).comp (hImm i z hz)
  have hfnorm (x : M) : ‖Fr x‖ = ρ x := by
    dsimp only [Fr, ρ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
  have hfM : Measurable f := (contDiff_smoothAnnularRadius (n := 1)).continuous.measurable.comp hFrM
  have hρM : Measurable ρ := (funext hfnorm) ▸ hFrM.norm
  have hf (i : ℕ) : ContDiffOn ℝ 2 (f ∘ p i) (a i).target :=
    contDiff_smoothAnnularRadius.comp_contDiffOn (hFr i)
  have hfρ (x : M) (hx : 1 ≤ ρ x) : f x = ρ x := by
    change smoothAnnularRadius (Fr x) = ρ x
    rw [smoothAnnularRadius_eq_norm (Fr x) (hfnorm x ▸ hx), hfnorm]
  have hFiberEq (u : ℝ) (hu : 1 < u) : f ⁻¹' {u} = ρ ⁻¹' {u} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    rw [← hfnorm x]
    exact smoothAnnularRadius_eq_iff (Fr x) hu
  have hAnnEq : f ⁻¹' Ioo 1 2 = ρ ⁻¹' Ioo 1 2 := by
    ext x
    constructor
    · intro hx
      have hSame : x ∈ ρ ⁻¹' {f x} := hFiberEq (f x) hx.1 ▸ (show x ∈ f ⁻¹' {f x} from rfl)
      change ρ x ∈ Ioo 1 2
      rw [mem_singleton_iff.mp hSame]
      exact hx
    · intro hx
      change f x ∈ Ioo 1 2
      rw [hfρ x hx.1.le]
      exact hx
  obtain ⟨G, hG, hGChart⟩ := exists_continuous_material_gradient a hCover ha p hInv Fr hFr
    hFrImm f (fun i ↦ (hf i).of_le (by norm_num))
  let wG : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ‖G x‖
  have hwG : Measurable wG := hG.norm.measurable.ennreal_ofReal
  let ar (i : ℕ) := (volume.withDensity (coareaAreaDensity (Fr ∘ p i) (a i).target)).map (p i)
  let ν := Measure.sum fun i ↦ (ar i).restrict (disjointed (fun i ↦ (a i).source) i)
  obtain ⟨hArea, e, q, raw, hCoverReg, hCharts, hProduct, hTrans, hAtoE, hEtoA, hRank, _, hArc, hSupport,
      hAe, hCoarea⟩ := exists_lintegral_coarea_material_atlas_with_smooth_product a hCover ha p hp hInv
      Fr (fun i ↦ (hFr i).of_le (by norm_num)) hFrImm f hfM hf wG hwG
      (fun i z hz ↦ congrArg (fun v : E ↦ ENNReal.ofReal ‖v‖) (hGChart i z hz))
  have hμr (i : ℕ) : μr.restrict (a i).source = ar i := by
    exact normalized_gramArea_restrict μ _ _ (p i) (hp i) F (hμ i) y r⁻¹
  have hΝ : ν = μr := by
    apply measure_eq_of_restrict_countable_cover_eq (fun i ↦ (a i).source)
      (fun i ↦ (a i).open_source.measurableSet)
    · rw [hCover, Measure.restrict_univ]
    · rw [hCover, Measure.restrict_univ]
    · intro i
      exact (hArea i).trans (hμr i).symm
  let J := Ioo (1 : ℝ) 2
  let D := ρ ⁻¹' J
  let g := D.indicator wG
  let slice (u : ℝ) := if u ∈ J then raw u else 0
  have hFirst (i : ℕ) (x : M) (hx : x ∈ (e i).source) (hρx : ρ x ∈ J) :
      (e i x).1 = ρ x := (hCharts i).2.2 hx |>.trans (hfρ x hρx.1.le)
  have hEqNear (i : ℕ) (z : Plane) (hz : z ∈ (a i).target) (hρz : 1 < ρ (p i z)) :
      f ∘ p i =ᶠ[𝓝 z] ρ ∘ p i := by
    have hRhoAt : ContinuousAt (ρ ∘ p i) z := by
      have h := ((hFr i).continuousOn.continuousAt ((a i).open_target.mem_nhds hz)).norm
      exact h.congr (Eventually.of_forall fun v ↦ hfnorm (p i v))
    exact (hRhoAt.eventually (Ioi_mem_nhds hρz)).mono fun v hv ↦ hfρ (p i v) (le_of_lt hv)
  have hGrad (i : ℕ) (z : Plane) (hz : z ∈ (a i).target) (hρz : ρ (p i z) ∈ J) :
      g (p i z) = ENNReal.ofReal ‖Huisken1990.chartGradient (Fr ∘ p i) frame (ρ ∘ p i) z‖ := by
    unfold g
    rw [indicator_of_mem (show p i z ∈ D from hρz)]
    unfold wG
    rw [hGChart i z hz]
    simp only [Huisken1990.chartGradient, (hEqNear i z hz hρz.1).fderiv_eq (𝕜 := ℝ)]
  have hSlice (u : ℝ) : (slice u).restrict ((⋃ i, (e i).source) ∩ ρ ⁻¹' {u}) = slice u := by
    by_cases hu : u ∈ J
    · rw [show slice u = raw u from ite_eq_left hu, hCoverReg, ← hFiberEq u hu.1]
      exact hSupport u
    · simp [slice, hu]
  have hAeCut := ae_restrict_of_ae (s := J) hAe
  have hAeFiber : ∀ᵐ u ∂(volume.restrict J), ρ ⁻¹' {u} ⊆ ⋃ i, (e i).source := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hAeCut] with u hu hReg
    rw [← hFiberEq u hu.1, hCoverReg]
    exact hReg
  have hAeDiff : ∀ᵐ u ∂(volume.restrict J), ∀ x ∈ ρ ⁻¹' {u},
      ∃ i, x ∈ (a i).source ∧ fderiv ℝ (ρ ∘ p i) (a i x) ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hAeCut] with u hu hReg
    intro x hx
    have hfx : x ∈ f ⁻¹' {u} := hFiberEq u hu.1 ▸ hx
    obtain ⟨i, hi, hDer⟩ := hReg hfx
    have hz := (a i).map_source hi
    have hpz : p i (a i x) = x := (hInv i hz).trans ((a i).left_inv hi)
    have hρx : ρ (p i (a i x)) = u := by
      rw [hpz]
      exact mem_singleton_iff.mp hx
    exact ⟨i, hi, (hEqNear i _ hz (hρx.symm ▸ hu.1)).fderiv_eq (𝕜 := ℝ) ▸ hDer⟩
  refine ⟨g, e, q, slice, hwG.indicator (hρM measurableSet_Ioo), hGrad,
    (fun i ↦ ⟨(hCharts i).1, (hCharts i).2.1, hFirst i⟩), hProduct, hTrans, hRank,
    (fun i u hu ↦ by rw [show slice u = raw u from ite_eq_left hu]; exact hArc i u),
    hSlice, ?_, hAeFiber, hAeDiff, (fun i ↦ (hCharts i).2.2), hAtoE, hEtoA, ?_⟩
  · intro u
    exact le_antisymm Measure.restrict_le_self
      ((hSlice u).ge.trans (Measure.restrict_mono inter_subset_right le_rfl))
  intro w hw
  let w' := D.indicator w
  have hw' : Measurable w' := hw.indicator (hρM measurableSet_Ioo)
  obtain ⟨hwM, hInt⟩ := hCoarea w' hw'
  have hRight (u : ℝ) : (∫⁻ x, w' x ∂raw u) = ∫⁻ x, w x ∂slice u := by
    have hRaw : (raw u).restrict (f ⁻¹' {u}) = raw u :=
      le_antisymm Measure.restrict_le_self
        ((hSupport u).ge.trans (Measure.restrict_mono inter_subset_right le_rfl))
    have hAeRaw : ∀ᵐ x ∂raw u, x ∈ f ⁻¹' {u} :=
      hRaw ▸ ae_restrict_mem (hfM (measurableSet_singleton u))
    have hD (x : M) (hx : x ∈ f ⁻¹' {u}) : x ∈ D ↔ u ∈ J := by
      change x ∈ ρ ⁻¹' J ↔ u ∈ J
      rw [← hAnnEq]
      exact (mem_singleton_iff.mp hx) ▸ Iff.rfl
    by_cases hu : u ∈ J
    · rw [show slice u = raw u from ite_eq_left hu]
      exact lintegral_congr_ae (hAeRaw.mono fun x hx ↦ indicator_of_mem ((hD x hx).2 hu) _)
    · rw [show slice u = 0 from ite_eq_right hu, lintegral_zero_measure]
      have hZero : w' =ᵐ[raw u] 0 :=
        hAeRaw.mono fun x hx ↦ indicator_of_notMem (fun h ↦ hu ((hD x hx).1 h)) _
      rw [lintegral_congr_ae hZero, lintegral_zero_fun]
  refine ⟨(funext hRight) ▸ hwM, ?_⟩
  rw [← funext hRight]
  change (∫⁻ x, w' x * wG x ∂ν) = ∫⁻ u, ∫⁻ x, w' x ∂raw u at hInt
  rw [hΝ] at hInt
  rw [← hInt]
  apply lintegral_congr
  intro x
  unfold g w'
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, zero_mul]

end LeanGeometry.Ilmanen1995
