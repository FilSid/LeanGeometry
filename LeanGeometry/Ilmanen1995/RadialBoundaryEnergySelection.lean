module

public import LeanGeometry.Ilmanen1995.CoareaGoodLevelSelection
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
public import LeanGeometry.Ilmanen1995.NormalizedRadialCoarea
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A regular material sphere with small full curvature energy -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scaled_coareaSliceDensity (F : Plane → E) (V : Set Plane)
    (hV : IsOpen V) (hF : ContDiffOn ℝ 1 F V) {R : ℝ} (hR : 0 < R) (y : E) (z : Plane) :
    ENNReal.ofReal R * coareaSliceDensity (fun w ↦ R⁻¹ • (F w - y)) V z =
      coareaSliceDensity F V z := by
  by_cases hz : z ∈ V
  · have hDif := (hF.contDiffAt (hV.mem_nhds hz)).differentiableAt one_ne_zero
    rw [coareaSliceDensity, coareaSliceDensity, indicator_of_mem hz, indicator_of_mem hz,
      fderiv_fun_const_smul (hDif.sub_const y), fderiv_sub_const]
    simp only [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [← ENNReal.ofReal_mul hR.le, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  · simp only [coareaSliceDensity, indicator_of_notMem hz, mul_zero]

set_option maxHeartbeats 1700000 in
/-- An almost-everywhere condition on the normalized radius can be imposed
on the same compact regular sphere selected by the physical curvature
budget. The arclength uses the original position in every chart. -/
public theorem exists_regular_radial_boundary_curvature_lt_of_ae [Nonempty M]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {R : ℝ} (hR : 0 < R)
    {P : ℝ → Prop} (hP : ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) 2)), P u)
    {C : ℝ≥0∞}
    (hEnergy : S.curvatureEnergyMeasure (Metric.ball y (2*R) \ Metric.closedBall y R) < C) :
    let ρ (x : M) := ‖S.position x - y‖ / R
    ∃ u ∈ Ioo (1 : ℝ) 2, P u ∧
      ∃ (e : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M) (arc : Measure M),
        IsCompact (S.position ⁻¹' Metric.sphere y (R*u)) ∧
        (∀ x ∈ S.position ⁻¹' Metric.sphere y (R*u),
          ∃ i, x ∈ (S.charts i).source ∧
            fderiv ℝ (ρ ∘ S.inverse i) (S.charts i x) ≠ 0) ∧
        (S.position ⁻¹' Metric.sphere y (R*u) ⊆ ⋃ i, (e i).source) ∧
        (∀ i, Measurable (q i) ∧ EqOn (q i) (e i).symm (e i).target ∧
          ContDiffOn ℝ 1 (S.position ∘ q i) (e i).target ∧
          ∀ x ∈ (e i).source, ρ x ∈ Ioo 1 2 → (e i x).1 = ρ x) ∧
        (∀ i, arc.restrict (e i).source =
          (volume.withDensity (fun s ↦ coareaSliceDensity (S.position ∘ q i) (e i).target (u,s))).map
            (fun s ↦ q i (u,s))) ∧
        arc.restrict (S.position ⁻¹' Metric.sphere y (R*u)) = arc ∧
        (∫⁻ x, ENNReal.ofReal (S.secondFundamentalSq x) ∂arc) < ENNReal.ofReal R⁻¹ * C := by
  intro ρ
  let J := Ioo (1 : ℝ) 2
  let D := ρ ⁻¹' J
  let B := Metric.ball y (2*R) \ Metric.closedBall y R
  let F := S.position
  let Fr (x : M) := R⁻¹ • (F x - y)
  let μr := ENNReal.ofReal (R⁻¹ ^ 2) • S.area
  have hCover : (⋃ i, (S.charts i).source) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (S.cover x)
  have hFrame : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
    funext i
    fin_cases i <;> simp
  have hImmOfFrame {L : Plane →L[ℝ] E}
      (hL : LinearIndependent ℝ (fun j ↦ L (frame j))) : Injective L := by
    apply LinearMap.injective_of_linearIndependent (f := L.toLinearMap)
    · rw [← (Module.Basis.finTwoProd ℝ).span_eq, ← hFrame]
    · exact hL
  have hImm (i : ℕ) (z : Plane) (hz : z ∈ (S.charts i).target) :
      Injective (fderiv ℝ (F ∘ S.inverse i) z) := hImmOfFrame (S.frameIndependent i z hz)
  obtain ⟨g,e,q,slice,_,hgChart,hCharts,hFq,_,_,hArc,_,hSupport,hAeCover,
      hAeReg,_,_,_,hCoarea⟩ := exists_normalized_material_radial_coarea S.charts hCover
    (fun i j ↦ (S.transitions i j).of_le (by norm_num)) S.inverse S.inverseMeasurable S.inverse_eq
    F S.proper.continuous.measurable S.smooth hImm S.area S.area_chart y hR
  have hρC : Continuous ρ := (S.proper.continuous.sub continuous_const).norm.div_const R
  have hDM : MeasurableSet D := hρC.measurable measurableSet_Ioo
  have hBM : MeasurableSet B := MeasurableSet.diff measurableSet_ball measurableSet_closedBall
  have hFrNorm (x : M) : ‖Fr x‖ = ρ x := by
    change ‖R⁻¹ • (F x - y)‖ = ‖F x - y‖ / R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
  have hAnn : D = F ⁻¹' B := by
    ext x
    change 1 < ‖F x - y‖ / R ∧ ‖F x - y‖ / R < 2 ↔
      F x ∈ Metric.ball y (2*R) \ Metric.closedBall y R
    simp only [Set.mem_sdiff,Metric.mem_ball,Metric.mem_closedBall,not_le,dist_eq_norm,
      lt_div_iff₀ hR, div_lt_iff₀ hR, one_mul, and_comm]
  have hGradLe (x : M) (hx : x ∈ D) : g x ≤ 1 := by
    obtain ⟨i,hi⟩ := S.cover x
    let z := S.charts i x
    have hz := (S.charts i).map_source hi
    have hInv : S.inverse i z = x := (S.inverse_eq i hz).trans ((S.charts i).left_inv hi)
    let G := Fr ∘ S.inverse i
    have hG : ContDiffOn ℝ 2 G (S.charts i).target :=
      contDiffOn_const.smul ((S.smooth i).sub contDiffOn_const)
    have hDiff := (hG.contDiffAt ((S.charts i).open_target.mem_nhds hz)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    have hDz : 0 < ‖G z‖ := by
      rw [show ‖G z‖ = ρ x from (hFrNorm _).trans (congrArg ρ hInv)]
      exact zero_lt_one.trans hx.1
    have hDer : fderiv ℝ G z = R⁻¹ • fderiv ℝ (F ∘ S.inverse i) z := by
      change fderiv ℝ (fun w ↦ R⁻¹ • ((F ∘ S.inverse i) w - y)) z = _
      have hd := ((S.smooth i).contDiffAt ((S.charts i).open_target.mem_nhds hz)).differentiableAt
        (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
      rw [fderiv_fun_const_smul (hd.sub_const y),fderiv_sub_const]
    have hinj : Injective (fderiv ℝ G z) := hDer.symm ▸
      (smul_right_injective E (inv_ne_zero hR.ne')).comp (hImm i z hz)
    have hρz : ρ (S.inverse i z) ∈ J := hInv.symm ▸ hx
    have hEqRho : (fun w ↦ ‖G w‖) = ρ ∘ S.inverse i :=
      funext fun w ↦ hFrNorm (S.inverse i w)
    have hUnit : ‖‖G z‖⁻¹ • G z‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hDz),inv_mul_cancel₀ hDz.ne']
    have hgFormula := hgChart i z hz hρz
    change g (S.inverse i z) =
      ENNReal.ofReal ‖Huisken1990.chartGradient G frame (ρ ∘ S.inverse i) z‖ at hgFormula
    rw [hInv,hFrame,← hEqRho,chartGradient_norm_eq_starProjection _ hDiff
      (norm_ne_zero_iff.mp hDz.ne') hinj] at hgFormula
    rw [hgFormula, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((Submodule.norm_starProjection_apply_le _ _).trans_eq hUnit)
  let A (x : M) := ENNReal.ofReal (S.secondFundamentalSq x)
  let w := D.indicator A
  have hw : Measurable w := S.continuous_secondFundamentalSq.measurable.ennreal_ofReal.indicator hDM
  let K₀ := ENNReal.ofReal (R⁻¹ ^ 2) * C
  have hBudget : (∫⁻ v in J, ∫⁻ x, w x ∂slice v) < K₀ * volume J := by
    have hJ : volume J = 1 := by
      change volume (Ioo (1 : ℝ) 2) = 1
      rw [Real.volume_Ioo]
      norm_num
    rw [hJ,mul_one]
    have hI := (hCoarea w hw).2
    refine (setLIntegral_le_lintegral J _).trans_lt ?_
    rw [← hI]
    have hPoint (x : M) : w x * g x ≤ w x := by
      by_cases hx : x ∈ D
      · exact mul_le_of_le_one_right' (hGradLe x hx)
      · simp only [w,indicator_of_notMem hx,zero_mul,le_refl]
    refine (lintegral_mono hPoint).trans_lt ?_
    change (∫⁻ x, w x ∂μr) < K₀
    rw [lintegral_indicator hDM, hAnn, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      ← S.curvatureEnergyMeasure_apply hBM]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (inv_pos.mpr hR))).ne'
      ENNReal.ofReal_ne_top hEnergy
  obtain ⟨u,hu,⟨huP,huCover,huReg⟩,huEnergy⟩ :=
    exists_lt_of_lintegral_lt_mul_measure_of_ae volume measurableSet_Ioo hBudget (hP.and (hAeCover.and hAeReg))
  have hFiber : ρ ⁻¹' {u} = F ⁻¹' Metric.sphere y (R*u) := by
    ext x
    change ‖F x - y‖ / R = u ↔ dist (F x) y = R*u
    rw [dist_eq_norm,div_eq_iff hR.ne',mul_comm u R]
  let arc := ENNReal.ofReal R • slice u
  have hFqPhysical (i : ℕ) : ContDiffOn ℝ 1 (F ∘ q i) (e i).target := by
    have hEq : F ∘ q i = fun z ↦ R • (Fr ∘ q i) z + y := by
      funext z
      simp [Fr, smul_smul, hR.ne']
    rw [hEq]
    exact (contDiffOn_const.smul (hFq i)).add contDiffOn_const
  refine ⟨u,hu,huP,e,q,arc,S.proper.isCompact_preimage (isCompact_sphere _ _),
    ?_, hFiber ▸ huCover, fun i ↦ ⟨(hCharts i).1,(hCharts i).2.1,hFqPhysical i,(hCharts i).2.2⟩,
    ?_, ?_, ?_⟩
  · rw [← hFiber]
    exact huReg
  · intro i
    have hMeas : Measurable (fun s : ℝ ↦ q i (u,s)) :=
      (hCharts i).1.comp (measurable_const.prodMk measurable_id)
    rw [Measure.restrict_smul,hArc i u hu, ← Measure.map_smul _ hMeas.aemeasurable,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 2
    funext s
    exact scaled_coareaSliceDensity (F ∘ q i) (e i).target (e i).open_target (hFqPhysical i) hR y _
  · rw [← hFiber,Measure.restrict_smul,hSupport]
  · have hAu : (∫⁻ x, A x ∂slice u) = ∫⁻ x, w x ∂slice u := by
      apply lintegral_congr_ae
      have he : ∀ᵐ x ∂slice u, x ∈ ρ ⁻¹' {u} :=
        hSupport u ▸ ae_restrict_mem (hρC.measurable (measurableSet_singleton _))
      filter_upwards [he] with x hx
      have hxD : x ∈ D := by
        change ρ x ∈ J
        rw [show ρ x = u from hx]
        exact hu
      exact (indicator_of_mem hxD A).symm
    change (∫⁻ x, A x ∂arc) < _
    rw [lintegral_smul_measure, smul_eq_mul, hAu]
    have hCoef : ENNReal.ofReal R * ENNReal.ofReal (R⁻¹ ^ 2) = ENNReal.ofReal R⁻¹ := by
      rw [← ENNReal.ofReal_mul hR.le]
      congr 1
      field_simp
    have h := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top huEnergy
    rwa [show K₀ = ENNReal.ofReal (R⁻¹ ^ 2) * C from rfl, ← mul_assoc, hCoef] at h

/-- If a connected part of the material slice crosses a physical annulus
and the full curvature energy of that annulus is strictly below (C),
then a nonempty compact regular sphere in the annulus has boundary
energy strictly below (C/R). The measure in the conclusion has the
actual physical arclength on every regular material chart. -/
public theorem exists_regular_radial_boundary_curvature_lt
    (S : ProperImmersedSurfaceSlice M E) (y : E) {R : ℝ} (hR : 0 < R)
    {K : Set M} (hConn : IsPreconnected K) {m n : M} (hm : m ∈ K) (hn : n ∈ K)
    (hInner : ‖S.position m - y‖ ≤ R) (hOuter : 2*R ≤ ‖S.position n - y‖)
    {C : ℝ≥0∞}
    (hEnergy : S.curvatureEnergyMeasure (Metric.ball y (2*R) \ Metric.closedBall y R) < C) :
    let ρ (x : M) := ‖S.position x - y‖ / R
    ∃ u ∈ Ioo (1 : ℝ) 2,
      ∃ (e : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M) (arc : Measure M),
        IsCompact (S.position ⁻¹' Metric.sphere y (R*u)) ∧
        (S.position ⁻¹' Metric.sphere y (R*u)).Nonempty ∧
        (∀ x ∈ S.position ⁻¹' Metric.sphere y (R*u),
          ∃ i, x ∈ (S.charts i).source ∧
            fderiv ℝ (ρ ∘ S.inverse i) (S.charts i x) ≠ 0) ∧
        (S.position ⁻¹' Metric.sphere y (R*u) ⊆ ⋃ i, (e i).source) ∧
        (∀ i, Measurable (q i) ∧ EqOn (q i) (e i).symm (e i).target ∧
          ContDiffOn ℝ 1 (S.position ∘ q i) (e i).target ∧
          ∀ x ∈ (e i).source, ρ x ∈ Ioo 1 2 → (e i x).1 = ρ x) ∧
        (∀ i, arc.restrict (e i).source =
          (volume.withDensity (fun s ↦ coareaSliceDensity (S.position ∘ q i) (e i).target (u,s))).map
            (fun s ↦ q i (u,s))) ∧
        arc.restrict (S.position ⁻¹' Metric.sphere y (R*u)) = arc ∧
        (∫⁻ x, ENNReal.ofReal (S.secondFundamentalSq x) ∂arc) < ENNReal.ofReal R⁻¹ * C := by
  intro ρ
  let _ : Nonempty M := ⟨m⟩
  let F := S.position
  obtain ⟨u,hu,_,e,q,arc,hCompact,hReg,hCover,hCharts,hArc,hSupport,hEnergy'⟩ :=
    S.exists_regular_radial_boundary_curvature_lt_of_ae y hR
      (P := fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial) hEnergy
  have hρC : Continuous ρ := (S.proper.continuous.sub continuous_const).norm.div_const R
  have hFiber : ρ ⁻¹' {u} = F ⁻¹' Metric.sphere y (R*u) := by
    ext x
    change ‖F x - y‖ / R = u ↔ dist (F x) y = R*u
    rw [dist_eq_norm,div_eq_iff hR.ne',mul_comm u R]
  have hHit : (ρ ⁻¹' {u}).Nonempty := by
    have hρConn := (hConn.image ρ hρC.continuousOn).ordConnected
    have h₁ : ρ m ≤ 1 := (div_le_iff₀ hR).mpr (by simpa using hInner)
    have h₂ : 2 ≤ ρ n := (le_div_iff₀ hR).mpr hOuter
    have hmem : u ∈ ρ '' K :=
      hρConn.out (mem_image_of_mem ρ hm) (mem_image_of_mem ρ hn)
        ⟨h₁.trans hu.1.le,hu.2.le.trans h₂⟩
    obtain ⟨x,_,hx⟩ := hmem
    exact ⟨x,hx⟩
  exact ⟨u,hu,e,q,arc,hCompact,hFiber ▸ hHit,hReg,hCover,hCharts,hArc,hSupport,hEnergy'⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
