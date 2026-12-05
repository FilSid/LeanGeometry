module

public import LeanGeometry.Ilmanen1995.PlanarImmersedGaussBonnet
import all LeanGeometry.Ilmanen1995.PositiveMovingFrame
import Mathlib.Analysis.Normed.Module.FiniteDimension
import LeanGeometry.Ilmanen1995.LocalTriangleFamily
import LeanGeometry.Ilmanen1995.MaterialGaussianCurvature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Localizing the canonical frame of an immersed triangle -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal Topology
open LeanGeometry.Huisken1990 (surfaceDensity)

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → Plane)
local notation "Δ" => standardCoordinateTriangle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a compact subset of an open (C^3) chart, full rank is needed
only on the compact set. A smaller open neighborhood carries global
smooth extensions of the map and its canonical positive Gram–Schmidt
fields. Both extensions agree on this neighborhood, preserving their
germs even at every point of the compact set's boundary. -/
public theorem exists_global_canonical_chartFrame_extension
    {F : Plane → E} {U K : Set Plane} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ K, Injective (fderiv ℝ F x)) :
    ∃ (G : Plane → E) (P : Fin 2 → Plane → Plane) (b : Plane → Module.Basis (Fin 2) ℝ Plane)
      (V : Set Plane), ContDiff ℝ 3 G ∧ (∀ i, ContDiff ℝ 2 (P i)) ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn G F V ∧
      (∀ i, EqOn (P i) (chartGramSchmidtFrame F i) V) ∧
      ∀ x ∈ V, Injective (fderiv ℝ G x) ∧ (∀ i, P i x = b x i) ∧
        Orthonormal ℝ (fun i ↦ fderiv ℝ G x (P i x)) ∧ 0 < (b x).det std := by
  classical
  let O : Set Plane := U ∩ (fderiv ℝ F) ⁻¹' {D : Plane →L[ℝ] E | Injective D}
  have hO : IsOpen O := (hF.continuousOn_fderiv_of_isOpen hU (by decide)).isOpen_inter_preimage
    hU ContinuousLinearMap.isOpen_injective
  have hKO : K ⊆ O := fun x hx ↦ ⟨hKU hx,hImm x hx⟩
  have hDO (x : Plane) (hx : x ∈ O) : Injective (fderiv ℝ F x) := hx.2
  have hFO : ContDiffOn ℝ 3 F O := hF.mono inter_subset_left
  have hFrame (i : Fin 2) : ContDiffOn ℝ 2 (chartGramSchmidtFrame F i) O :=
    contDiffOn_chartGramSchmidtFrame hO hFO hDO i
  have hBasis (x : Plane) (hx : x ∈ O) :
      LinearIndependent ℝ (fun i ↦ chartGramSchmidtFrame F i x) :=
    (orthonormal_chartGramSchmidtFrame (hDO x hx)).linearIndependent.of_comp (fderiv ℝ F x).toLinearMap
  have hDim : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by
    simp [Module.finrank_prod]
  let b (x : Plane) : Module.Basis (Fin 2) ℝ Plane :=
    if hx : x ∈ O then basisOfLinearIndependentOfCardEqFinrank (hBasis x hx) hDim else std
  have hEqb (x : Plane) (hx : x ∈ O) : (b x : Fin 2 → Plane) = fun i ↦ chartGramSchmidtFrame F i x := by
    simp [b,hx,coe_basisOfLinearIndependentOfCardEqFinrank]
  obtain ⟨V,hV,hKV,hVclO,hVc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨W,hW,hVW,hWO,_⟩ := exists_open_between_and_isCompact_closure hVc hO hVclO
  obtain ⟨χ,hχ,_,hχSupp,hχOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 3) hW isClosed_closure hVW
  have hSupp : tsupport χ ⊆ O := by rwa [tsupport,hχSupp]
  have hVO : V ⊆ O := subset_closure.trans hVclO
  let G (x : Plane) := χ x • F x
  let P (i : Fin 2) (x : Plane) := χ x • chartGramSchmidtFrame F i x
  have hOne (x : Plane) (hx : x ∈ V) : χ x = 1 := (hχOne x).mp (subset_closure hx)
  have hGF : EqOn G F V := fun x hx ↦ by simp only [G,hOne x hx,one_smul]
  have hPF (i : Fin 2) : EqOn (P i) (chartGramSchmidtFrame F i) V := fun x hx ↦ by
    simp only [P,hOne x hx,one_smul]
  have hP (i : Fin 2) : ContDiff ℝ 2 (P i) :=
    contDiff_smul_of_chart_support hO (hχ.of_le (by decide)) hSupp (hFrame i)
  refine ⟨G,P,b,V,contDiff_smul_of_chart_support hO hχ hSupp hFO,
    hP,hV,hKV,hVO.trans inter_subset_left,hGF,hPF,?_⟩
  intro x hx
  have hxo := hVO hx
  have hNear : G =ᶠ[𝓝 x] F := (hV.eventually_mem hx).mono fun _ hy ↦ hGF hy
  have hD : fderiv ℝ G x = fderiv ℝ F x := hNear.fderiv_eq
  have hBpos : 0 < (std).det (b x) := hEqb x hxo ▸ det_chartGramSchmidtFrame_pos (hDO x hxo)
  have hMul : (std).det (b x) * (b x).det std = 1 := by
    rw [Module.Basis.det_mul_det,Module.Basis.det_self]
  refine ⟨hD.symm ▸ hDO x hxo,fun i ↦ (hPF i hx).trans (congrFun (hEqb x hxo) i).symm, ?_,?_⟩
  · simpa only [hD,hPF _ hx] using orthonormal_chartGramSchmidtFrame (hDO x hxo)
  · exact pos_of_mul_pos_right (hMul ▸ zero_lt_one) hBpos.le

/-- Gauss–Bonnet for the actual immersed triangle. The two maps need
smoothness only on open neighborhoods of the closed triangle and its
material image. Full rank is required only on the physical image, and
the corner angles and edge conormals use the original maps. -/
public theorem integral_gaussBonnet_localImmersedTriangle [FiniteDimensional ℝ E]
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    {q : Plane → Plane} {W : Set Plane} (hW : IsOpen W) (hΔW : Δ ⊆ W)
    (hq : ContDiffOn ℝ 2 q W) (hqInj : InjOn q Δ) (hqU : MapsTo q Δ U)
    (hImm : ∀ x ∈ q '' Δ, Injective (fderiv ℝ F x))
    (hPos : ∀ z ∈ Δ, 0 < (std).det (fun j ↦ fderiv ℝ q z (frame j))) :
    let edge := fun i : Fin 3 ↦ q ∘ coordinateTriangleEdge i
    let γ := fun i ↦ F ∘ edge i
    (∫ z in q '' Δ, planarImmersionGaussCurvature F z
      ∂volume.withDensity (coareaAreaDensity F U)) +
      (∑ i, ∫ t in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (γ i) (planarImmersionPathConormal F (edge i)) t) +
      (∑ i : Fin 3, (Real.pi - InnerProductGeometry.angle (-(deriv (γ i) 1))
        (deriv (γ (i+1)) 0))) = 2 * Real.pi := by
  intro edge γ
  let K := q '' Δ
  have hK : IsCompact K := isCompact_standardCoordinateTriangle.image_of_continuousOn
    (hq.continuousOn.mono hΔW)
  obtain ⟨G,P,b,V,hG,hP,hV,hKV,_,hGF,hPF,hFrame⟩ :=
    exists_global_canonical_chartFrame_extension hU hK hqU.image_subset hF hImm
  obtain ⟨Q,hQ,hQnear⟩ := exists_contDiff_extension_near_standardTriangle hW hΔW hq
  have hQeq : EqOn Q q Δ := fun z hz ↦ (hQnear z hz).eq_of_nhds
  have hQK : Q '' Δ = K := hQeq.image_eq
  have hGK (z : Plane) (hz : z ∈ K) : G =ᶠ[𝓝 z] F := by
    filter_upwards [hV.mem_nhds (hKV hz)] with w hw
    exact hGF hw
  have hPx (z : Plane) (hz : z ∈ Q '' Δ) : ∀ i, P i z = b z i :=
    (hFrame z (hKV (hQK ▸ hz))).2.1
  have hOrt (z : Plane) (hz : z ∈ Q '' Δ) :
      ∀ᶠ w in 𝓝 z, Orthonormal ℝ (fun i ↦ fderiv ℝ G w (P i w)) := by
    filter_upwards [hV.mem_nhds (hKV (hQK ▸ hz))] with w hw
    exact (hFrame w hw).2.2.1
  have hOr (z : Plane) (hz : z ∈ Δ) :
      0 < (b (Q z)).det (fun j ↦ fderiv ℝ Q z (frame j)) := by
    let v := fun j ↦ fderiv ℝ Q z (frame j)
    have he : (b (Q z)).det v = (b (Q z)).det std * (std).det v := by
      simpa only [smul_apply, smul_eq_mul] using
        DFunLike.congr_fun ((b (Q z)).det.eq_smul_basis_det std) v
    change 0 < (b (Q z)).det v
    rw [he]
    refine mul_pos (hFrame (Q z) (hKV (hQK ▸ mem_image_of_mem Q hz))).2.2.2 ?_
    simpa only [v,(hQnear z hz).fderiv_eq] using hPos z hz
  have hGB := integral_gaussBonnet_curvedTriangle hG b P hP Q hQ (hqInj.congr hQeq.symm)
    hPx hOrt hOr
  let edgeQ := fun i : Fin 3 ↦ Q ∘ coordinateTriangleEdge i
  let γQ := fun i ↦ G ∘ edgeQ i
  let normalQ (i : Fin 3) := orientedEdgeConormal (γQ i)
    ((fun z ↦ fderiv ℝ G z (P 0 z)) ∘ edgeQ i)
    ((fun z ↦ fderiv ℝ G z (P 1 z)) ∘ edgeQ i)
  have hGerm (i : Fin 3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γQ i =ᶠ[𝓝 t] γ i := by
    have hz := coordinateTriangleEdge_mem i ht
    have he : edgeQ i =ᶠ[𝓝 t] edge i :=
      (hQnear _ hz).comp_tendsto (contDiff_coordinateTriangleEdge i).continuous.continuousAt.tendsto
    have hNear := hGK (edgeQ i t) (hQK ▸ mem_image_of_mem Q hz)
    have hEdgeCont : Continuous (edgeQ i) := hQ.continuous.comp (contDiff_coordinateTriangleEdge i).continuous
    exact (hNear.comp_tendsto hEdgeCont.continuousAt.tendsto).trans (he.fun_comp F)
  have hArc (i : Fin 3) :
      (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (γQ i) (normalQ i) t) =
        ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (γ i) (planarImmersionPathConormal F (edge i)) t := by
    apply integral_signedGeodesicEdgeDensity_congr
    · exact fun t ht ↦ (hGerm i t ht).eq_of_nhds
    · intro t ht
      have hz := coordinateTriangleEdge_mem i ht
      have he : edgeQ i t = edge i t := hQeq hz
      have hx : edge i t ∈ V := hKV (mem_image_of_mem q hz)
      have hD := (hGK (edge i t) (mem_image_of_mem q hz)).fderiv_eq (𝕜 := ℝ)
      simp only [normalQ,planarImmersionPathConormal,orientedEdgeConormal,comp_apply,
        (hGerm i t ht).deriv_eq,hD,hPF 0 hx,hPF 1 hx,he,γ]
  have hArea :
      (∫ z in Q '' Δ, chartCurvatureNumerator (inducedChartMetric G) z (b z) * surfaceDensity G frame z) =
        ∫ z in K, planarImmersionGaussCurvature F z ∂volume.withDensity (coareaAreaDensity F U) := by
    have hKm := hK.isClosed.measurableSet
    have hMeas := measurable_coareaAreaDensity hU (hF.of_le (by decide))
    have hFin : ∀ᵐ z ∂(volume : Measure Plane).restrict K, coareaAreaDensity F U z < ⊤ := by
      filter_upwards [ae_restrict_mem hKm] with z hz
      rw [coareaAreaDensity,indicator_of_mem (hqU.image_subset hz)]
      exact ENNReal.ofReal_lt_top
    rw [hQK, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hMeas.aemeasurable hFin _ hKm]
    apply setIntegral_congr_fun hKm
    intro z hz
    have hg := hGK z hz
    have hB : Orthonormal ℝ (fun i ↦ fderiv ℝ G z (b z i)) := by
      simpa only [hPx z (hQK.symm ▸ hz)] using (hFrame z (hKV hz)).2.2.1
    have hGauss := chart_mean_sq_sub_secondFundamentalSq_eq_twice_intrinsic_curvature
      hG.contDiffAt std (b z) hB
    have hstd : ⇑(std) = frame := by funext i; fin_cases i <;> simp
    have hKGauss : chartCurvatureNumerator (inducedChartMetric G) z (b z) =
        planarImmersionGaussCurvature G z := by
      unfold planarImmersionGaussCurvature
      rw [hstd] at hGauss ⊢
      linarith only [hGauss]
    change chartCurvatureNumerator (inducedChartMetric G) z (b z) * surfaceDensity G frame z =
      (coareaAreaDensity F U z).toReal • planarImmersionGaussCurvature F z
    have hSign : 0 ≤ surfaceDensity F frame z := Real.sqrt_nonneg _
    rw [hKGauss,planarImmersionGaussCurvature_eq_of_eventuallyEq hg,coareaAreaDensity,
      indicator_of_mem (hqU.image_subset hz),ENNReal.toReal_ofReal hSign,
      smul_eq_mul,mul_comm (surfaceDensity F frame z)]
    simp only [surfaceDensity,hg.fderiv_eq]
  change
    (∫ z in Q '' Δ, chartCurvatureNumerator (inducedChartMetric G) z (b z) * surfaceDensity G frame z) +
      (∑ i, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (γQ i) (normalQ i) t) +
      (∑ i : Fin 3, (Real.pi - InnerProductGeometry.angle (-(deriv (γQ i) 1))
        (deriv (γQ (i+1)) 0))) = 2 * Real.pi at hGB
  rw [hArea] at hGB
  simpa only [hArc, (hGerm _ 1 (right_mem_Icc.mpr zero_le_one)).deriv_eq,
    (hGerm _ 0 (left_mem_Icc.mpr zero_le_one)).deriv_eq] using hGB

end LeanGeometry.Ilmanen1995
