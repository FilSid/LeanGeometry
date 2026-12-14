module

public import LeanGeometry.Ilmanen1995.CoareaDensity
public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Euclidean Hausdorff area in immersed surface coordinates -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem normDet_comp_equivRealProd (L : Plane →L[ℝ] E) :
    ((L.comp Complex.equivRealProdCLM.toContinuousLinearMap).toLinearMap.normDet : ℝ) =
      Real.sqrt (Matrix.gram ℝ (fun i ↦ L (frame i))).det := by
  let A := (L.comp Complex.equivRealProdCLM.toContinuousLinearMap).toLinearMap
  have h := A.normDet_sq_eq_det_gram Complex.orthonormalBasisOneI
  have hFrame (i : Fin 2) : Complex.equivRealProdCLM (Complex.orthonormalBasisOneI i) = frame i := by
    rw [Complex.coe_orthonormalBasisOneI]
    fin_cases i <;> simp [Complex.equivRealProdCLM_apply]
  change (A.normDet : ℝ) = _
  have h' : (A.normDet : ℝ)^2 = (Matrix.gram ℝ (fun i ↦ L (frame i))).det := by
    push_cast at h
    convert h using 3
    funext i
    exact (congrArg L (hFrame i)).symm
  rw [← h']
  exact (Real.sqrt_sq (show 0 ≤ (A.normDet : ℝ) from A.normDet_nonneg)).symm

/-- The normalized planar Hausdorff area of a linear image is its two-vector
Gram Jacobian times the product Lebesgue area of the parameter set. -/
public theorem euclideanHausdorffMeasure_planeLinear_image (L : Plane →L[ℝ] E) (s : Set Plane) :
    μHE[2] (L '' s) = ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ (fun i ↦ L (frame i))).det) *
      volume s := by
  let e := Complex.equivRealProdCLM
  let A := (L.comp e.toContinuousLinearMap).toLinearMap
  have hImage : A '' (e ⁻¹' s) = L '' s := by
    rw [show (A : ℂ → E) = L ∘ e from rfl, image_comp,
      image_preimage_eq s e.surjective]
  have hMeas : (volume : Measure ℂ) (e ⁻¹' s) = (volume : Measure Plane) s := by
    change (volume : Measure ℂ) (Complex.measurableEquivRealProd ⁻¹' s) = volume s
    rw [← Complex.measurableEquivRealProd.measurableEmbedding.map_apply,
      Complex.volume_preserving_equiv_real_prod.map_eq]
  have hRank : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [← hImage, ← hRank, A.euclideanHausdorffMeasure_image_eq_normDet_mul_volume,
    hMeas, normDet_comp_equivRealProd]

private theorem euclideanHausdorffMeasure_image_le_of_lipschitzOn
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {K : ℝ≥0} {U : Set X} (h : LipschitzOnWith K f U) :
    μHE[2] (f '' U) ≤ (K : ℝ≥0∞)^2 * μHE[2] U := by
  have h' := h.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h'
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  rw [mul_left_comm]
  gcongr


omit [InnerProductSpace ℝ E] in
private theorem hausdorff_image_le_of_le_dist
    {s : Set Plane} {f g : Plane → E} {K : ℝ≥0}
    (hf : InjOn f s)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    μHE[2] (g '' s) ≤ (K : ℝ≥0∞)^2 * μHE[2] (f '' s) := by
  let ψ := g ∘ invFunOn f s
  have hL : LipschitzOnWith K ψ (f '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa only [ψ, comp_apply, hf.leftInvOn_invFunOn hx, hf.leftInvOn_invFunOn hy]
      using h x hx y hy
  have hI : ψ '' (f '' s) = g '' s := by
    simp only [ψ, image_comp, hf.invFunOn_image Subset.rfl]
  rw [← hI]
  exact euclideanHausdorffMeasure_image_le_of_lipschitzOn hL

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuousOn_plane_surfaceDensity {F : Plane → E} {U : Set Plane}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (fun z ↦ Huisken1990.surfaceDensity F frame z) U := by
  unfold Huisken1990.surfaceDensity
  apply Real.continuous_sqrt.comp_continuousOn
  apply continuous_id.matrix_det.comp_continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  have hD (v : Plane) : ContinuousOn (fun z ↦ fderiv ℝ F z v) U :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  exact continuousOn_iff_continuous_domRestrict.mp ((hD (frame i)).inner (hD (frame j)))


-- In one parameter ball, common multiplicative distortion controls both
-- the image metric and the changing Gram Jacobian.
set_option maxHeartbeats 800000 in
private theorem exists_plane_area_comparison_ball [FiniteDimensional ℝ E]
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    {x : Plane} (hx : x ∈ U)
    (hRank : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (frame i)))
    {q : ℝ} (hq : 1 < q) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧
      ∀ s ⊆ Metric.ball x r, MeasurableSet s →
        μHE[2] (F '' s) ≤ ENNReal.ofReal (q^3) * (volume.withDensity (coareaAreaDensity F U)) s ∧
        (volume.withDensity (coareaAreaDensity F U)) s ≤ ENNReal.ofReal (q^3) * μHE[2] (F '' s) := by
  let L := fderiv ℝ F x
  let J (z : Plane) := Huisken1990.surfaceDensity F frame z
  let μ : Measure Plane := volume.withDensity (coareaAreaDensity F U)
  let Q : ℝ≥0∞ := ENNReal.ofReal q
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hJx : 0 < J x := Real.sqrt_pos.2 (Matrix.posDef_gram_of_linearIndependent hRank).det_pos
  have hBasis : (frame : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext i
    fin_cases i <;> simp
  have hL : Injective L :=
    LinearMap.injective_of_linearIndependent (f := L.toLinearMap)
      (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq]) hRank
  obtain ⟨K,hK⟩ := L.antilipschitz_of_injective_of_isClosed_range hL
    (show IsClosed (L.toLinearMap.range : Set E) from Submodule.isClosed_of_finiteDimensional _)
  let k : ℝ := max (K : ℝ) 1
  let ε : ℝ := (q - 1) / (q*k)
  have hk : 1 ≤ k := le_max_right ..
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hε : 0 < ε := div_pos (sub_pos.mpr hq) (mul_pos hq₀ hk₀)
  have hεk : ε*k = (q-1)/q := by
    dsimp [ε]
    field_simp [hq₀.ne',hk₀.ne']
  have hDiff : ContinuousAt (fderiv ℝ F) x :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl x hx).continuousAt (hU.mem_nhds hx)
  have hDNear : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ F z - L‖ < ε := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hDiff.eventually (Metric.ball_mem_nhds L hε)
  have hJ : ContinuousAt J x :=
    ((continuousOn_plane_surfaceDensity hU hF) x hx).continuousAt (hU.mem_nhds hx)
  have hJNear : ∀ᶠ z in 𝓝 x, J z ∈ Ioo (J x / q) (q * J x) := by
    apply hJ.eventually
    exact Ioo_mem_nhds ((div_lt_iff₀ hq₀).mpr (by nlinarith)) (by nlinarith)
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) (inter_mem hDNear hJNear))
  have hB : Metric.ball x r ⊆ U := fun z hz ↦ (hrb hz).1
  have hFD (z : Plane) (hz : z ∈ Metric.ball x r) : DifferentiableAt ℝ F z :=
    (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hB hz))
  have hBounds (u v : Plane) (hu : u ∈ Metric.ball x r) (hv : v ∈ Metric.ball x r) :
      dist (F u) (F v) ≤ q * dist (L u) (L v) ∧ dist (L u) (L v) ≤ q * dist (F u) (F v) := by
    have hR (w : Plane) (hw : w ∈ Metric.ball x r) :
        ‖fderiv ℝ (fun z ↦ F z - L z) w‖ ≤ ε := by
      change ‖fderiv ℝ (F - ⇑L) w‖ ≤ ε
      rw [(hFD w hw).hasFDerivAt.sub L.hasFDerivAt |>.fderiv]
      exact (hrb hw).2.1.le
    have hResidual := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hFD w hw).sub L.differentiableAt) hR hv hu
    have hAnti : ‖u-v‖ ≤ k * ‖L u-L v‖ := by
      have hKey := hK.le_mul_dist u v
      rw [dist_eq_norm, dist_eq_norm] at hKey
      exact hKey.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    have hSmall : ε*‖u-v‖ ≤ (q-1)/q * ‖L u-L v‖ := by
      calc
        _ ≤ ε * (k * ‖L u-L v‖) := mul_le_mul_of_nonneg_left hAnti hε.le
        _ = _ := by rw [← mul_assoc,hεk]
    have hSub : F u - L u - (F v - L v) = (F u - F v) - (L u - L v) := by abel
    change ‖F u - L u - (F v - L v)‖ ≤ ε * ‖u - v‖ at hResidual
    rw [hSub] at hResidual
    have hd := hResidual.trans hSmall
    have hAbs := (abs_norm_sub_norm_le (F u - F v) (L u - L v)).trans hd
    have hh := abs_le.mp hAbs
    rw [dist_eq_norm,dist_eq_norm]
    constructor
    · have hFactor : (q-1)/q ≤ q-1 := (div_le_iff₀ hq₀).2 (by nlinarith)
      have he := mul_le_mul_of_nonneg_right hFactor (norm_nonneg (L u - L v))
      linarith
    · rw [mul_comm q, ← div_le_iff₀ hq₀]
      have he : ‖L u - L v‖ - (q-1)/q * ‖L u - L v‖ = ‖L u - L v‖ / q := by
        field_simp [hq₀.ne']
        ring
      linarith
  refine ⟨r,hr,hB,?_⟩
  intro s hs hsM
  have hFInj : InjOn F s := by
    intro u hu v hv huv
    have hh := (hBounds u v (hs hu) (hs hv)).2
    rw [huv,dist_self,mul_zero,dist_le_zero] at hh
    exact hL hh
  let kq : ℝ≥0 := q.toNNReal
  have hKQ : (kq : ℝ≥0∞) = Q := rfl
  have hkr : (kq : ℝ) = q := Real.coe_toNNReal _ hq₀.le
  have hUpper := hausdorff_image_le_of_le_dist (g := F) (K := kq) (hL.injOn (s := s))
    (fun u hu v hv ↦ by simpa only [hkr] using (hBounds u v (hs hu) (hs hv)).1)
  have hLower := hausdorff_image_le_of_le_dist (g := L) (K := kq) hFInj
    (fun u hu v hv ↦ by simpa only [hkr] using (hBounds u v (hs hu) (hs hv)).2)
  rw [hKQ] at hUpper hLower
  have hG : μHE[2] (L '' s) = ENNReal.ofReal (J x) * volume s :=
    euclideanHausdorffMeasure_planeLinear_image L s
  have hMu (a : ℝ) (ha : 0 ≤ a) (hxₐ : ∀ z ∈ s, J z ≤ a) :
      μ s ≤ ENNReal.ofReal a * volume s := by
    change (volume.withDensity (coareaAreaDensity F U)) s ≤ _
    rw [withDensity_apply _ hsM]
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal a ∂volume := by
        apply setLIntegral_mono' hsM
        intro z hz
        rw [coareaAreaDensity, indicator_of_mem (hB (hs hz))]
        exact ENNReal.ofReal_le_ofReal (hxₐ z hz)
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
  have hMu' (a : ℝ) (hxₐ : ∀ z ∈ s, a ≤ J z) :
      ENNReal.ofReal a * volume s ≤ μ s := by
    change _ ≤ (volume.withDensity (coareaAreaDensity F U)) s
    rw [withDensity_apply _ hsM]
    calc
      _ = ∫⁻ _ in s, ENNReal.ofReal a ∂volume := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply setLIntegral_mono' hsM
        intro z hz
        rw [coareaAreaDensity, indicator_of_mem (hB (hs hz))]
        exact ENNReal.ofReal_le_ofReal (hxₐ z hz)
  have hJxDiv : Q * ENNReal.ofReal (J x / q) = ENNReal.ofReal (J x) := by
    rw [← ENNReal.ofReal_mul hq₀.le]
    congr 1
    field_simp [hq₀.ne']
  have hMuUpper : μ s ≤ Q * μHE[2] (L '' s) := by
    rw [hG,← mul_assoc,← ENNReal.ofReal_mul hq₀.le]
    exact hMu _ (mul_nonneg hq₀.le hJx.le) (fun z hz ↦ (hrb (hs hz)).2.2.2.le)
  have hMuLower : μHE[2] (L '' s) ≤ Q * μ s := by
    rw [hG,← hJxDiv,mul_assoc]
    gcongr
    exact hMu' _ (fun z hz ↦ (hrb (hs hz)).2.2.1.le)
  rw [ENNReal.ofReal_pow hq₀.le]
  change μHE[2] (F '' s) ≤ Q^3 * μ s ∧ μ s ≤ Q^3 * μHE[2] (F '' s)
  constructor
  · refine hUpper.trans ?_
    calc
      _ ≤ Q^2 * (Q * μ s) := by gcongr
      _ = _ := by rw [← mul_assoc, ← pow_succ]
  · refine hMuUpper.trans ?_
    calc
      _ ≤ Q * (Q^2 * μHE[2] (F '' s)) := by gcongr
      _ = _ := by rw [← mul_assoc,mul_comm Q, ← pow_succ]


set_option maxHeartbeats 1200000 in
/-- Two-dimensional area formula on any injective smooth parameter chart.
The source uses the chart's Gram density and the image uses calibrated
Euclidean Hausdorff area. The proof compares the map to its tangent
linear injection on small balls and exhausts the chart by disjoint Borel pieces. -/
public theorem euclideanHausdorffMeasure_image_eq_gramArea [FiniteDimensional ℝ E]
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hRank : ∀ z ∈ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (frame i)))
    (hInj : InjOn F U) {s : Set Plane} (hs : s ⊆ U) (hsM : MeasurableSet s) :
    μHE[2] (F '' s) = (volume.withDensity (coareaAreaDensity F U)) s := by
  classical
  by_cases hEmpty : s = ∅
  · simp [hEmpty]
  let μ : Measure Plane := volume.withDensity (coareaAreaDensity F U)
  have hCompare (q : ℝ) (hq : 1 < q) :
      μHE[2] (F '' s) ≤ ENNReal.ofReal (q^3) * μ s ∧
        μ s ≤ ENNReal.ofReal (q^3) * μHE[2] (F '' s) := by
    choose r hr hrU hcmp using fun x : U ↦
      exists_plane_area_comparison_ball hU hF x.2 (hRank x x.2) hq
    let B (x : U) := Metric.ball (x : Plane) (r x)
    have hCov : (⋃ x : U, B x) = U := by
      refine iUnion_subset hrU |>.antisymm ?_
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
    obtain ⟨T,hT,hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable B
      (fun _ ↦ Metric.isOpen_ball)
    rw [hCov] at hTcov
    have hTne : T.Nonempty := by
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hEmpty
      have hx' : x ∈ ⋃ i ∈ T, B i := hTcov.symm ▸ hs hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
      exact ⟨i,(mem_iUnion.mp hi).1⟩
    obtain ⟨e,he⟩ := hT.exists_eq_range hTne
    have hBCov : (⋃ n : ℕ, B (e n)) = U := by
      rw [he,biUnion_range] at hTcov
      exact hTcov
    let D (n : ℕ) := s ∩ B (e n)
    let P := disjointed D
    have hPD (n : ℕ) : P n ⊆ D n := disjointed_subset D n
    have hPsub (n : ℕ) : P n ⊆ U := (hPD n).trans (inter_subset_left.trans hs)
    have hPball (n : ℕ) : P n ⊆ B (e n) := (hPD n).trans inter_subset_right
    have hPmeas (n : ℕ) : MeasurableSet (P n) :=
      MeasurableSet.disjointed (fun m ↦ hsM.inter Metric.isOpen_ball.measurableSet) n
    have hPs : (⋃ n, P n) = s := by
      rw [show (⋃ n, P n) = ⋃ n, D n from iUnion_disjointed (f := D)]
      simp only [D,← inter_iUnion,hBCov, inter_eq_left.mpr hs]
    have hPdis : Pairwise (Disjoint on P) := disjoint_disjointed D
    have hFdis : Pairwise (Disjoint on fun n ↦ F '' P n) := by
      intro m n hmn
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
      have heq := hInj (hPsub n hy) (hPsub m hx) hxy
      exact Set.disjoint_left.mp (hPdis hmn) hx (heq ▸ hy)
    have hFmeas (n : ℕ) : MeasurableSet (F '' P n) :=
      (hPmeas n).image_of_continuousOn_injOn (hF.continuousOn.mono (hPsub n)) (hInj.mono (hPsub n))
    have hImage : F '' s = ⋃ n, F '' P n := by rw [← image_iUnion,hPs]
    have hMuSum := measure_iUnion (μ := μ) hPdis hPmeas
    rw [hPs] at hMuSum
    rw [hImage, measure_iUnion hFdis hFmeas, hMuSum]
    constructor
    · rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum (fun n ↦ (hcmp (e n) (P n) (hPball n) (hPmeas n)).1)
    · rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum (fun n ↦ (hcmp (e n) (P n) (hPball n) (hPmeas n)).2)
  have hRamp₀ : Continuous (fun q : ℝ ↦ ENNReal.ofReal (q^3)) :=
    ENNReal.continuous_ofReal.comp (continuous_id.pow 3)
  have hRamp : Tendsto (fun q : ℝ ↦ ENNReal.ofReal (q^3)) (𝓝[>] 1) (𝓝 1) := by
    have ht := (hRamp₀.continuousAt (x := 1)).continuousWithinAt (s := Ioi (1 : ℝ))
    simpa only [ContinuousWithinAt, one_pow, ENNReal.ofReal_one] using ht
  have hMul (a : ℝ≥0∞) :
      Tendsto (fun q : ℝ ↦ ENNReal.ofReal (q^3) * a) (𝓝[>] 1) (𝓝 a) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul hRamp (Or.inl one_ne_zero) tendsto_const_nhds
      (Or.inr ENNReal.one_ne_top)
  have hlarge : ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q := self_mem_nhdsWithin
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto (hMul (μ s)) (hlarge.mono (fun q hq ↦ (hCompare q hq).1))
  · exact ge_of_tendsto (hMul (μHE[2] (F '' s))) (hlarge.mono (fun q hq ↦ (hCompare q hq).2))

end LeanGeometry.Ilmanen1995
