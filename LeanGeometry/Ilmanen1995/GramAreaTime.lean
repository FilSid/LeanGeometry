module

public import LeanGeometry.Ilmanen1995.ProperMaterialTime
public import LeanGeometry.Ilmanen1995.MaterialPartitionIntegration
public import LeanGeometry.Ilmanen1995.VectorFirstVariation
public import LeanGeometry.Ilmanen1995.LocalGaussianChart

/-! # Endpoint and absolute continuity for time-dependent material area -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E κ : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Real weighted Gram integrals have continuous values at both endpoints
when a fixed finite material partition covers their support on the window.
If the spatial pullbacks of the weight are jointly (C^1), the same
integrals are absolutely continuous on that window. The derivative bound
is obtained in each fixed compact plane support. -/
public theorem time_regular_integral_gramArea_of_compact_partition
    {I : Set ℝ} (hI : IsOpen I) {u v : ℝ} (huv : u ≤ v) (hJ : Icc u v ⊆ I)
    (μ : ℝ → Measure M) (F : ℝ × M → E)
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (hF : ∀ j, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1, p j z.2)) (I ×ˢ (a j).target))
    (hFrame : ∀ j z, z ∈ I ×ˢ (a j).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p j z.2)) z (0,frame i)))
    (hμ : ∀ s ∈ I, ∀ j, (μ s).restrict (a j).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p j z)) (a j).target)).map (p j))
    (j : κ → ℕ) (χ : κ → M → ℝ) (C : κ → Plane → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχSupp : ∀ i, support (χ i) ⊆ (a (j i)).source)
    (hC : ∀ i, Continuous (C i)) (hCc : ∀ i, HasCompactSupport (C i))
    (hCU : ∀ i, tsupport (C i) ⊆ (a (j i)).target)
    (hCEq : ∀ i, EqOn (C i) (χ i ∘ p (j i)) (a (j i)).target)
    (w : ℝ × M → ℝ) (hw : ContinuousOn w (I ×ˢ (univ : Set M)))
    (hOne : ∀ s ∈ Icc u v, ∀ x ∈ support (fun y ↦ w (s,y)), ∑ i, χ i x = 1) :
    let W (s : ℝ) := ∫ x, w (s,x) ∂μ s
    (∀ s ∈ Icc u v, Integrable (fun x ↦ w (s,x)) (μ s)) ∧
      ContinuousOn W (Icc u v) ∧
      ((∀ l, ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ w (z.1, p l z.2)) (I ×ˢ (a l).target)) →
        AbsolutelyContinuousOnInterval W u v) := by
  intro W
  let f (l : ℕ) (z : ℝ × Plane) := F (z.1, p l z.2)
  let jArea (i : κ) (z : ℝ × Plane) := Real.sqrt (chartMetric (f (j i)) frame z).det
  let jW (i : κ) (z : ℝ × Plane) := w (z.1,p (j i) z.2)
  let q (i : κ) (z : ℝ × Plane) := C i z.2 * (jW i z * jArea i z)
  let K (i : κ) := tsupport (C i)
  have hJArea (i : κ) : ContDiffOn ℝ 1 (jArea i) (I ×ˢ (a (j i)).target) :=
    contDiffOn_vector_chart_area_density frame (hI.prod (a (j i)).open_target) (hF (j i)) (hFrame (j i))
  have hSubset (i : κ) : (Icc u v ×ˢ K i) ⊆ I ×ˢ (a (j i)).target := prod_mono hJ (hCU i)
  have hQCont (i : κ) : ContinuousOn (q i) (Icc u v ×ˢ K i) := by
    have hP : ContinuousOn (p (j i)) (a (j i)).target :=
      (a (j i)).symm.continuousOn.congr (hInv (j i))
    have hPair : ContinuousOn (fun z : ℝ × Plane ↦ (z.1, p (j i) z.2)) (I ×ˢ (a (j i)).target) :=
      continuousOn_fst.prodMk (hP.comp continuousOn_snd (fun z hz ↦ hz.2))
    have hWC : ContinuousOn (jW i) (I ×ˢ (a (j i)).target) :=
      hw.comp hPair (fun z hz ↦ ⟨hz.1, mem_univ _⟩)
    exact ((hC i |>.comp continuous_snd).continuousOn.mul
      (hWC.mul (hJArea i).continuousOn)).mono (hSubset i)
  have hQZero (i : κ) (s : ℝ) (x : Plane) (hx : x ∉ K i) : q i (s,x) = 0 := by
    have hZ : C i x = 0 := notMem_support.mp (fun h ↦ hx (subset_tsupport _ h))
    simp only [q, hZ, zero_mul]
  have hLocal (i : κ) :=
    integrable_continuousOn_integral_of_fixed_compact_support volume (hCc i) (q i) (hQCont i)
      (fun s _ x hx ↦ hQZero i s x hx)
  have hCoordinate (s : ℝ) (hs : s ∈ Icc u v) (i : κ) :
      (a (j i)).target.indicator (fun z ↦ χ i (p (j i) z) *
        (w (s,p (j i) z) * surfaceDensity (fun y ↦ F (s,p (j i) y)) frame z)) =
        fun z ↦ q i (s,z) := by
    funext z
    by_cases hz : z ∈ (a (j i)).target
    · have hAt : DifferentiableAt ℝ (f (j i)) (s,z) :=
        ((hF (j i)).differentiableOn (by norm_num)).differentiableAt
          ((hI.prod (a (j i)).open_target).mem_nhds ⟨hJ hs, hz⟩)
      have hEq : surfaceDensity (fun y ↦ F (s,p (j i) y)) frame z = jArea i (s,z) :=
        (chartArea_eq_surfaceDensity_spatial_slice frame hAt).symm
      rw [indicator_of_mem hz, hEq]
      change χ i (p (j i) z) * (w (s,p (j i) z) * jArea i (s,z)) =
        C i z * (w (s,p (j i) z) * jArea i (s,z))
      rw [hCEq i hz]
      rfl
    · rw [indicator_of_notMem hz, hQZero i s z (fun hz' ↦ hz (hCU i hz'))]
  have hSum (s : ℝ) (hs : s ∈ Icc u v) :
      Integrable (fun x ↦ w (s,x)) (μ s) ∧ W s = ∑ i, ∫ z, q i (s,z) := by
    have hW : Continuous (fun x ↦ w (s,x)) := continuousOn_univ.mp <|
      hw.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨hJ hs, mem_univ _⟩)
    have hF' (l : ℕ) : ContDiffOn ℝ 1 ((fun x ↦ F (s,x)) ∘ p l) (a l).target :=
      ((hF l).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨hJ hs, hz⟩)
    obtain ⟨hIn, hEq⟩ := integral_gramArea_eq_sum_partition (μ s) a p hp
      (fun x ↦ F (s,x)) hF' (hμ s (hJ hs)) j χ hχ hχSupp
      (fun x ↦ w (s,x)) hW.measurable (hOne s hs)
      (fun i ↦ hCoordinate s hs i ▸ (hLocal i).1 s hs)
    exact ⟨hIn, hEq.trans (Finset.sum_congr rfl fun i _ ↦
      congrArg (fun g : Plane → ℝ ↦ ∫ z, g z) (hCoordinate s hs i))⟩
  refine ⟨fun s hs ↦ (hSum s hs).1, (continuousOn_finsetSum _ (fun i _ ↦ (hLocal i).2)).congr
    (fun s hs ↦ (hSum s hs).2), ?_⟩
  intro hwC
  have hAC (i : κ) : AbsolutelyContinuousOnInterval (fun s ↦ ∫ z, q i (s,z)) u v := by
    let g (z : ℝ × Plane) := jW i z * jArea i z
    let D (z : ℝ × Plane) := C i z.2 * fderiv ℝ g z (1,0)
    have hg : ContDiffOn ℝ 1 g (I ×ˢ (a (j i)).target) := (hwC (j i)).mul (hJArea i)
    have hD : ContinuousOn D (Icc u v ×ˢ K i) := by
      exact ((hC i |>.comp continuous_snd).continuousOn.mul
        ((hg.continuousOn_fderiv_of_isOpen (hI.prod (a (j i)).open_target) le_rfl).clm_apply
          continuousOn_const)).mono (hSubset i)
    apply absolutelyContinuousOnInterval_integral_of_fixed_compact_support
      volume huv (hCc i) (q i) D (hQCont i) hD (fun s _ x hx ↦ hQZero i s x hx)
    intro s hs x hx
    have hg' : DifferentiableAt ℝ g (s,x) :=
      (hg.differentiableOn one_ne_zero).differentiableAt
        ((hI.prod (a (j i)).open_target).mem_nhds (hSubset i ⟨hs,hx⟩))
    have hL : HasDerivAt (fun t : ℝ ↦ (t,x)) (1,0) s := (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
    exact (hg'.hasFDerivAt.comp_hasDerivAt s hL).const_mul (C i x)
  classical
  have hSumAC (S : Finset κ) :
      AbsolutelyContinuousOnInterval (fun s ↦ ∑ i ∈ S, ∫ z, q i (s,z)) u v := by
    induction S using Finset.induction_on with
    | empty =>
      have hLip : LipschitzOnWith 0 (fun _ : ℝ ↦ (0 : ℝ)) (uIcc u v) := by
        simp [lipschitzOnWith_iff_dist_le_mul]
      simpa only [Finset.sum_empty] using hLip.absolutelyContinuousOnInterval
    | @insert i S hi hS =>
      simpa only [Finset.sum_insert hi] using (hAC i).fun_add hS
  refine (hSumAC Finset.univ).congr ?_
  rw [uIcc_of_le huv]
  exact fun s hs ↦ (hSum s hs).2.symm

end LeanGeometry.Ilmanen1995
