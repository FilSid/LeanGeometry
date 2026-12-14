module

public import LeanGeometry.Ilmanen1995.MaterialParticleDissipation
public import LeanGeometry.Ilmanen1995.NativeIntegralCurvature
import all LeanGeometry.Ilmanen1995.NativeFlowCharts
public import LeanGeometry.Ilmanen1995.ParticleGaussianBounds

/-! # Local mean curvature energy from the initial area ratio alone -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] {I : Set ℝ}

local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

/-- Measurable representatives for particle estimates. Their agreement
with the native velocity and area is only asserted on the flow window. -/
private theorem exists_native_particle_representatives [Nonempty M]
    (F : ℝ × M → E) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {K : Set ℝ} (hWin : K ⊆ I)
    (hFlow : ∀ s ∈ K, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s) :
    let μ := smoothFlowArea F hF
    let H (s : ℝ) (x : M) := materialImmersionMeanCurvature (fun w ↦ F (s,w)) x
    ∃ (c : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M) (G V : ℝ × M → E),
      (⋃ i, (c i).source) = univ ∧ (∀ i, Measurable (p i)) ∧ Measurable G ∧ Measurable V ∧
      (∀ s ∈ I, ∀ x, G (s,x) = F (s,x)) ∧ (∀ s ∈ K, ∀ x, V (s,x) = H s x) ∧
      (∀ i, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ G (z.1,p i z.2)) (I ×ˢ (c i).target)) ∧
      (∀ i z, z ∈ I ×ˢ (c i).target →
        LinearIndependent ℝ (fun j ↦ fderiv ℝ (fun q : ℝ × Plane ↦ G (q.1,p i q.2)) z (0,frame j))) ∧
      (∀ i z, z ∈ K ×ˢ (c i).target →
        V (z.1,p i z.2) = fderiv ℝ (fun q : ℝ × Plane ↦ G (q.1,p i q.2)) z (1,0)) ∧
      (∀ i z, z ∈ K ×ˢ (c i).target →
        V (z.1,p i z.2) = chartMeanCurvatureVector (fun w ↦ G (z.1,p i w)) frame z.2) ∧
      ∀ s ∈ K, ∀ i, (μ s).restrict (c i).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ G (s,p i z)) (c i).target)).map (p i) := by
  classical
  intro μ H
  obtain ⟨_,center,p,hCover,_,_,hp,hInv,hC,hFrame,hVel⟩ :=
    exists_nativeFlowCharts_on F I hI hF hImm hWin hFlow
  let c (i : ℕ) := chartAt Plane (center i)
  let Y (i : ℕ) (q : ℝ × Plane) := F (q.1,p i q.2)
  let v (q : ℝ × M) := deriv (fun u ↦ F (u,q.2)) q.1
  have hv (i : ℕ) (q : ℝ × Plane) (hq : q ∈ I ×ˢ (c i).target) :
      v (q.1,p i q.2) = fderiv ℝ (Y i) q (1,0) := by
    have hd : DifferentiableAt ℝ (Y i) q :=
      ((hC i).differentiableOn (by norm_num)).differentiableAt
        ((hI.prod (c i).open_target).mem_nhds hq)
    have hLine : HasDerivAt (fun r : ℝ ↦ (r,q.2)) (1,0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (hd.hasFDerivAt.comp_hasDerivAt q.1 hLine).deriv
  have hvc : ContinuousOn v (I ×ˢ univ) := by
    apply continuousOn_of_material_chart_representatives hI c hCover p hInv
    intro i
    exact (((hC i).continuousOn_fderiv_of_isOpen
      (hI.prod (c i).open_target) (by norm_num)).clm_apply
        (continuousOn_const (c := ((1 : ℝ),(0 : Plane))))).congr (hv i)
  let G := (I ×ˢ (univ : Set M)).indicator F
  let V := (I ×ˢ (univ : Set M)).indicator v
  have hGM : Measurable G := by
    unfold G
    rw [← Set.piecewise_eq_indicator]
    exact hF.continuousOn.measurable_piecewise continuousOn_const
      (hI.measurableSet.prod MeasurableSet.univ)
  have hVM : Measurable V := by
    unfold V
    rw [← Set.piecewise_eq_indicator]
    exact hvc.measurable_piecewise continuousOn_const
      (hI.measurableSet.prod MeasurableSet.univ)
  have hG (s : ℝ) (hs : s ∈ I) (x : M) : G (s,x) = F (s,x) :=
    indicator_of_mem (show (s,x) ∈ I ×ˢ (univ : Set M) from ⟨hs,mem_univ _⟩) _
  have hV (s : ℝ) (hs : s ∈ K) (x : M) : V (s,x) = H s x :=
    (indicator_of_mem (show (s,x) ∈ I ×ˢ (univ : Set M) from ⟨hWin hs,mem_univ _⟩) v).trans
      (hFlow s hs x).deriv
  have hA (s : ℝ) (hs : s ∈ K) (i : ℕ) :
      (μ s).restrict (c i).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p i z)) (c i).target)).map (p i) :=
    ((smoothFlowArea_spec F hF (hWin hs)) (center i)).trans
      (chartImmersionArea_eq_of_inverse (c i) _ _ (hInv i))
  have hGDer (i : ℕ) (q : ℝ × Plane) (hq : q ∈ I ×ˢ (c i).target) :
      fderiv ℝ (fun z : ℝ × Plane ↦ G (z.1,p i z.2)) q = fderiv ℝ (Y i) q :=
    Filter.EventuallyEq.fderiv_eq ((hI.prod (c i).open_target).eventually_mem hq |>.mono
      fun z hz ↦ hG z.1 hz.1 _)
  refine ⟨c,p,G,V,hCover,hp,hGM,hVM,hG,hV,
    fun i ↦ (hC i).congr (fun z hz ↦ hG _ hz.1 _),?_,?_,?_,?_⟩
  · intro i q hq
    rw [hGDer i q hq]
    exact hFrame i q hq
  · intro i q hq
    have hq' : q ∈ I ×ˢ (c i).target := ⟨hWin hq.1,hq.2⟩
    rw [hGDer i q hq']
    exact (indicator_of_mem (show (q.1,p i q.2) ∈ I ×ˢ (univ : Set M) from
      ⟨hq'.1,mem_univ _⟩) v).trans (hv i q hq')
  · intro i q hq
    have hq' : q ∈ I ×ˢ (c i).target := ⟨hWin hq.1,hq.2⟩
    simp only [hG q.1 hq'.1]
    exact (indicator_of_mem (show (q.1,p i q.2) ∈ I ×ˢ (univ : Set M) from
      ⟨hq'.1,mem_univ _⟩) v).trans ((hv i q hq').trans (hVel i q hq))
  · intro s hs i
    simp only [hG s (hWin hs)]
    exact hA s hs i

set_option maxHeartbeats 1000000 in
/-- For any smooth immersed material MCF, a single centered initial
area-ratio bound controls the unnormalized Gaussian budget and implies
finite local spacetime mean curvature energy. This does not use
properness, a genus bound, or an area estimate at any positive time.
The Gaussian budget depends on the full elapsed time through the pole. -/
public theorem meanCurvature_dissipation_of_initial_area_ratio
    (F : ℝ × M → E) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {t T : ℝ} (ht : 0 ≤ t) (hT : t < T) (hWin : Icc 0 t ⊆ I)
    (hFlow : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2)) :
    let H (s : ℝ) (x : M) := materialImmersionMeanCurvature (fun w ↦ F (s,w)) x
    let μ := smoothFlowArea F hF
    let w (s : ℝ) (x : M) := backwardGaussian 0 T (F (s,x)-y) s
    (∫⁻ x, ENNReal.ofReal (w t x) ∂μ t) +
      (∫⁻ s in Ioc 0 t, ∫⁻ x, ENNReal.ofReal (w s x * ‖H s x‖ ^ 2 / 2) ∂μ s) ≤
        ENNReal.ofReal (4 * Real.pi * T * D) ∧
    ∀ R : ℝ, (∫⁻ s in Ioc 0 t, ∫⁻ x in (fun z ↦ F (s,z)) ⁻¹' Metric.ball y R,
      ENNReal.ofReal (‖H s x‖ ^ 2) ∂μ s) < ⊤ := by
  classical
  intro H μ w
  cases isEmpty_or_nonempty M with
  | inl h =>
    simp [Measure.eq_zero_of_isEmpty]
  | inr h =>
    obtain ⟨c,p,G,V,hCover,hp,hGM,hVM,hG,hV,hC,hFrame,hVel,hMCF,hA⟩ :=
      exists_native_particle_representatives F hI hF hImm hWin hFlow
    have hF' : Measurable (fun x ↦ F (0,x)) :=
      (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (s := (univ : Set M)) (fun _ _ ↦ ⟨hWin (left_mem_Icc.mpr ht), mem_univ _⟩)
        |> continuousOn_univ.mp).measurable
    have hInit := lintegral_backwardGaussian_zero_le_of_area_ratio (μ 0)
      (fun x ↦ F (0,x)) hF' y (ht.trans_lt hT) hD
      (by simpa only [μ, Set.preimage, Metric.mem_ball, dist_eq_norm] using hInitial)
    rw [sub_zero] at hInit
    have hMass := material_particle_gaussian_dissipation hI ht hT hWin c hCover p hp G V hGM hVM
      hC hFrame hVel hMCF μ hA y
    simp only [hG 0 (hWin (left_mem_Icc.mpr ht))] at hMass
    have hBound := hMass.trans hInit
    constructor
    · refine le_trans (le_of_eq ?_) hBound
      refine congrArg₂ (· + ·) ?_ (setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
      · simp only [w,hG t (hWin (right_mem_Icc.mpr ht))]
      · simp only [H,w,hG s (hWin (Ioc_subset_Icc_self hs)),hV s (Ioc_subset_Icc_self hs)]
    · intro R
      have hFin := lintegral_ball_velocity_sq_lt_top_of_particle_gaussian μ G V hGM y R hT
        (lt_of_le_of_lt ((le_add_self (a := _) (b := _)).trans hBound) ENNReal.ofReal_lt_top)
      refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_) hFin
      simp only [H,hG s (hWin (Ioc_subset_Icc_self hs)),hV s (Ioc_subset_Icc_self hs)]

end LeanGeometry.Ilmanen1995
