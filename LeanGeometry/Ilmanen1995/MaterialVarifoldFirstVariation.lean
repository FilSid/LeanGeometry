module

public import LeanGeometry.Ilmanen1995.MaterialMeanCurvature
public import LeanGeometry.Ilmanen1995.MaterialSurfaceVarifold
public import LeanGeometry.Ilmanen1995.GaussianSquare
public import LeanGeometry.Ilmanen1995.CompactPartitionFlux
public import LeanGeometry.Ilmanen1995.MaterialCutoffPartition
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # First variation of the varifold of a proper immersion -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology
open Huisken1990 (chartGradient surfaceDensity)

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Tangential divergence on position and plane, expressed by the trace
of the ambient derivative composed with the orthogonal projection. -/
@[expose] public noncomputable def surfaceVarifoldDivergence (Y : E → E)
    (q : SurfaceVarifoldPoint E) : ℝ :=
  LinearMap.trace ℝ E ((fderiv ℝ Y q.1).toLinearMap ∘ₗ q.2.val.toLinearMap)

/-- The projection trace equals the ambient derivative traced in any
orthonormal basis of the underlying tangent plane. -/
public theorem surfaceVarifoldDivergence_ofSubmodule_eq_frame (Y : E → E) (x : E)
    (K : Submodule ℝ E) (hK : Module.finrank ℝ K = 2) (b : OrthonormalBasis (Fin 2) ℝ K) :
    surfaceVarifoldDivergence Y (x, SurfacePlane.ofSubmodule K hK) =
      frameTangentialDivergence (fun i ↦ (b i : E)) Y x := by
  let D := (fderiv ℝ Y x).toLinearMap
  let P := K.orthogonalProjectionOnto.toLinearMap
  change LinearMap.trace ℝ E ((D ∘ₗ K.subtype) ∘ₗ P) =
    (∑ i, ⟪(b i : E), D (b i : E)⟫_ℝ)
  rw [LinearMap.trace_comp_comm' P (D ∘ₗ K.subtype), LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ ↦ K.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (D (b i : E))

/-- The ambient varifold divergence agrees in a regular material chart
with the dual-frame divergence of the pulled-back test field. -/
public theorem surfaceVarifoldDivergence_chartSurfacePlane_eq_chart
    {F : Plane → E} {Y : E → E} {z : Plane}
    (hF : DifferentiableAt ℝ F z) (hY : DifferentiableAt ℝ Y (F z))
    (hImm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (frame i))) :
    surfaceVarifoldDivergence Y (F z, chartSurfacePlane F z hImm) =
      chartTangentDivergence F frame (Y ∘ F) z := by
  let K := Submodule.span ℝ (range (fun i ↦ fderiv ℝ F z (frame i)))
  have hK : Module.finrank ℝ K = 2 := by simpa only [Fintype.card_fin] using finrank_span_eq_card hImm
  let b := (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  exact (surfaceVarifoldDivergence_ofSubmodule_eq_frame Y (F z) K hK b).trans
    (frameTangentialDivergence_eq_material_dual_trace frame hF hY hImm b)

/-- A `C¹` ambient field gives a continuous plane-sensitive trace. -/
public theorem continuous_surfaceVarifoldDivergence {Y : E → E} (hY : ContDiff ℝ 1 Y) :
    Continuous (surfaceVarifoldDivergence Y) := by
  let b := stdOrthonormalBasis ℝ E
  have hD (q : SurfaceVarifoldPoint E) :
      surfaceVarifoldDivergence Y q =
        ∑ i, ⟪b i, (fderiv ℝ Y q.1) (q.2.val (b i))⟫_ℝ :=
    LinearMap.trace_eq_sum_inner _ b
  rw [funext hD]
  refine continuous_finsetSum _ (fun i _ ↦ continuous_const.inner ?_)
  exact ((hY.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
    ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const)

/-- Outside the ambient support of the derivative, each plane trace
vanishes. In particular its pullback is supported over the test field. -/
public theorem surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport {Y : E → E}
    {q : SurfaceVarifoldPoint E} (hq : q.1 ∉ tsupport Y) :
    surfaceVarifoldDivergence Y q = 0 := by
  rw [surfaceVarifoldDivergence, fderiv_of_notMem_tsupport ℝ hq]
  simp

/-- First variation only needs compactness over the support of the given
field. In particular the immersion may be an open material restriction. -/
public theorem firstVariation_immersedMaterialSurfaceVarifold_of_compact_preimage
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hCover : ∀ x, ∃ i, x ∈ (a i).source) (F : M → E) (hc : Continuous F)
    (hChart : ∀ i, ContMDiffOn planeModel planeModel ∞ (a i).symm (a i).target)
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (ha : ∀ i j, ContDiffOn ℝ 2 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target)
    (hFrame : ∀ i z, z ∈ (a i).target →
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (F ∘ p i) z (frame j)))
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ i, μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i))
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hYSupp : IsCompact (F ⁻¹' tsupport Y)) :
    let V := immersedMaterialSurfaceVarifold a p hCover F hFrame μ
    let H := materialMeanCurvature a p hCover F
    Integrable (surfaceVarifoldDivergence Y) V ∧
      Integrable (fun x ↦ ⟪H x, Y (F x)⟫_ℝ) μ ∧
      (∫ q, surfaceVarifoldDivergence Y q ∂V) = -(∫ x, ⟪H x, Y (F x)⟫_ℝ ∂μ) := by
  intro V H
  classical
  let G := materialSurfacePlane a p hCover F hFrame
  let graph (x : M) := (F x, G x)
  let d := surfaceVarifoldDivergence Y ∘ graph
  let k (x : M) := ⟪H x, Y (F x)⟫_ℝ
  let w (x : M) := d x + k x
  let L := F ⁻¹' tsupport Y
  have hL : IsCompact L := hYSupp
  have ha₁ : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source :=
    fun _ _ ↦ (ha _ _).of_le (by norm_num)
  have hF₁ (i : ℕ) : ContDiffOn ℝ 1 (F ∘ p i) (a i).target := (hF i).of_le (by norm_num)
  have hBasis : (frame : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext i
    fin_cases i <;> simp
  have hImm (i : ℕ) (z : Plane) (hz : z ∈ (a i).target) :
      Injective (fderiv ℝ (F ∘ p i) z) :=
    LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (F ∘ p i) z).toLinearMap)
      (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq]) (hFrame i z hz)
  have hGc : Continuous G := continuous_materialSurfacePlane a p hCover F hFrame hInv ha₁ hF
  have hGraph : Continuous graph := hc.prodMk hGc
  have hHc : Continuous H := continuous_materialMeanCurvature a p hCover F hInv ha hF hFrame
  have hD : Continuous (surfaceVarifoldDivergence Y) := continuous_surfaceVarifoldDivergence hY
  have hdc : Continuous d := hD.comp hGraph
  have hYc : Continuous (Y ∘ F) := hY.continuous.comp hc
  have hkc : Continuous k := hHc.inner hYc
  have hwc : Continuous w := hdc.add hkc
  have hS (x : M) (hx : x ∉ L) : d x = 0 ∧ k x = 0 ∧ (Y ∘ F) x = 0 := by
    have hY₀ : Y (F x) = 0 := notMem_support.mp fun h ↦ hx (subset_tsupport Y h)
    exact ⟨surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport hx,
      by simp only [k, hY₀, inner_zero_right], hY₀⟩
  have hSupD : support d ⊆ L := fun x hx ↦ by_contra fun hn ↦ hx (hS x hn).1
  have hSupK : support k ⊆ L := fun x hx ↦ by_contra fun hn ↦ hx (hS x hn).2.1
  have hSupY : support (Y ∘ F) ⊆ L := fun x hx ↦ by_contra fun hn ↦ hx (hS x hn).2.2
  have hSupW : support w ⊆ L := fun x hx ↦ by_contra fun hn ↦
    hx (by simp only [w, (hS x hn).1, (hS x hn).2.1, add_zero])
  have hdInt : Integrable d μ := hdc.integrable_of_hasCompactSupport (hL.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hSupD hL.isClosed))
  have hkInt : Integrable k μ := hkc.integrable_of_hasCompactSupport (hL.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hSupK hL.isClosed))
  have hV : V = μ.map graph := rfl
  have hDInt : Integrable (surfaceVarifoldDivergence Y) V := by
    rw [hV, integrable_map_measure hD.aestronglyMeasurable hGraph.measurable.aemeasurable]
    exact hdInt
  refine ⟨hDInt, hkInt, ?_⟩
  rw [hV, integral_map hGraph.measurable.aemeasurable hD.aestronglyMeasurable]
  change (∫ x, d x ∂μ) = -(∫ x, k x ∂μ)
  have hUnion : (⋃ i, (a i).source) = univ := eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr (hCover x)
  obtain ⟨n, j, χ, U, hOpen, hLU, hSum, hχ⟩ :=
    exists_material_cutoff_partition_of_isCompact a hUnion hChart hL
  let C (i : Fin n) := materialChartCutoff (a (j i)) (χ i)
  have hχc (i : Fin n) : Continuous (χ i) := (hχ i).2.2.2.1.continuous
  have hχD (i : Fin n) (l : ℕ) : ContDiffOn ℝ 1 (χ i ∘ p l) (a l).target := by
    have hh := (hχ i).2.2.2.1.comp_contMDiffOn (hChart l)
    exact (hh.contDiffOn.of_le (by simp)).congr (fun z hz ↦ congrArg (χ i) (hInv l hz))
  have hCEq (i : Fin n) : EqOn (C i) (χ i ∘ p (j i)) (a (j i)).target := by
    intro z hz
    rw [show C i z = χ i ((a (j i)).symm z) from materialChartCutoff_apply_of_mem_target _ _ hz]
    exact congrArg (χ i) (hInv _ hz).symm
  have hCS (i : Fin n) : tsupport (C i) ⊆ (a (j i)).target :=
    ((materialChartCutoff_support (a (j i)) (χ i) (hχ i).2.1 (hχ i).2.2.1).2.1).trans
      (materialChartCutoff_support (a (j i)) (χ i) (hχ i).2.1 (hχ i).2.2.1).2.2
  let Q (i : Fin n) := (a (j i)).target.indicator (fun z ↦ χ i (p (j i) z) *
    w (p (j i) z) * surfaceDensity (F ∘ p (j i)) frame z)
  let P (i : Fin n) := (a (j i)).target.indicator (fun z ↦
    ⟪chartGradient (F ∘ p (j i)) frame (χ i ∘ p (j i)) z, Y (F (p (j i) z))⟫_ℝ *
      surfaceDensity (F ∘ p (j i)) frame z)
  have hEach (i : Fin n) : (∫ x, χ i x * w x ∂μ) = ∫ z, Q i z :=
    (integrable_and_integral_gramArea_chart (a (j i)) (p (j i)) (hp _) F (hF₁ _) (hμ _)
      (fun x ↦ χ i x * w x) ((hχc i).measurable.mul hwc.measurable)
      (fun _ hx ↦ (hχ i).2.2.1 (subset_tsupport _ (left_ne_zero_of_mul hx)))).2
  have hQ (i : Fin n) : Q i = (fun z ↦ C i z * (surfaceDensity (F ∘ p (j i)) frame z *
      (chartTangentDivergence (F ∘ p (j i)) frame (Y ∘ F ∘ p (j i)) z +
        ⟪chartMeanCurvatureVector (F ∘ p (j i)) frame z, Y (F (p (j i) z))⟫_ℝ))) := by
    funext z
    by_cases hz : z ∈ (a (j i)).target
    · have hx : p (j i) z ∈ (a (j i)).source := (hInv _ hz).symm ▸ (a _).map_target hz
      have hCoord : a (j i) (p (j i) z) = z := (congrArg (a (j i)) (hInv _ hz)).trans ((a _).right_inv hz)
      have hHz : H (p (j i) z) = chartMeanCurvatureVector (F ∘ p (j i)) frame z := by
        simpa only [H, hCoord] using materialMeanCurvature_eq_chart a p hCover F hInv ha hF hFrame hx
      have hGz : G (p (j i) z) = chartSurfacePlane (F ∘ p (j i)) z (hFrame _ _ hz) := by
        apply Subtype.ext
        simpa only [G, chartSurfacePlane, SurfacePlane.ofSubmodule, hCoord] using congrArg Subtype.val
          (materialSurfacePlane_eq_chart a p hCover F hFrame hInv ha₁ hF hx)
      have hdz : d (p (j i) z) = chartTangentDivergence (F ∘ p (j i)) frame
          (Y ∘ F ∘ p (j i)) z := by
        change surfaceVarifoldDivergence Y (F (p (j i) z), G (p (j i) z)) = _
        rw [hGz]
        exact surfaceVarifoldDivergence_chartSurfacePlane_eq_chart
          (((hF₁ _).differentiableOn one_ne_zero).differentiableAt
            ((a _).open_target.mem_nhds hz)) (hY.differentiable_one _) (hFrame _ _ hz)
      simp only [Q, indicator_of_mem hz, w, hdz, k, hHz, hCEq i hz, Function.comp_apply]
      ring
    · have hC0 : C i z = 0 := materialChartCutoff_apply_of_notMem_target _ _ hz
      simp only [Q, indicator_of_notMem hz, hC0, zero_mul]
  have hP (i : Fin n) : P i = (fun z ↦ surfaceDensity (F ∘ p (j i)) frame z *
      ⟪chartGradient (F ∘ p (j i)) frame (C i) z, Y (F (p (j i) z))⟫_ℝ) := by
    funext z
    by_cases hz : z ∈ (a (j i)).target
    · have hEq : C i =ᶠ[𝓝 z] χ i ∘ p (j i) :=
        ((a (j i)).open_target.eventually_mem hz).mono (fun _ hy ↦ hCEq i hy)
      simp only [P, indicator_of_mem hz, chartGradient, hEq.fderiv_eq]
      exact mul_comm _ _
    · have hDz : fderiv ℝ (C i) z = 0 := fderiv_of_notMem_tsupport ℝ
        (fun h ↦ hz (hCS i h))
      simp only [P, indicator_of_notMem hz, chartGradient, hDz, zero_apply, zero_smul,
        Finset.sum_const_zero, inner_zero_left, mul_zero]
  have hQP (i : Fin n) : (∫ z, Q i z) = -(∫ z, P i z) := by
    rw [hQ i, hP i]
    let : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    exact firstVariation_vector_with_cutoff volume frame (a (j i)).open_target
      (hF _) (fun _ _ ↦ hY.contDiffAt) (hFrame _) ((hχ i).2.2.2.2.of_le (by simp))
      (hasCompactSupport_materialChartCutoff _ _ (hχ i).2.1 (hχ i).2.2.1) (hCS i)
  have hFlux (i : Fin n) := continuous_and_integrable_materialPartitionFlux_of_compact_support
    (a (j i)) (p (j i)) (hInv _) F (Y ∘ F) (χ i) hYc (hF _) (hFrame _) (hχD i _)
    (hχ i).2.2.1 (hχ i).2.1
  have hCancel : (∑ i, ∫ z, P i z) = 0 :=
    sum_integral_gramArea_partitionFlux_eq_zero μ a p hp hInv ha₁ F (Y ∘ F) j χ hF₁ hμ hImm
      (fun i l ↦ (hχD i l).differentiableOn one_ne_zero) (fun i ↦ (hχ i).2.2.1)
      (hUnion ▸ subset_univ _) (fun x hx ↦
        (hOpen.eventually_mem (hLU (hSupY hx))).mono hSum)
      (fun i ↦ (hFlux i).1.measurable) (fun i ↦ (hFlux i).2)
  have hPart (x : M) : (∑ i, χ i x * w x) = w x := by
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ L
    · rw [hSum x (hLU hx), one_mul]
    · rw [show w x = 0 from by simp only [w, (hS x hx).1, (hS x hx).2.1, add_zero], mul_zero]
  have hZero : (∫ x, w x ∂μ) = 0 := by
    calc
      _ = ∫ x, ∑ i, χ i x * w x ∂μ := integral_congr_ae (ae_of_all μ fun x ↦ (hPart x).symm)
      _ = ∑ i, ∫ x, χ i x * w x ∂μ := integral_finsetSum _ fun i _ ↦
        ((hχc i).mul hwc).integrable_of_hasCompactSupport (hχ i).2.1.mul_right
      _ = ∑ i, ∫ z, Q i z := Finset.sum_congr rfl fun i _ ↦ hEach i
      _ = 0 := by simp only [hQP, Finset.sum_neg_distrib, hCancel, neg_zero]
  change (∫ x, d x + k x ∂μ) = 0 at hZero
  rw [integral_add hdInt hkInt] at hZero
  exact eq_neg_of_add_eq_zero_left hZero

/-- The varifold of a proper smooth material immersion satisfies the
global first-variation identity on all compactly supported `C¹` ambient
fields. The right-hand side integrates the actual continuous material
mean curvature. Taking the position-and-plane pushforward on the left
retains all sheets and allows self-intersections. -/
public theorem firstVariation_immersedMaterialSurfaceVarifold
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hCover : ∀ x, ∃ i, x ∈ (a i).source) (F : M → E) (hProper : IsProperMap F)
    (hChart : ∀ i, ContMDiffOn planeModel planeModel ∞ (a i).symm (a i).target)
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (ha : ∀ i j, ContDiffOn ℝ 2 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target)
    (hFrame : ∀ i z, z ∈ (a i).target →
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (F ∘ p i) z (frame j)))
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ i, μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i))
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hYSupp : HasCompactSupport Y) :
    let V := immersedMaterialSurfaceVarifold a p hCover F hFrame μ
    let H := materialMeanCurvature a p hCover F
    Integrable (surfaceVarifoldDivergence Y) V ∧
      Integrable (fun x ↦ ⟪H x, Y (F x)⟫_ℝ) μ ∧
      (∫ q, surfaceVarifoldDivergence Y q ∂V) = -(∫ x, ⟪H x, Y (F x)⟫_ℝ ∂μ) := by
  exact firstVariation_immersedMaterialSurfaceVarifold_of_compact_preimage a p hCover F hProper.continuous
    hChart hp hInv ha hF hFrame μ hμ Y hY (hProper.isCompact_preimage hYSupp)

end LeanGeometry.Ilmanen1995
