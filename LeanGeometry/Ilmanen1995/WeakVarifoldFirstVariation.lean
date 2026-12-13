module

public import LeanGeometry.Ilmanen1995.MaterialVarifoldFirstVariation
public import LeanGeometry.Ilmanen1995.ParabolicSurfaceVarifold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # First variation under vague convergence of surface varifolds -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compactly supported ambient field has compactly supported divergence
on the varifold carrier, by compactness of the plane factor. -/
public theorem hasCompactSupport_surfaceVarifoldDivergence {Y : E → E}
    (hY : HasCompactSupport Y) : HasCompactSupport (surfaceVarifoldDivergence Y) := by
  change IsCompact (closure (support (surfaceVarifoldDivergence Y)))
  refine (isProperMap_fst_of_compactSpace.isCompact_preimage hY).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_closure.preimage continuous_fst))
  intro q hq
  by_contra hn
  exact hq (surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport hn)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem hasCompactSupport_sq_norm {Y : E → E} (hY : HasCompactSupport Y) :
    HasCompactSupport (fun x ↦ ‖Y x‖ ^ 2) := by
  refine hY.mono' ?_
  intro x hx
  by_contra hn
  have hz : Y x = 0 := notMem_support.mp (fun h ↦ hn (subset_tsupport Y h))
  exact hx (by simp [hz])

variable [MeasurableSpace E] [BorelSpace E]

/-- First variation on an ambient test field. On a locally finite varifold
the divergence of every compactly supported `C¹` test is integrable. -/
@[expose] public noncomputable def surfaceVarifoldFirstVariation
    (V : Measure (SurfaceVarifoldPoint E)) (Y : E → E) : ℝ :=
  ∫ q, surfaceVarifoldDivergence Y q ∂V

/-- The first variation is additive on compactly supported `C¹` tests. -/
public theorem surfaceVarifoldFirstVariation_add
    (V : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts V]
    {Y Z : E → E} (hY : ContDiff ℝ 1 Y) (hZ : ContDiff ℝ 1 Z)
    (hYSupp : HasCompactSupport Y) (hZSupp : HasCompactSupport Z) :
    surfaceVarifoldFirstVariation V (Y + Z) =
      surfaceVarifoldFirstVariation V Y + surfaceVarifoldFirstVariation V Z := by
  have hIntY := (continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (μ := V) (hasCompactSupport_surfaceVarifoldDivergence hYSupp)
  have hIntZ := (continuous_surfaceVarifoldDivergence hZ).integrable_of_hasCompactSupport
    (μ := V) (hasCompactSupport_surfaceVarifoldDivergence hZSupp)
  have hEq (q : SurfaceVarifoldPoint E) : surfaceVarifoldDivergence (Y + Z) q =
      surfaceVarifoldDivergence Y q + surfaceVarifoldDivergence Z q := by
    simp only [surfaceVarifoldDivergence, fderiv_add (hY.differentiable_one _) (hZ.differentiable_one _),
      ContinuousLinearMap.toLinearMap_add, LinearMap.add_comp, map_add]
  unfold surfaceVarifoldFirstVariation
  simp_rw [hEq]
  exact integral_add hIntY hIntZ

omit [BorelSpace E] in
/-- The first variation is homogeneous in the ambient test field. -/
public theorem surfaceVarifoldFirstVariation_smul
    (V : Measure (SurfaceVarifoldPoint E)) (r : ℝ) (Y : E → E) :
    surfaceVarifoldFirstVariation V (r • Y) = r * surfaceVarifoldFirstVariation V Y := by
  have hEq (q : SurfaceVarifoldPoint E) : surfaceVarifoldDivergence (r • Y) q =
      r * surfaceVarifoldDivergence Y q := by
    rw [surfaceVarifoldDivergence, fderiv_const_smul_field]
    change LinearMap.trace ℝ E ((r • (fderiv ℝ Y q.1)).toLinearMap ∘ₗ q.2.val.toLinearMap) = _
    simp only [surfaceVarifoldDivergence, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_comp,
      map_smul, smul_eq_mul]
  unfold surfaceVarifoldFirstVariation
  simp_rw [hEq]
  exact integral_const_mul r _

omit [BorelSpace E] in
/-- First variation converges on every fixed compactly supported `C¹`
test field when the varifolds converge vaguely. -/
public theorem VagueMeasureTendsto.firstVariation {ι : Type*}
    {V : ι → Measure (SurfaceVarifoldPoint E)} {l : Filter ι}
    {W : Measure (SurfaceVarifoldPoint E)} (h : VagueMeasureTendsto V l W)
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hYSupp : HasCompactSupport Y) :
    Tendsto (fun i ↦ surfaceVarifoldFirstVariation (V i) Y) l
      (𝓝 (surfaceVarifoldFirstVariation W Y)) :=
  h _ (continuous_surfaceVarifoldDivergence hY) (hasCompactSupport_surfaceVarifoldDivergence hYSupp)

/-- For a proper material immersion the first-variation functional satisfies
a quadratic inequality on each compact ambient set. The control term is
the actual local squared material mean curvature, with material multiplicity. -/
public theorem firstVariation_quadratic_le_of_immersedMaterialSurfaceVarifold
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
    [MeasurableSpace M] [BorelSpace M]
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
    {K : Set E} (hK : IsCompact K) {Y : E → E} (hY : ContDiff ℝ 1 Y)
    (hYSupp : tsupport Y ⊆ K) (r : ℝ) :
    let V := immersedMaterialSurfaceVarifold a p hCover F hFrame μ
    let H := materialMeanCurvature a p hCover F
    2 * r * surfaceVarifoldFirstVariation V Y -
        r ^ 2 * (∫ x, ‖Y x‖ ^ 2 ∂surfaceVarifoldMass V) ≤
      ∫ x in F ⁻¹' K, ‖H x‖ ^ 2 ∂μ := by
  intro V H
  let S := F ⁻¹' K
  let Z := Y ∘ F
  have hS : IsCompact S := hProper.isCompact_preimage hK
  have hYc : HasCompactSupport Y := hK.of_isClosed_subset (isClosed_tsupport Y) hYSupp
  have hZc : Continuous Z := hY.continuous.comp hProper.continuous
  have hHc : Continuous H := continuous_materialMeanCurvature a p hCover F hInv ha hF hFrame
  have hZ0 (x : M) (hx : x ∉ S) : Z x = 0 :=
    notMem_support.mp fun h ↦ hx (hYSupp (subset_tsupport Y h))
  have hV := (firstVariation_immersedMaterialSurfaceVarifold a p hCover F hProper hChart hp hInv
    ha hF hFrame μ hμ Y hY hYc).2.2
  change surfaceVarifoldFirstVariation V Y = -(∫ x, ⟪H x, Z x⟫_ℝ ∂μ) at hV
  have hm : surfaceVarifoldMass V = μ.map F :=
    surfaceVarifoldMass_immersedMaterialSurfaceVarifold a p hCover F hFrame hInv
      (fun i j ↦ (ha i j).of_le (by norm_num)) hF μ hProper.continuous.measurable
  have hI (f : M → ℝ) (hf : Continuous f) : IntegrableOn f S μ :=
    hf.continuousOn.integrableOn_compact' hS hS.measurableSet
  have hHF : IntegrableOn (fun x ↦ ‖H x‖ ^ 2) S μ := hI _ (hHc.norm.pow 2)
  have hZF : IntegrableOn (fun x ↦ ‖Z x‖ ^ 2) S μ := hI _ (hZc.norm.pow 2)
  have hHZ : IntegrableOn (fun x ↦ ⟪H x, Z x⟫_ℝ) S μ := hI _ (hHc.inner hZc)
  have hMap : (∫ x, ‖Y x‖ ^ 2 ∂surfaceVarifoldMass V) = ∫ x in S, ‖Z x‖ ^ 2 ∂μ := by
    have hC : Continuous (fun x ↦ ‖Y x‖ ^ 2) := hY.continuous.norm.pow 2
    rw [hm, integral_map hProper.continuous.measurable.aemeasurable hC.aestronglyMeasurable]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      change ‖Z x‖ ^ 2 = 0
      simp [hZ0 x hx])).symm
  have hPair : (∫ x, ⟪H x, Z x⟫_ℝ ∂μ) = ∫ x in S, ⟪H x, Z x⟫_ℝ ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hZ0 x hx, inner_zero_right])).symm
  have hPos : 0 ≤ ∫ x in S, ‖H x + r • Z x‖ ^ 2 ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hSq (x : M) :
      ‖H x + r • Z x‖ ^ 2 = ‖H x‖ ^ 2 + (2 * r) * ⟪H x, Z x⟫_ℝ + r ^ 2 * ‖Z x‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hSq] at hPos
  have hFirstSum : IntegrableOn (fun x ↦ ‖H x‖ ^ 2 + 2 * r * ⟪H x, Z x⟫_ℝ) S μ := by
    change IntegrableOn ((fun x ↦ ‖H x‖ ^ 2) + (fun x ↦ 2 * r * ⟪H x, Z x⟫_ℝ)) S μ
    exact hHF.add (hHZ.const_mul (2 * r))
  have hSplit :
      (∫ x in S, ‖H x‖ ^ 2 + 2 * r * ⟪H x, Z x⟫_ℝ + r ^ 2 * ‖Z x‖ ^ 2 ∂μ) =
        (∫ x in S, ‖H x‖ ^ 2 ∂μ) + 2 * r * (∫ x in S, ⟪H x, Z x⟫_ℝ ∂μ) +
          r ^ 2 * (∫ x in S, ‖Z x‖ ^ 2 ∂μ) := by
    calc
      _ = (∫ x in S, ‖H x‖ ^ 2 + 2 * r * ⟪H x, Z x⟫_ℝ ∂μ) +
          (∫ x in S, r ^ 2 * ‖Z x‖ ^ 2 ∂μ) :=
        integral_add hFirstSum (hZF.const_mul (r ^ 2))
      _ = ((∫ x in S, ‖H x‖ ^ 2 ∂μ) + (∫ x in S, 2 * r * ⟪H x, Z x⟫_ℝ ∂μ)) +
          (∫ x in S, r ^ 2 * ‖Z x‖ ^ 2 ∂μ) := by
        exact congrArg (fun t : ℝ ↦ t + (∫ x in S, r ^ 2 * ‖Z x‖ ^ 2 ∂μ))
          (integral_add hHF (hHZ.const_mul (2 * r)))
      _ = _ := by
        rw [integral_const_mul (2 * r) (fun x ↦ ⟪H x, Z x⟫_ℝ),
          integral_const_mul (r ^ 2) (fun x ↦ ‖Z x‖ ^ 2)]
  rw [hSplit] at hPos
  rw [hV, hPair, hMap]
  change 2 * r * -(∫ x in S, ⟪H x, Z x⟫_ℝ ∂μ) -
    r ^ 2 * (∫ x in S, ‖Z x‖ ^ 2 ∂μ) ≤ ∫ x in S, ‖H x‖ ^ 2 ∂μ
  linarith

/-- A uniform local quadratic first-variation bound passes to the vague
limit and yields its `L²`-test bound. No pointwise convergence of tangent
planes or material curvature is required. -/
public theorem VagueMeasureTendsto.abs_firstVariation_le_sqrt_massEnergy
    {ι : Type*} {V : ι → Measure (SurfaceVarifoldPoint E)} {l : Filter ι} [l.NeBot]
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (h : VagueMeasureTendsto V l W) {Y : E → E} (hY : ContDiff ℝ 1 Y) (hYSupp : HasCompactSupport Y)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ r : ℝ, ∀ᶠ i in l,
      2 * r * surfaceVarifoldFirstVariation (V i) Y -
        r ^ 2 * (∫ x, ‖Y x‖ ^ 2 ∂_root_.LeanGeometry.Ilmanen1995.surfaceVarifoldMass (V i)) ≤ C) :
    Integrable (surfaceVarifoldDivergence Y) W ∧
      |surfaceVarifoldFirstVariation W Y| ≤
        Real.sqrt C * Real.sqrt (∫ x, ‖Y x‖ ^ 2 ∂_root_.LeanGeometry.Ilmanen1995.surfaceVarifoldMass W) := by
  let A := surfaceVarifoldFirstVariation W Y
  let B := ∫ x, ‖Y x‖ ^ 2 ∂_root_.LeanGeometry.Ilmanen1995.surfaceVarifoldMass W
  have hA := h.firstVariation hY hYSupp
  have hYnorm : Continuous (fun x ↦ ‖Y x‖ ^ 2) := hY.continuous.norm.pow 2
  have hB := h.surfaceVarifoldMass _ hYnorm (hasCompactSupport_sq_norm hYSupp)
  have hQ (r : ℝ) : 2 * r * A - r ^ 2 * B ≤ C :=
    le_of_tendsto ((tendsto_const_nhds.mul hA).sub (tendsto_const_nhds.mul hB)) (hBound r)
  have hB₀ : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hAB : A ^ 2 ≤ C * B := by
    rcases hB₀.eq_or_lt with hBzero | hBpos
    · have hA₀ : A = 0 := by
        by_contra hAn
        have h := hQ ((C + 1) / (2 * A))
        rw [← hBzero, mul_zero, sub_zero] at h
        have heq : 2 * ((C + 1) / (2 * A)) * A = C + 1 := by
          field_simp
        linarith only [h, heq]
      simp [← hBzero, hA₀]
    · have h := hQ (A / B)
      have heq : 2 * (A / B) * A - (A / B) ^ 2 * B = A ^ 2 / B := by
        field_simp
        ring
      exact (div_le_iff₀ hBpos).mp (heq ▸ h)
  refine ⟨(continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDivergence hYSupp), ?_⟩
  change |A| ≤ Real.sqrt C * Real.sqrt B
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt hAB

end LeanGeometry.Ilmanen1995
