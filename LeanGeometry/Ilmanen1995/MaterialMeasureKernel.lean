module

public import LeanGeometry.Ilmanen1995.MaterialCriticalCoarea
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.MapComap

/-! # The time-dependent material area kernel

The kernel is the same countable sum of disjointed chart Gram measures
used in the material coarea formula. Measurability in the time and spatial
variables follows from the Fréchet derivative of the spacetime chart map.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology
open LeanGeometry.Huisken1990 (surfaceDensity)

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "spaceFrame" => (fun i : Fin 2 ↦ ((0 : ℝ), frame i))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spacetime chart's Gram density in the two spatial directions is the
Gram density computed using the spatial slice derivative alone. -/
public theorem surfaceDensity_spatial_slice {F : ℝ × Plane → E} {s : ℝ} {z : Plane}
    (hF : DifferentiableAt ℝ F (s, z)) :
    surfaceDensity (fun w ↦ F (s, w)) frame z = surfaceDensity F spaceFrame (s, z) := by
  let i : Plane → ℝ × Plane := fun w ↦ (s, w)
  have hi : HasFDerivAt i (ContinuousLinearMap.inr ℝ ℝ Plane) z := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (c := s) z).prodMk (hasFDerivAt_id z)
    exact h.congr_fderiv rfl
  have h := (hF.hasFDerivAt.comp z hi).fderiv
  unfold surfaceDensity
  change Real.sqrt (Matrix.gram ℝ (fun j ↦ fderiv ℝ (F ∘ i) z (frame j))).det = _
  rw [h]
  rfl

/-- The spatial Gram density in a jointly smooth material chart has a
jointly measurable extension by zero outside the open chart cylinder. -/
public theorem measurable_spacetime_surfaceDensity {U : Set (ℝ × Plane)} (hU : IsOpen U)
    {F : ℝ × Plane → E} (hF : ContDiffOn ℝ 1 F U) :
    Measurable (U.indicator (fun z ↦ ENNReal.ofReal (surfaceDensity F spaceFrame z))) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hU.measurableSet
  apply ENNReal.continuous_ofReal.comp_continuousOn
  unfold surfaceDensity
  apply Real.continuous_sqrt.comp_continuousOn
  apply continuous_id.matrix_det.comp_continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro j k
  have hD (v : ℝ × Plane) : ContinuousOn (fun z ↦ fderiv ℝ F z v) U :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  exact continuousOn_iff_continuous_domRestrict.mp ((hD (spaceFrame j)).inner (hD (spaceFrame k)))

/-- Construct an s-finite material measure kernel on an open time interval.
Its value at each time is exactly the chart Gram measure of the slice. -/
public theorem exists_material_gramArea_kernel {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {I : Set ℝ} (hI : IsOpen I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (F : ℝ × M → E)
    (hF : ∀ i, ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ F (z.1, p i z.2)) (I ×ˢ (a i).target)) :
    ∃ μ : Kernel ℝ M, IsSFiniteKernel μ ∧ ∀ s ∈ I,
      μ s = Measure.sum fun i ↦
        ((volume.withDensity (coareaAreaDensity (fun z ↦ F (s, p i z)) (a i).target)).map
          (p i)).restrict (disjointed (fun j ↦ (a j).source) i) := by
  let U (i : ℕ) := (a i).source
  let V (i : ℕ) := (a i).target
  let Y (i : ℕ) (z : ℝ × Plane) := F (z.1, p i z.2)
  let d (i : ℕ) (z : ℝ × Plane) :=
    (I ×ˢ V i).indicator (fun w ↦ ENNReal.ofReal (surfaceDensity (Y i) spaceFrame w)) z
  let hB (i : ℕ) : MeasurableSet (disjointed U i) :=
    MeasurableSet.disjointed (fun j ↦ (a j).open_source.measurableSet) i
  have hMeas (i : ℕ) : Measurable (d i) :=
    measurable_spacetime_surfaceDensity (hI.prod (a i).open_target) (hF i)
  have hDens (i : ℕ) (s : ℝ) (hs : s ∈ I) :
      (fun w ↦ d i (s, w)) = coareaAreaDensity (fun z ↦ F (s, p i z)) (V i) := by
    ext w
    by_cases hw : w ∈ V i
    · have hsw : (s, w) ∈ I ×ˢ V i := ⟨hs, hw⟩
      have hDi := ((hF i).differentiableOn one_ne_zero).differentiableAt
        ((hI.prod (a i).open_target).mem_nhds hsw)
      simp only [d, coareaAreaDensity, indicator_of_mem hsw, indicator_of_mem hw]
      exact congrArg ENNReal.ofReal (surfaceDensity_spatial_slice hDi).symm
    · change (I ×ˢ V i).indicator _ (s, w) = (V i).indicator _ w
      rw [indicator_of_notMem (fun (h : (s, w) ∈ I ×ˢ V i) ↦ hw h.2), indicator_of_notMem hw]
  let κ (i : ℕ) : Kernel ℝ Plane := (Kernel.const ℝ volume).withDensity (fun s z ↦ d i (s, z))
  let ν (i : ℕ) : Kernel ℝ M := ((κ i).map (p i)).restrict (hB i)
  have hFin (i : ℕ) (s : ℝ) (z : Plane) : d i (s, z) ≠ (⊤ : ℝ≥0∞) := by
    dsimp only [d]
    by_cases hsz : (s, z) ∈ I ×ˢ V i
    · rw [indicator_of_mem hsz]
      exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hsz]
      exact ENNReal.zero_ne_top
  let (i : ℕ) : IsSFiniteKernel (κ i) :=
    Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ (volume : Measure Plane)) (hFin i)
  let (i : ℕ) : IsSFiniteKernel (ν i) := inferInstanceAs
    (IsSFiniteKernel (((κ i).map (p i)).restrict (hB i)))
  refine ⟨Kernel.sum ν, inferInstance, ?_⟩
  intro s hs
  rw [Kernel.sum_apply]
  congr 1
  funext i
  rw [show ν i = ((κ i).map (p i)).restrict (hB i) from rfl,
    Kernel.restrict_apply, Kernel.map_apply _ (hp i), show κ i = _ from rfl,
    Kernel.withDensity_apply _ (hMeas i), Kernel.const_apply, hDens i s hs]

/-- Compatible smoothly varying material coordinates give a time kernel
whose restrictions are the individual chart area measures. -/
public theorem exists_material_gramArea_kernel_restrict {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {I : Set ℝ} (hI : IsOpen I)
    (a : ℕ → OpenPartialHomeomorph M Plane)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : ℝ × M → E)
    (hF : ∀ i, ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ F (z.1, p i z.2)) (I ×ˢ (a i).target)) :
    ∃ μ : Kernel ℝ M, IsSFiniteKernel μ ∧ ∀ s ∈ I, ∀ i,
      (μ s).restrict (a i).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s, p i z)) (a i).target)).map (p i) := by
  obtain ⟨μ, hμFin, hμ⟩ := exists_material_gramArea_kernel hI a p hp F hF
  refine ⟨μ, hμFin, fun s hs i ↦ ?_⟩
  let U (j : ℕ) := (a j).source
  let V (j : ℕ) := (a j).target
  let A (j : ℕ) := (volume.withDensity (coareaAreaDensity (fun z ↦ F (s, p j z)) (V j))).map (p j)
  have hS (j : ℕ) : (A j).restrict (U j) = A j := by
    apply withDensity_map_restrict_chart_eq (p j) (hp j) (a j).open_source.measurableSet
    intro z hz
    rw [hInv j hz]
    exact (a j).map_target hz
  have hSmooth (j : ℕ) : ContDiffOn ℝ 1 (fun z ↦ F (s, p j z)) (V j) := by
    change ContDiffOn ℝ 1 ((fun z : ℝ × Plane ↦ F (z.1, p j z.2)) ∘ fun z ↦ (s, z)) (V j)
    exact (hF j).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ ⟨hs, hz⟩)
  rw [hμ s hs]
  apply sum_restrict_disjointed_restrict_eq_of_overlap U (fun j ↦ (a j).open_source.measurableSet) A hS
  intro j k
  exact restrict_area_eq_of_material_chart_overlap (a j) (a k) (ha j k) (hp j) (hp k)
    (hInv j) (hInv k) (fun x ↦ F (s, x)) (hSmooth k)

end LeanGeometry.Ilmanen1995
