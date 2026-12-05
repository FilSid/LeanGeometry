module

public import LeanGeometry.Ilmanen1995.MaterialCriticalCoarea
public import LeanGeometry.Ilmanen1995.InwardConormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic.FinCases

/-! # Radial coarea away from the center

The radius of a smooth immersion is smooth on the positive-radius domain.
Its intrinsic gradient is the tangent projection of the radial unit vector,
which is the factor appearing in the normal curvature bound.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-- On a positive-radius material atlas, apply coarea to the radius of the
immersion itself. The coarea weight is the magnitude of the projection of
the radial unit vector to the supplied immersed tangent planes. The output
includes the material arc measures, their support on the radius fibers,
and regularity of the full fibers at almost every radius. The open annulus
is one such material domain. -/
public theorem exists_lintegral_coarea_radial_material_atlas {M E : Type*}
    [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ i, (a i).source) = univ)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : M → E) (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target)
    (hImm : ∀ i z, z ∈ (a i).target → Injective (fderiv ℝ (F ∘ p i) z))
    (hPos : ∀ x, 0 < ‖F x‖)
    (T : M → Submodule ℝ E) (hT : ∀ i z, z ∈ (a i).target →
      T (p i z) = LinearMap.range (fderiv ℝ (F ∘ p i) z).toLinearMap)
    (g : M → ℝ≥0∞) (hg : Measurable g)
    (hGrad : ∀ x, g x = ENNReal.ofReal ‖(T x).starProjection (‖F x‖⁻¹ • F x)‖) :
    let ρ := fun x ↦ ‖F x‖
    let U (i : ℕ) := (a i).source
    let area (i : ℕ) := (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i)
    let μ := Measure.sum fun i ↦ (area i).restrict (disjointed U i)
    let reg := {x : M | ∃ i, x ∈ U i ∧ fderiv ℝ (ρ ∘ p i) (a i x) ≠ 0}
    (∀ i, μ.restrict (U i) = area i) ∧ Measurable ρ ∧
      ∃ (e : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M) (slice : ℝ → Measure M),
        (⋃ i, (e i).source) = reg ∧
        (∀ i, Measurable (q i) ∧ EqOn (q i) (e i).symm (e i).target ∧
          EqOn (Prod.fst ∘ e i) ρ (e i).source) ∧
        (∀ i u, (slice u).restrict (e i).source =
          (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ q i) (e i).target (u, s))).map
            (fun s ↦ q i (u, s))) ∧
        (∀ u, (slice u).restrict (reg ∩ ρ ⁻¹' {u}) = slice u) ∧
        (∀ u, (slice u).restrict (ρ ⁻¹' {u}) = slice u) ∧
        (∀ᵐ u : ℝ ∂volume, ρ ⁻¹' {u} ⊆ reg) ∧
        ∀ w : M → ℝ≥0∞, Measurable w →
          Measurable (fun u ↦ ∫⁻ x, w x ∂slice u) ∧
          (∫⁻ x, w x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, w x ∂slice u := by
  let ρ := fun x ↦ ‖F x‖
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, (a i).source from hCover.symm ▸ mem_univ x)
    have hFy : ContinuousAt (F ∘ p i) (a i x) :=
      (hF i).continuousOn.continuousAt ((a i).open_target.mem_nhds ((a i).map_source hi))
    have hax : ContinuousAt (a i) x :=
      (a i).continuousOn.continuousAt ((a i).open_source.mem_nhds hi)
    apply (hFy.comp hax).congr_of_eventuallyEq
    filter_upwards [(a i).open_source.eventually_mem hi] with y hy
    change F y = F (p i (a i y))
    rw [hInv i ((a i).map_source hy), (a i).left_inv hy]
  have hρ : Measurable ρ := hFcont.norm.measurable
  have hρchart (i : ℕ) : ContDiffOn ℝ 2 (ρ ∘ p i) (a i).target :=
    (hF i).norm ℝ (fun z _ ↦ norm_ne_zero_iff.mp (hPos (p i z)).ne')
  have hFrame : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
    funext j
    fin_cases j <;> simp
  have hWeight (i : ℕ) (z : Plane) (hz : z ∈ (a i).target) :
      g (p i z) = ENNReal.ofReal ‖Huisken1990.chartGradient (F ∘ p i) frame (ρ ∘ p i) z‖ := by
    have hDiff : DifferentiableAt ℝ (F ∘ p i) z :=
      ((hF i).differentiableOn (by norm_num)).differentiableAt ((a i).open_target.mem_nhds hz)
    have hzPos : (F ∘ p i) z ≠ 0 := norm_ne_zero_iff.mp (hPos (p i z)).ne'
    rw [hGrad, hT i z hz, hFrame]
    exact congrArg (fun v : E ↦ ENNReal.ofReal ‖v‖)
      (chartGradient_norm_eq_starProjection (Module.Basis.finTwoProd ℝ) hDiff hzPos (hImm i z hz)).symm
  obtain ⟨hArea, e, q, slice, hReg, hCharts, hArc, hSupport, hAeRegular, hCoarea⟩ :=
    exists_lintegral_coarea_material_atlas a hCover ha p hp hInv F (fun i ↦ (hF i).of_le (by norm_num))
      hImm ρ hρ hρchart g hg hWeight
  refine ⟨hArea, hρ, e, q, slice, hReg, hCharts, hArc, hSupport, ?_, hAeRegular, hCoarea⟩
  intro u
  exact le_antisymm Measure.restrict_le_self
    ((hSupport u).ge.trans (Measure.restrict_mono inter_subset_right le_rfl))

end LeanGeometry.Ilmanen1995
