module

public import LeanGeometry.Ilmanen1995.RegularBallNativeSphereMeasure
public import LeanGeometry.Ilmanen1995.NormalizedRadialCoarea
import LeanGeometry.Ilmanen1995.ScaledSliceDensity

/-! # Identifying native physical arclength with normalized radial coarea -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal unitInterval

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {M E A : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {R u : ℝ}
  {D : RegularBallCoordinateArrangement S y (R*u)}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y (R*u) \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

/-- The radius (R u) physical boundary of the native mesh has the
same length measure as the normalized coarea kernel at (u) multiplied
by (R). The comparison is on the material carrier, with the same
chart inverses and the same original side parameters on both sides. -/
public theorem IndexedRegularBallCut.nativeBoundaryArclength_eq_scaled_normalizedSlice
    {EB : Type*} [Countable EB] (side : EB → C.Triangle × Fin 3)
    (hR : 0 < R) (hu : 1 < u)
    (e : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M) (slice : ℝ → Measure M) :
    let Fr (x : M) := R⁻¹ • (S.position x-y)
    let ρ (x : M) := ‖S.position x-y‖ / R
    let f := (smoothAnnularRadius : E → ℝ) ∘ Fr
    (∀ j, Measurable (q j)) →
    (∀ j, EqOn (q j) (e j).symm (e j).target) →
    (∀ j, EqOn (Prod.fst ∘ e j) f (e j).source) →
    (∀ j, ContDiffOn ℝ 1 (Fr ∘ q j) (e j).target) →
    (∀ i j, ContDiffOn ℝ 1 ((S.charts i).symm.trans (e j))
      ((S.charts i).symm.trans (e j)).source) →
    ((slice u).restrict (ρ ⁻¹' {u}) = slice u) →
    (∀ j, (slice u).restrict (e j).source =
      (volume.withDensity (fun s ↦ coareaSliceDensity (Fr ∘ q j) (e j).target (u,s))).map
        (fun s ↦ q j (u,s))) →
    (ρ ⁻¹' {u} ⊆ ⋃ j, (e j).source) →
    (∀ i, MapsTo (C.materialEdge (side i)) J° (S.position ⁻¹' Metric.sphere y (R*u))) →
    Pairwise (Disjoint on fun i ↦ C.materialEdge (side i) '' J°) →
    ∀ N : Set M, N.Countable →
      ((S.position ⁻¹' Metric.sphere y (R*u)) \ N ⊆ ⋃ i, C.materialEdge (side i) '' J°) →
      C.nativeBoundaryArclength side = ENNReal.ofReal R • slice u := by
  intro Fr ρ f hq hInv he hFr hTrans hSupp hKernel hCharts hLevel hDisj N hN hCover
  have hFrC : Continuous Fr := continuous_const.smul (S.proper.continuous.sub continuous_const)
  have hf : Measurable f :=
    ((contDiff_smoothAnnularRadius (n := 1)).continuous.comp hFrC).measurable
  have hNorm (x : M) : ‖Fr x‖ = ρ x := by
    change ‖R⁻¹ • (S.position x-y)‖ = ‖S.position x-y‖ / R
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),div_eq_inv_mul]
  have hFiber : f ⁻¹' {u} = ρ ⁻¹' {u} := by
    ext x
    change smoothAnnularRadius (Fr x) = u ↔ ρ x = u
    rw [← hNorm]
    exact smoothAnnularRadius_eq_iff (Fr x) hu
  have hRhoSphere : ρ ⁻¹' {u} = S.position ⁻¹' Metric.sphere y (R*u) := by
    ext x
    change ‖S.position x-y‖ / R = u ↔ dist (S.position x) y = R*u
    rw [dist_eq_norm,div_eq_iff hR.ne',mul_comm u R]
  have hPosition (j : ℕ) : ContDiffOn ℝ 1 (S.position ∘ q j) (e j).target := by
    have heq : S.position ∘ q j = fun z ↦ R • (Fr ∘ q j) z + y := by
      funext z
      simp [Fr,smul_smul,hR.ne']
    rw [heq]
    exact (contDiffOn_const.smul (hFr j)).add contDiffOn_const
  let μ := ENNReal.ofReal R • slice u
  have hμ : μ.restrict (f ⁻¹' {u}) = μ := by
    rw [show μ = _ from rfl,Measure.restrict_smul,hFiber,hSupp]
  have hArc (j : ℕ) : μ.restrict (e j).source =
      (volume.withDensity (fun s ↦ coareaSliceDensity (S.position ∘ q j) (e j).target (u,s))).map
        (fun s ↦ q j (u,s)) := by
    have hm : Measurable (fun s : ℝ ↦ q j (u,s)) := (hq j).comp (measurable_const.prodMk measurable_id)
    rw [show μ = _ from rfl,Measure.restrict_smul,hKernel,
      ← Measure.map_smul _ hm.aemeasurable,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 2
    funext t
    exact scaled_coareaSliceDensity (S.position ∘ q j) (e j).target (e j).open_target
      (hPosition j) hR y _
  have h := C.sphereSlice_eq_sum_materialEdge_arclength side f hf u (hFiber.trans hRhoSphere)
    e q he hq hInv hPosition hTrans μ hμ hArc (hFiber.symm ▸ hCharts) hLevel hDisj N hN hCover
  exact h.symm

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
