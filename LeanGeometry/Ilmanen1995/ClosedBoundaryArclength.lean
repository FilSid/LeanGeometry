module

public import LeanGeometry.Ilmanen1995.Fenchel
public import LeanGeometry.Ilmanen1995.SliceLength
import LeanGeometry.Ilmanen1995.GlobalMaterialCoarea
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Arclength of closed material boundary components

A once-around parametrization of each component gives exactly the material
coarea slice measure when the component images partition the fiber. The
measures count separate sheets at coincident ambient points separately.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ

variable {M E ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem withDensity_coareaSlice_eq_curve
    {G : Plane → E} {V : Set Plane} (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G V) (r : ℝ) :
    (volume.withDensity (fun s ↦ coareaSliceDensity G V (r,s))) =
      (volume.restrict {s | (r,s) ∈ V}).withDensity
        (fun s ↦ ENNReal.ofReal ‖deriv (fun y ↦ G (r,y)) s‖) := by
  let A := {s | (r,s) ∈ V}
  have hA : MeasurableSet A := measurable_prodMk_left hV.measurableSet
  change (volume.withDensity (A.indicator (fun s ↦ ENNReal.ofReal ‖fderiv ℝ G (r,s) (0,1)‖))) = _
  rw [withDensity_indicator hA]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hA] with s hs
  rw [deriv_prod_fixed_fst G ((hG.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hs))]

/-- The component arclength measure on one regular product chart equals the
coarea chart's slice measure. The half-open parameter intervals include
each material point once, including the point used to close each curve. -/
public theorem restrict_sum_arclength_eq_coareaSlice_of_product_chart [Countable ι]
    (ρ : M → ℝ) (r : ℝ) (F : M → E) (e : OpenPartialHomeomorph M Plane)
    (he : EqOn (Prod.fst ∘ e) ρ e.source)
    (p : Plane → M) (hp : Measurable p) (hInv : EqOn p e.symm e.target)
    (hF : ContDiffOn ℝ 1 (F ∘ p) e.target)
    (c : ι → ℝ → M) (a b : ι → ℝ)
    (hc : ∀ i, Continuous (c i))
    (hLevel : ∀ i s, ρ (c i s) = r)
    (hInj : ∀ i, InjOn (c i) (Ioc (a i) (b i)))
    (hDisj : Pairwise (Disjoint on fun i ↦ c i '' Ioc (a i) (b i)))
    (hCover : ρ ⁻¹' {r} ⊆ ⋃ i, c i '' Ioc (a i) (b i))
    (hCoord : ∀ i, ContDiffOn ℝ 1 (Prod.snd ∘ e ∘ c i) (c i ⁻¹' e.source)) :
    (Measure.sum fun i ↦ ((volume.restrict (Ioc (a i) (b i))).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i)).restrict e.source =
    (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p) e.target (r,s))).map
      (fun s ↦ p (r,s)) := by
  let S (i : ι) := Ioc (a i) (b i) ∩ c i ⁻¹' e.source
  let U := {y | (r,y) ∈ e.target}
  let φ (i : ι) := Prod.snd ∘ e ∘ c i
  let P (y : ℝ) := p (r,y)
  let G (y : ℝ) := (F ∘ p) (r,y)
  let d (y : ℝ) := ENNReal.ofReal ‖deriv G y‖
  have hP : Measurable P := hp.comp measurable_prodMk_left
  have hO (i : ι) : IsOpen (c i ⁻¹' e.source) := e.open_source.preimage (hc i)
  have hS (i : ι) : MeasurableSet (S i) := measurableSet_Ioc.inter (hO i).measurableSet
  have hPair (i : ι) (s : ℝ) (hs : c i s ∈ e.source) : (r, φ i s) = e (c i s) :=
    Prod.ext ((he hs).trans (hLevel i s)).symm rfl
  have hTo (i : ι) (s : ℝ) (hs : c i s ∈ e.source) : φ i s ∈ U := by
    change (r, φ i s) ∈ e.target
    rw [hPair i s hs]
    exact e.map_source hs
  have hPoint (i : ι) (s : ℝ) (hs : c i s ∈ e.source) : c i s = P (φ i s) := by
    change c i s = p (r, φ i s)
    rw [hPair i s hs, hInv (e.map_source hs), e.left_inv hs]
  have hφ (i : ι) : InjOn (φ i) (S i) := by
    intro s hs t ht hst
    exact hInj i hs.1 ht.1 ((hPoint i s hs.2).trans (hst ▸ (hPoint i t ht.2).symm))
  have hImage (i : ι) : MeasurableSet (φ i '' S i) :=
    (hS i).image_of_continuousOn_injOn ((hCoord i).continuousOn.mono inter_subset_right) (hφ i)
  have hDisjoint : Pairwise (Disjoint on fun i ↦ φ i '' S i) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
    have hst : c j t = c i s := (hPoint j t ht.2).trans (hEq ▸ (hPoint i s hs.2).symm)
    exact disjoint_left.mp (hDisj hij) (mem_image_of_mem _ hs.1) (hst ▸ mem_image_of_mem _ ht.1)
  have hUnion : (⋃ i, φ i '' S i) = U := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hy
      exact hTo i s hs.2
    · intro hy
      have hy' : (r,y) ∈ e.target := hy
      have hPx : P y ∈ e.source := by
        change p (r,y) ∈ e.source
        rw [hInv hy']
        exact e.map_target hy'
      have hBack : e (P y) = (r,y) := by
        change e (p (r,y)) = (r,y)
        rw [hInv hy', e.right_inv hy']
      have hLev : P y ∈ ρ ⁻¹' {r} := by
        change ρ (P y) = r
        exact (he hPx).symm.trans (congrArg Prod.fst hBack)
      obtain ⟨i, s, hs, hEq⟩ := mem_iUnion.mp (hCover hLev)
      have hs' : c i s ∈ e.source := hEq ▸ hPx
      refine mem_iUnion.mpr ⟨i, ⟨s, ⟨hs, hs'⟩, ?_⟩⟩
      change (e (c i s)).2 = y
      rw [hEq, hBack]
  have hDiff (i : ι) (s : ℝ) (hs : s ∈ S i) : DifferentiableAt ℝ (φ i) s :=
    ((hCoord i).differentiableOn one_ne_zero).differentiableAt ((hO i).mem_nhds hs.2)
  have hCurve (y : ℝ) (hy : y ∈ U) : DifferentiableAt ℝ G y := by
    have hh := (hF.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds hy)
    have hpair : HasDerivAt (fun x : ℝ ↦ (r,x)) (0,1) y :=
      (hasDerivAt_const y r).prodMk (hasDerivAt_id y)
    exact hh.comp y hpair.differentiableAt
  have hPiece (i : ι) :
      ((volume.restrict (Ioc (a i) (b i))).withDensity
        (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖) |>.map (c i) |>.restrict e.source) =
        ((volume.restrict (φ i '' S i)).withDensity d).map P := by
    rw [Measure.restrict_map (hc i).measurable e.open_source.measurableSet,
      restrict_withDensity (hO i).measurableSet, Measure.restrict_restrict (hO i).measurableSet,
      inter_comm (c i ⁻¹' e.source)]
    apply map_withDensity_curve_length_reparam (hc i).measurable hP (F ∘ c i) G (hS i)
      (φ i) (hφ i) rfl (hDiff i) (fun s hs ↦ hCurve (φ i s) (hTo i s hs.2)) _ (fun s hs ↦ hPoint i s hs.2)
    intro s hs
    filter_upwards [(hO i).eventually_mem hs.2] with t ht
    exact congrArg F (hPoint i t ht)
  rw [Measure.restrict_sum _ e.open_source.measurableSet,
    withDensity_coareaSlice_eq_curve e.open_target hF]
  simp_rw [hPiece]
  have hUnionMeasure : Measure.sum (fun i ↦ volume.restrict (φ i '' S i)) = volume.restrict U := by
    rw [← Measure.restrict_iUnion hDisjoint hImage, hUnion]
  ext B hB
  simp only [Measure.sum_apply _ hB, Measure.map_apply hP hB, ← Measure.sum_apply _ (hP hB),
    ← withDensity_sum, hUnionMeasure]
  change _ = ((volume.restrict U).withDensity d).map P B
  rw [Measure.map_apply hP hB]

/-- A material coarea slice equals the sum of arclength measures of a
family of once-around parametrizations covering the whole regular fiber.
The smooth compatibility assumptions concern their ordinary coordinates,
so no identification of measures is required as an input. -/
public theorem material_coarea_slice_eq_sum_closed_arclength [Countable ι]
    (ρ : M → ℝ) (hρ : Measurable ρ) (r : ℝ) (F : M → E)
    (e : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (he : ∀ j, EqOn (Prod.fst ∘ e j) ρ (e j).source)
    (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (e j).symm (e j).target)
    (hF : ∀ j, ContDiffOn ℝ 1 (F ∘ p j) (e j).target)
    (slice : Measure M) (hSlice : slice.restrict (ρ ⁻¹' {r}) = slice)
    (hArc : ∀ j, slice.restrict (e j).source =
      (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p j) (e j).target (r,s))).map
        (fun s ↦ p j (r,s)))
    (hCharts : ρ ⁻¹' {r} ⊆ ⋃ j, (e j).source)
    (c : ι → ℝ → M) (a b : ι → ℝ)
    (hc : ∀ i, Continuous (c i))
    (hLevel : ∀ i s, ρ (c i s) = r)
    (hInj : ∀ i, InjOn (c i) (Ioc (a i) (b i)))
    (hDisj : Pairwise (Disjoint on fun i ↦ c i '' Ioc (a i) (b i)))
    (hCover : ρ ⁻¹' {r} ⊆ ⋃ i, c i '' Ioc (a i) (b i))
    (hCoord : ∀ i j, ContDiffOn ℝ 1 (Prod.snd ∘ e j ∘ c i) (c i ⁻¹' (e j).source)) :
    slice = Measure.sum fun i ↦ ((volume.restrict (Ioc (a i) (b i))).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i) := by
  let A := ρ ⁻¹' {r}
  let U := ⋃ j, (e j).source
  let ν (i : ι) := ((volume.restrict (Ioc (a i) (b i))).withDensity
    (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i)
  have hA : MeasurableSet A := hρ (measurableSet_singleton r)
  have hν (i : ι) : (ν i).restrict A = ν i := by
    have hdom : Ioc (a i) (b i) ⊆ c i ⁻¹' A := fun s _ ↦ hLevel i s
    rw [show ν i = _ from rfl, Measure.restrict_map (hc i).measurable hA,
      restrict_withDensity ((hc i).measurable hA), Measure.restrict_restrict ((hc i).measurable hA),
      inter_comm (c i ⁻¹' A), inter_eq_left.mpr hdom]
  have hνAll : (Measure.sum ν).restrict A = Measure.sum ν := by
    rw [Measure.restrict_sum ν hA]
    simp_rw [hν]
  apply measure_eq_of_restrict_countable_cover_eq (fun j ↦ (e j).source) (fun j ↦ (e j).open_source.measurableSet)
  · apply le_antisymm Measure.restrict_le_self
    calc
      slice = slice.restrict A := hSlice.symm
      _ ≤ slice.restrict U := Measure.restrict_mono hCharts le_rfl
  · apply le_antisymm Measure.restrict_le_self
    calc
      Measure.sum ν = (Measure.sum ν).restrict A := hνAll.symm
      _ ≤ (Measure.sum ν).restrict U := Measure.restrict_mono hCharts le_rfl
  · intro j
    rw [hArc j]
    exact (restrict_sum_arclength_eq_coareaSlice_of_product_chart ρ r F (e j) (he j)
      (p j) (hp j) (hInv j) (hF j) c a b hc hLevel hInj hDisj hCover (fun i ↦ hCoord i j)).symm

/-- A real material integrand, including signed geodesic curvature, can
be integrated against the slice by integrating its pullbacks against speed
on the component intervals. -/
public theorem integral_material_arclength_eq_sum [Fintype ι]
    (slice : Measure M) (F : M → E) (c : ι → ℝ → M) (a b : ι → ℝ)
    (hc : ∀ i, Continuous (c i)) (hγ : ∀ i, ContDiff ℝ 1 (F ∘ c i))
    (hArc : slice = Measure.sum fun i ↦ ((volume.restrict (Ioc (a i) (b i))).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i))
    (κ : M → ℝ) (hκ : Measurable κ) (hκInt : Integrable κ slice) :
    (∫ x, κ x ∂slice) = ∑ i, ∫ s in Ioc (a i) (b i), κ (c i s) * ‖deriv (F ∘ c i) s‖ := by
  classical
  rw [hArc, integral_sum_measure (hArc ▸ hκInt), tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hd : Measurable (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖) :=
    ((hγ i).continuous_deriv le_rfl).norm.measurable.ennreal_ofReal
  rw [integral_map (hc i).measurable.aemeasurable hκ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul, mul_comm]

/-- Fenchel's lower bound for the total norm of the ambient curve curvature
on the material level. Regularity makes the curvature integrable, and the
finite sum uses one contribution for each separate component. -/
public theorem fenchel_total_material_arclength [Fintype ι] [CompleteSpace E]
    (slice : Measure M) (F : M → E) (c : ι → ℝ → M) (a b : ι → ℝ)
    (hc : ∀ i, Continuous (c i)) (hab : ∀ i, a i < b i)
    (hγ : ∀ i, ContDiff ℝ 2 (F ∘ c i))
    (hReg : ∀ i s, s ∈ Icc (a i) (b i) → deriv (F ∘ c i) s ≠ 0)
    (hClosed : ∀ i, (F ∘ c i) (b i) = (F ∘ c i) (a i))
    (hTangent : ∀ i, NormedSpace.normalize (deriv (F ∘ c i) (b i)) =
      NormedSpace.normalize (deriv (F ∘ c i) (a i)))
    (hArc : slice = Measure.sum fun i ↦ ((volume.restrict (Ioc (a i) (b i))).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i))
    (κ : M → ℝ) (hκ : Measurable κ)
    (hκChart : ∀ i s, s ∈ Ioc (a i) (b i) → κ (c i s) = ‖curveCurvatureVector (F ∘ c i) s‖) :
    Integrable κ slice ∧ 2 * Real.pi * (Fintype.card ι : ℝ) ≤ ∫ x, κ x ∂slice := by
  classical
  let γ (i : ι) := F ∘ c i
  let d (i : ι) (s : ℝ) := ENNReal.ofReal ‖deriv (γ i) s‖
  let m (i : ι) := (volume.restrict (Ioc (a i) (b i))).withDensity (d i)
  have hInt (i : ι) : Integrable κ ((m i).map (c i)) := by
    rw [integrable_map_measure hκ.aestronglyMeasurable (hc i).measurable.aemeasurable]
    have hγ' : ContDiff ℝ 1 (deriv (γ i)) := (hγ i).deriv'
    have hd : Measurable (d i) := hγ'.continuous.norm.measurable.ennreal_ofReal
    rw [show m i = _ from rfl, integrable_withDensity_iff_integrable_smul' hd
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let U := {s | deriv (γ i) s ≠ 0}
    let N (s : ℝ) := NormedSpace.normalize (deriv (γ i) s)
    have hU : IsOpen U := isOpen_ne_fun hγ'.continuous continuous_const
    have hN : ContDiffOn ℝ 1 N U := by
      have hSpeed := hγ'.contDiffOn (s := U) |>.norm ℝ (fun _ hx ↦ hx)
      exact (hSpeed.inv (fun _ hx ↦ norm_ne_zero_iff.mpr hx)).smul hγ'.contDiffOn
    have hNorm : ContinuousOn (fun s ↦ ‖deriv N s‖) (Icc (a i) (b i)) :=
      ((hN.deriv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.mono (hReg i)).norm
    have hM : IntegrableOn (fun s ↦ ‖deriv N s‖) (Ioc (a i) (b i)) volume :=
      (hNorm.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
    refine hM.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    change ‖deriv N s‖ = (d i s).toReal • κ (c i s)
    rw [hκChart i s hs, ← norm_curveCurvatureVector_mul_speed (γ i)
      (hReg i s (Ioc_subset_Icc_self hs)), show (d i s).toReal = ‖deriv (γ i) s‖ from
      ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul, mul_comm]
  have hκInt : Integrable κ slice := by
    rw [hArc]
    exact integrable_sum_measure hInt (hasSum_fintype _).summable
  refine ⟨hκInt, ?_⟩
  rw [integral_material_arclength_eq_sum slice F c a b hc (fun i ↦ (hγ i).of_le (by norm_num))
    hArc κ hκ hκInt]
  have hBound := fenchel_sum_curvatureVector_integral Finset.univ γ a b (fun i _ ↦ hab i)
    (fun i _ ↦ hγ i) (fun i _ s hs ↦ hReg i s hs) (fun i _ ↦ hClosed i) (fun i _ ↦ hTangent i)
  have hBound' : 2 * Real.pi * (Fintype.card ι : ℝ) ≤
      ∑ i, ∫ s in a i..b i, ‖curveCurvatureVector (γ i) s‖ * ‖deriv (γ i) s‖ := by
    simpa only [Finset.card_univ] using hBound
  refine hBound'.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le (hab i).le]
  exact setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦
    congrArg (fun t : ℝ ↦ t * ‖deriv (γ i) s‖) (hκChart i s hs).symm)

end LeanGeometry.Ilmanen1995
