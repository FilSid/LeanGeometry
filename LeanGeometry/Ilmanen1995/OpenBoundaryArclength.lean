module

public import LeanGeometry.Ilmanen1995.ClosedBoundaryArclength
import all LeanGeometry.Ilmanen1995.ClosedBoundaryArclength
import LeanGeometry.Ilmanen1995.GlobalMaterialCoarea
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Arclength of separate open boundary pieces -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ

variable {M E ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coarea length on a regular product chart is the sum of the speed
measures of the chart-compatible, disjoint open arcs. A countable set
of omitted material points contributes zero measure. -/
public theorem restrict_sum_open_arclength_eq_coareaSlice_of_product_chart [Countable ι]
    (ρ : M → ℝ) (r : ℝ) (F : M → E) (e : OpenPartialHomeomorph M Plane)
    (he : EqOn (Prod.fst ∘ e) ρ e.source)
    (p : Plane → M) (hp : Measurable p) (hInv : EqOn p e.symm e.target)
    (hF : ContDiffOn ℝ 1 (F ∘ p) e.target)
    (c : ι → ℝ → M) (a b : ι → ℝ)
    (hc : ∀ i, ContinuousOn (c i) (Ioo (a i) (b i)))
    (hcM : ∀ i, Measurable (c i))
    (hLevel : ∀ i s, s ∈ Ioo (a i) (b i) → ρ (c i s) = r)
    (hInj : ∀ i, InjOn (c i) (Ioo (a i) (b i)))
    (hDisj : Pairwise (Disjoint on fun i ↦ c i '' Ioo (a i) (b i)))
    (N : Set M) (hN : N.Countable)
    (hCover : ρ ⁻¹' {r} \ N ⊆ ⋃ i, c i '' Ioo (a i) (b i))
    (hCoord : ∀ i, ContDiffOn ℝ 1 (Prod.snd ∘ e ∘ c i) (Ioo (a i) (b i) ∩ c i ⁻¹' e.source)) :
    (Measure.sum fun i ↦ ((volume.restrict (Ioo (a i) (b i))).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i)).restrict e.source =
    (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p) e.target (r,s))).map
      (fun s ↦ p (r,s)) := by
  let S (i : ι) := Ioo (a i) (b i) ∩ c i ⁻¹' e.source
  let U := {y | (r,y) ∈ e.target}
  let φ (i : ι) := Prod.snd ∘ e ∘ c i
  let P (y : ℝ) := p (r,y)
  let G (y : ℝ) := (F ∘ p) (r,y)
  let d (y : ℝ) := ENNReal.ofReal ‖deriv G y‖
  have hP : Measurable P := hp.comp measurable_prodMk_left
  have hO (i : ι) : IsOpen (S i) := (hc i).isOpen_inter_preimage isOpen_Ioo e.open_source
  have hS (i : ι) : MeasurableSet (S i) := (hO i).measurableSet
  have hPair (i : ι) (s : ℝ) (hs : s ∈ S i) : (r, φ i s) = e (c i s) :=
    Prod.ext ((he hs.2).trans (hLevel i s hs.1)).symm rfl
  have hTo (i : ι) (s : ℝ) (hs : s ∈ S i) : φ i s ∈ U := by
    change (r, φ i s) ∈ e.target
    rw [hPair i s hs]
    exact e.map_source hs.2
  have hPoint (i : ι) (s : ℝ) (hs : s ∈ S i) : c i s = P (φ i s) := by
    change c i s = p (r, φ i s)
    rw [hPair i s hs, hInv (e.map_source hs.2), e.left_inv hs.2]
  have hφ (i : ι) : InjOn (φ i) (S i) := by
    intro s hs t ht hst
    exact hInj i hs.1 ht.1 ((hPoint i s hs).trans (hst ▸ (hPoint i t ht).symm))
  have hImage (i : ι) : MeasurableSet (φ i '' S i) :=
    (hS i).image_of_continuousOn_injOn (hCoord i).continuousOn (hφ i)
  have hDisjoint : Pairwise (Disjoint on fun i ↦ φ i '' S i) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
    have hst : c j t = c i s := (hPoint j t ht).trans (hEq ▸ (hPoint i s hs).symm)
    exact disjoint_left.mp (hDisj hij) (mem_image_of_mem _ hs.1) (hst ▸ mem_image_of_mem _ ht.1)
  have hInside : (⋃ i, φ i '' S i) ⊆ U := by
    intro y hy
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hy
    exact hTo i s hs
  have hUpre : InjOn P U := by
    intro y hy z hz heq
    have hPY : e (P y) = (r,y) := by
      change e (p (r,y)) = (r,y)
      rw [hInv hy,e.right_inv hy]
    have hPZ : e (P z) = (r,z) := by
      change e (p (r,z)) = (r,z)
      rw [hInv hz,e.right_inv hz]
    exact congrArg Prod.snd (hPY.symm.trans ((congrArg e heq).trans hPZ))
  have hExceptional : (U ∩ P ⁻¹' N).Countable :=
    (show MapsTo P (U ∩ P ⁻¹' N) N from fun _ h ↦ h.2).countable_of_injOn
      (hUpre.mono inter_subset_left) hN
  have hFull : U \ (U ∩ P ⁻¹' N) ⊆ ⋃ i, φ i '' S i := by
      rintro y ⟨hy,hn⟩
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
      obtain ⟨i, s, hs, hEq⟩ := mem_iUnion.mp (hCover ⟨hLev,fun hh ↦ hn ⟨hy,hh⟩⟩)
      have hs' : c i s ∈ e.source := hEq ▸ hPx
      refine mem_iUnion.mpr ⟨i, ⟨s, ⟨hs, hs'⟩, ?_⟩⟩
      change (e (c i s)).2 = y
      rw [hEq, hBack]
  have hDiff (i : ι) (s : ℝ) (hs : s ∈ S i) : DifferentiableAt ℝ (φ i) s :=
    ((hCoord i).differentiableOn one_ne_zero).differentiableAt ((hO i).mem_nhds hs)
  have hCurve (y : ℝ) (hy : y ∈ U) : DifferentiableAt ℝ G y := by
    have hh := (hF.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds hy)
    have hpair : HasDerivAt (fun x : ℝ ↦ (r,x)) (0,1) y :=
      (hasDerivAt_const y r).prodMk (hasDerivAt_id y)
    exact hh.comp y hpair.differentiableAt
  have hPiece (i : ι) :
      ((volume.restrict (Ioo (a i) (b i))).withDensity
        (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖) |>.map (c i) |>.restrict e.source) =
        ((volume.restrict (φ i '' S i)).withDensity d).map P := by
    rw [Measure.restrict_map (hcM i) e.open_source.measurableSet,
      restrict_withDensity (hcM i e.open_source.measurableSet),
      Measure.restrict_restrict (hcM i e.open_source.measurableSet),
      inter_comm (c i ⁻¹' e.source)]
    apply map_withDensity_curve_length_reparam (hcM i) hP (F ∘ c i) G (hS i)
      (φ i) (hφ i) rfl (hDiff i) (fun s hs ↦ hCurve (φ i s) (hTo i s hs)) _ (fun s hs ↦ hPoint i s hs)
    intro s hs
    filter_upwards [(hO i).eventually_mem hs] with t ht
    exact congrArg F (hPoint i t ht)
  rw [Measure.restrict_sum _ e.open_source.measurableSet,
    withDensity_coareaSlice_eq_curve e.open_target hF]
  simp_rw [hPiece]
  have hUnionMeasure : Measure.sum (fun i ↦ volume.restrict (φ i '' S i)) = volume.restrict U := by
    rw [← Measure.restrict_iUnion hDisjoint hImage]
    apply Measure.restrict_congr_set
    have hNull : (U \ (U ∩ P ⁻¹' N)) =ᵐ[volume] U :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (hExceptional.measure_zero volume))
    filter_upwards [hNull] with s hs
    exact propext ⟨fun h ↦ hInside h,fun h ↦ hFull (Eq.mpr hs h)⟩
  ext B hB
  simp only [Measure.sum_apply _ hB, Measure.map_apply hP hB, ← Measure.sum_apply _ (hP hB),
    ← withDensity_sum, hUnionMeasure]
  change _ = ((volume.restrict U).withDensity d).map P B
  rw [Measure.map_apply hP hB]

/-- A material coarea slice equals the sum of the arclength measures of
its disjoint open pieces. The countable exceptional set can contain all
endpoints of an actual subdivision. -/
public theorem material_coarea_slice_eq_sum_open_arclength [Countable ι]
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
    (hc : ∀ i, ContinuousOn (c i) (Ioo (a i) (b i)))
    (hcM : ∀ i, Measurable (c i))
    (hLevel : ∀ i s, s ∈ Ioo (a i) (b i) → ρ (c i s) = r)
    (hInj : ∀ i, InjOn (c i) (Ioo (a i) (b i)))
    (hDisj : Pairwise (Disjoint on fun i ↦ c i '' Ioo (a i) (b i)))
    (N : Set M) (hN : N.Countable)
    (hCover : ρ ⁻¹' {r} \ N ⊆ ⋃ i, c i '' Ioo (a i) (b i))
    (hCoord : ∀ i j, ContDiffOn ℝ 1 (Prod.snd ∘ e j ∘ c i) (Ioo (a i) (b i) ∩ c i ⁻¹' (e j).source)) :
    slice = Measure.sum fun i ↦ ((volume.restrict (Ioo (a i) (b i))).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i) := by
  let A := ρ ⁻¹' {r}
  let U := ⋃ j, (e j).source
  let ν (i : ι) := ((volume.restrict (Ioo (a i) (b i))).withDensity
    (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i)
  have hA : MeasurableSet A := hρ (measurableSet_singleton r)
  have hν (i : ι) : (ν i).restrict A = ν i := by
    have hdom : Ioo (a i) (b i) ⊆ c i ⁻¹' A := fun s hs ↦ hLevel i s hs
    rw [show ν i = _ from rfl, Measure.restrict_map (hcM i) hA,
      restrict_withDensity ((hcM i) hA), Measure.restrict_restrict ((hcM i) hA),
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
    exact (restrict_sum_open_arclength_eq_coareaSlice_of_product_chart ρ r F (e j) (he j)
      (p j) (hp j) (hInv j) (hF j) c a b hc hcM hLevel hInj hDisj N hN hCover (fun i ↦ hCoord i j)).symm

end LeanGeometry.Ilmanen1995
