module

public import LeanGeometry.Ilmanen1995.GlobalMaterialCoarea
import LeanGeometry.Ilmanen1995.ScalarSard

/-! # Scalar coarea on a countable surface atlas

The planar scalar submersion theorem supplies product charts on the regular
locus of each original chart. Their length measures glue on the material
surface. Sard excludes all critical values across the countable original
atlas, and the intrinsic gradient vanishes off the regular locus.
-/

namespace LeanGeometry.Ilmanen1995

open Function Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "grad" => LeanGeometry.Huisken1990.chartGradient

private theorem contDiffOn_trans_plane
    (a b : OpenPartialHomeomorph Plane Plane)
    (ha : ContDiffOn ℝ 1 a a.source) (hb : ContDiffOn ℝ 1 b b.source) :
    ContDiffOn ℝ 1 (a.trans b) (a.trans b).source := by
  rw [OpenPartialHomeomorph.trans_source]
  exact hb.comp (ha.mono inter_subset_left) inter_subset_right

/-- The pushforward of a density supported in a chart target is concentrated on its material image. -/
public theorem withDensity_map_restrict_chart_eq {M : Type*}
    [MeasurableSpace M] (p : Plane → M) (hp : Measurable p) {V : Set Plane}
    {U : Set M} (hU : MeasurableSet U) (hInto : MapsTo p V U) (d : Plane → ℝ≥0∞) :
    ((volume.withDensity (V.indicator d)).map p).restrict U =
      (volume.withDensity (V.indicator d)).map p := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change (volume.withDensity (V.indicator d)).map p Uᶜ = 0
  rw [Measure.map_apply hp hU.compl, withDensity_apply _ (hp hU.compl)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (hp hU.compl)] with x hx
  exact indicator_of_notMem (fun hv ↦ hx (hInto hv)) _

set_option maxHeartbeats 1200000 in
/-- Coarea for a countable smooth material atlas with arbitrary planar
coordinates. The area is the Gram measure built on the original atlas.
The slice measures are induced arclength on the normalized charts and are
concentrated on their material fibers. Almost every full fiber is regular.
The coordinate gradient data identify the area integrand pointwise. -/
public theorem exists_lintegral_coarea_material_atlas_with_smooth_product {M E : Type*}
    [TopologicalSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ i, (a i).source) = univ)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : M → E) (hF : ∀ i, ContDiffOn ℝ 1 (F ∘ p i) (a i).target)
    (hImm : ∀ i z, z ∈ (a i).target → Injective (fderiv ℝ (F ∘ p i) z))
    (f : M → ℝ) (hf : Measurable f) (hfChart : ∀ i, ContDiffOn ℝ 2 (f ∘ p i) (a i).target)
    (g : M → ℝ≥0∞) (hg : Measurable g)
    (hGrad : ∀ i z, z ∈ (a i).target →
      g (p i z) = ENNReal.ofReal ‖grad (F ∘ p i) frame (f ∘ p i) z‖) :
    let U (i : ℕ) := (a i).source
    let area (i : ℕ) := (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i)
    let μ := Measure.sum fun i ↦ (area i).restrict (disjointed U i)
    let R := {x : M | ∃ i, x ∈ U i ∧ fderiv ℝ (f ∘ p i) (a i x) ≠ 0}
    (∀ i, μ.restrict (U i) = area i) ∧
      ∃ (e : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M) (slice : ℝ → Measure M),
        (⋃ i, (e i).source) = R ∧
        (∀ i, Measurable (q i) ∧ EqOn (q i) (e i).symm (e i).target ∧
          EqOn (Prod.fst ∘ e i) f (e i).source) ∧
        (∀ i, ContDiffOn ℝ 1 (F ∘ q i) (e i).target) ∧
        (∀ i j, ContDiffOn ℝ 1 ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source) ∧
        (∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (e j)) ((a i).symm.trans (e j)).source) ∧
        (∀ i j, ContDiffOn ℝ 1 ((e i).symm.trans (a j)) ((e i).symm.trans (a j)).source) ∧
        (∀ i z, z ∈ (e i).target →
          LinearIndependent ℝ (fun l : Fin 2 ↦ fderiv ℝ (F ∘ q i) z (frame l))) ∧
        (∀ i z, z ∈ (e i).target →
          g (q i z) = ENNReal.ofReal ‖grad (F ∘ q i) frame Prod.fst z‖) ∧
        (∀ i u, (slice u).restrict (e i).source =
          (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ q i) (e i).target (u, s))).map
            (fun s ↦ q i (u, s))) ∧
        (∀ u, (slice u).restrict (R ∩ f ⁻¹' {u}) = slice u) ∧
        (∀ᵐ u : ℝ ∂volume, f ⁻¹' {u} ⊆ R) ∧
        ∀ w : M → ℝ≥0∞, Measurable w →
          Measurable (fun u ↦ ∫⁻ x, w x ∂slice u) ∧
          (∫⁻ x, w x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, w x ∂slice u := by
  classical
  let U (i : ℕ) := (a i).source
  let V (i : ℕ) := (a i).target
  let area (i : ℕ) := (volume.withDensity (coareaAreaDensity (F ∘ p i) (V i))).map (p i)
  let μ := Measure.sum fun i ↦ (area i).restrict (disjointed U i)
  let R := {x : M | ∃ i, x ∈ U i ∧ fderiv ℝ (f ∘ p i) (a i x) ≠ 0}
  have hU (i : ℕ) : MeasurableSet (U i) := (a i).open_source.measurableSet
  have hpInto (i : ℕ) {z : Plane} (hz : z ∈ V i) : p i z ∈ U i := by
    rw [hInv i hz]
    exact (a i).map_target hz
  have hAreaSupport (i : ℕ) : (area i).restrict (U i) = area i :=
    withDensity_map_restrict_chart_eq (p i) (hp i) (hU i) (fun _ hz ↦ hpInto i hz) _
  have hAreaOverlap (i j : ℕ) : (area i).restrict (U i ∩ U j) = (area j).restrict (U i ∩ U j) :=
    restrict_area_eq_of_material_chart_overlap (a i) (a j) (ha i j) (hp i) (hp j)
      (hInv i) (hInv j) F (hF j)
  have hArea (i : ℕ) : μ.restrict (U i) = area i :=
    sum_restrict_disjointed_restrict_eq_of_overlap U hU area hAreaSupport hAreaOverlap i
  refine ⟨hArea, ?_⟩
  let C (i : ℕ) := {b : OpenPartialHomeomorph Plane Plane |
    b.source ⊆ {z ∈ V i | fderiv ℝ (f ∘ p i) z ≠ 0} ∧ ContDiffOn ℝ 1 b b.source ∧
    ContDiffOn ℝ 1 b.symm b.target ∧ EqOn (Prod.fst ∘ b) (f ∘ p i) b.source}
  let B := Σ i : ℕ, C i
  let emptyChart : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.ofSet ∅ isOpen_empty
  have : Nonempty B := ⟨⟨0, ⟨emptyChart, by
    change (∅ : Set Plane) ⊆ _ ∧ ContDiffOn ℝ 1 emptyChart ∅ ∧
      ContDiffOn ℝ 1 emptyChart.symm ∅ ∧ EqOn (Prod.fst ∘ emptyChart) (f ∘ p 0) ∅
    exact ⟨empty_subset _, contDiffOn_empty, contDiffOn_empty, fun _ hx ↦ hx.elim⟩⟩⟩⟩
  let c (j : B) := (a j.1).trans (j.2.1)
  have hRAll : (⋃ j : B, (c j).source) = R := by
    apply Set.Subset.antisymm
    · refine iUnion_subset fun j x hx ↦ ⟨j.1, ?_, ?_⟩
      · exact hx.1
      · exact (j.2.2.1 hx.2).2
    · rintro x ⟨i, hx, hxreg⟩
      obtain ⟨b, hb, hdom, hbSmooth, hbInv, hfirst⟩ :=
        exists_regular_product_chart one_ne_zero (a i).open_target
          ((hfChart i).of_le (by norm_num)) ((a i).map_source hx) hxreg
      exact mem_iUnion.mpr ⟨⟨i, ⟨b, hdom, hbSmooth, hbInv, hfirst⟩⟩, ⟨hx, hb⟩⟩
  obtain ⟨k, _, _, hK⟩ := exists_countable_measurable_partition_of_open_cover
    (fun j : B ↦ (c j).source) (fun j ↦ (c j).open_source)
  let i (j : ℕ) := (k j).1
  let b (j : ℕ) := (k j).2.1
  let e (j : ℕ) := c (k j)
  let S (j : ℕ) := (e j).source
  let W (j : ℕ) := (e j).target
  have eEq (j : ℕ) : e j = (a (i j)).trans (b j) := rfl
  have hAll : (⋃ j, S j) = R := by
    change (⋃ j, disjointed S j) = _ at hK
    rwa [iUnion_disjointed, hRAll] at hK
  have hS (j : ℕ) : MeasurableSet (S j) := (e j).open_source.measurableSet
  have hR : MeasurableSet R := hAll ▸ MeasurableSet.iUnion hS
  have hSubset (j : ℕ) : S j ⊆ U (i j) := fun _ hx ↦ hx.1
  have hBsrc (j : ℕ) : (b j).source ⊆ V (i j) := fun _ hz ↦ ((k j).2.2.1 hz).1
  have hB (j : ℕ) : ContDiffOn ℝ 1 (b j) (b j).source := (k j).2.2.2.1
  have hBInv (j : ℕ) : ContDiffOn ℝ 1 (b j).symm (b j).target := (k j).2.2.2.2.1
  have hBFirst (j : ℕ) : EqOn (Prod.fst ∘ b j) (f ∘ p (i j)) (b j).source := (k j).2.2.2.2.2
  have hW (j : ℕ) : W j = (b j).target := by
    change ((a (i j)).trans (b j)).target = _
    rw [OpenPartialHomeomorph.trans_target, inter_eq_left.mpr]
    exact fun _ hz ↦ hBsrc j ((b j).map_target hz)
  let m₀ : M := Classical.choice ‹Nonempty M›
  let q (j : ℕ) : Plane → M := (W j).piecewise (e j).symm (fun _ ↦ m₀)
  have hq (j : ℕ) : Measurable (q j) :=
    (e j).symm.continuousOn.measurable_piecewise continuousOn_const (e j).open_target.measurableSet
  have hQInv (j : ℕ) : EqOn (q j) (e j).symm (W j) := fun _ hz ↦ piecewise_eq_of_mem _ _ _ hz
  have hQeq (j : ℕ) {z : Plane} (hz : z ∈ W j) : q j z = p (i j) ((b j).symm z) := by
    rw [hQInv j hz, hInv (i j) (hBsrc j ((b j).map_target (hW j ▸ hz)))]
    rfl
  have hSmallFirst (j : ℕ) : EqOn (Prod.fst ∘ e j) f (S j) := by
    intro x hx
    have hB0 := hBFirst j hx.2
    change (b j (a (i j) x)).1 = f x
    refine hB0.trans ?_
    change f (p (i j) (a (i j) x)) = f x
    rw [hInv (i j) ((a (i j)).map_source hx.1), (a (i j)).left_inv hx.1]
  have hTrans (j l : ℕ) : ContDiffOn ℝ 1 ((e j).symm.trans (e l)) ((e j).symm.trans (e l)).source := by
    have hSmooth := contDiffOn_trans_plane _ _ (hBInv j)
      (contDiffOn_trans_plane _ _ (ha (i j) (i l)) (hB l))
    simpa only [eEq, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc] using hSmooth
  have hAtoE (l j : ℕ) :
      ContDiffOn ℝ 1 ((a l).symm.trans (e j)) ((a l).symm.trans (e j)).source := by
    rw [eEq, ← OpenPartialHomeomorph.trans_assoc]
    exact contDiffOn_trans_plane _ _ (ha l (i j)) (hB j)
  have hEtoA (j l : ℕ) :
      ContDiffOn ℝ 1 ((e j).symm.trans (a l)) ((e j).symm.trans (a l)).source := by
    have hSmooth := contDiffOn_trans_plane _ _ (hBInv j) (ha (i j) l)
    simpa only [eEq, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc] using hSmooth
  have hFq (j : ℕ) : ContDiffOn ℝ 1 (F ∘ q j) (W j) := by
    rw [hW j]
    exact ((hF (i j)).comp (hBInv j)
      (fun _ hz ↦ hBsrc j ((b j).map_target hz))).congr
        (fun z hz ↦ congrArg F (hQeq j ((hW j).symm ▸ hz)))
  have hBaseFD (j : ℕ) {z : Plane} (hz : z ∈ W j) :
      DifferentiableAt ℝ (F ∘ p (i j)) ((b j).symm z) :=
    ((hF (i j)).differentiableOn one_ne_zero).differentiableAt
      ((a (i j)).open_target.mem_nhds (hBsrc j ((b j).map_target (hW j ▸ hz))))
  have hBD (j : ℕ) {z : Plane} (hz : z ∈ W j) :
      DifferentiableAt ℝ (b j) ((b j).symm z) :=
    ((hB j).differentiableOn one_ne_zero).differentiableAt
      ((b j).open_source.mem_nhds ((b j).map_target (hW j ▸ hz)))
  have hBInvD (j : ℕ) {z : Plane} (hz : z ∈ W j) :
      DifferentiableAt ℝ (b j).symm z :=
    ((hBInv j).differentiableOn one_ne_zero).differentiableAt ((b j).open_target.mem_nhds (hW j ▸ hz))
  have hDFq (j : ℕ) {z : Plane} (hz : z ∈ W j) :
      fderiv ℝ (F ∘ q j) z = fderiv ℝ ((F ∘ p (i j)) ∘ (b j).symm) z := by
    have hEq : F ∘ q j =ᶠ[𝓝 z] (F ∘ p (i j)) ∘ (b j).symm :=
      ((e j).open_target.eventually_mem hz).mono fun _ hy ↦ congrArg F (hQeq j hy)
    exact hEq.fderiv_eq
  have hQImm (j : ℕ) (z : Plane) (hz : z ∈ W j) :
      LinearIndependent ℝ (fun l : Fin 2 ↦ fderiv ℝ (F ∘ q j) z (frame l)) := by
    have hbInv := bijective_fderiv_symm_of_differentiableAt (b j) (hW j ▸ hz) (hBD j hz) (hBInvD j hz)
    have hFrame : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
      funext l
      fin_cases l <;> simp
    rw [hDFq j hz, fderiv_comp z (hBaseFD j hz) (hBInvD j hz), hFrame]
    apply (Module.Basis.finTwoProd ℝ).linearIndependent.map'
    apply LinearMap.ker_eq_bot.mpr
    exact (hImm (i j) _ (hBsrc j ((b j).map_target (hW j ▸ hz)))).comp hbInv.1
  have hSmallGrad (j : ℕ) (z : Plane) (hz : z ∈ W j) :
      g (q j z) = ENNReal.ofReal ‖grad (F ∘ q j) frame Prod.fst z‖ := by
    have hzV := hBsrc j ((b j).map_target (hW j ▸ hz))
    have hfD : DifferentiableAt ℝ (f ∘ p (i j)) ((b j).symm z) :=
      ((hfChart (i j)).differentiableOn (by norm_num)).differentiableAt
        ((a (i j)).open_target.mem_nhds hzV)
    have hEq := chartGradient_regular_product_chart (b j) (hBFirst j) (hW j ▸ hz)
      (hBD j hz) (hBInvD j hz) (hBaseFD j hz) hfD (hImm (i j) _ hzV)
    have hFrame : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
      funext l
      fin_cases l <;> simp
    rw [hQeq j hz, hGrad (i j) _ hzV, hFrame]
    apply congrArg (fun v : E ↦ ENNReal.ofReal ‖v‖)
    exact hEq.symm.trans (by simp only [LeanGeometry.Huisken1990.chartGradient, hDFq j hz])
  let ar (j : ℕ) := (volume.withDensity (coareaAreaDensity (F ∘ q j) (W j))).map (q j)
  let len (j : ℕ) (u : ℝ) :=
    (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ q j) (W j) (u, s))).map
      (fun s ↦ q j (u, s))
  let μR := Measure.sum fun j ↦ (ar j).restrict (disjointed S j)
  let slice (u : ℝ) := Measure.sum fun j ↦ (len j u).restrict (disjointed S j)
  have hCoarea := lintegral_coarea_regular_material_atlas e hTrans q hq hQInv F hFq hQImm
    f hf hSmallFirst g hg hSmallGrad
  change (∀ j, μR.restrict (S j) = ar j) ∧ (∀ j u, (slice u).restrict (S j) = len j u) ∧
    (∀ u, (slice u).restrict ((⋃ j, S j) ∩ f ⁻¹' {u}) = slice u) ∧ _ at hCoarea
  obtain ⟨hRAR, hArc, hSupport, hIntegral⟩ := hCoarea
  have hAgreeAR (j : ℕ) : (μ.restrict R).restrict (S j) = ar j := by
    have hInR : S j ⊆ R := hAll ▸ subset_iUnion S j
    rw [Measure.restrict_restrict_of_subset hInR, ← Measure.restrict_restrict_of_subset (hSubset j),
      hArea]
    have hCut := restrict_area_eq_of_material_chart_overlap (a (i j)) (e j) (hAtoE (i j) j)
      (hp (i j)) (hq j) (hInv (i j)) (hQInv j) F (hFq j)
    rw [inter_eq_right.mpr (hSubset j)] at hCut
    rw [hCut]
    exact withDensity_map_restrict_chart_eq (q j) (hq j) (hS j)
      (fun _ hz ↦ hQInv j hz ▸ (e j).map_target hz) _
  have hAgree : μR = μ.restrict R := by
    refine measure_eq_of_restrict_countable_cover_eq S hS ?_ ?_ (fun j ↦ (hRAR j).trans (hAgreeAR j).symm)
    · rw [hAll]
      change (Measure.sum _).restrict R = Measure.sum _
      rw [Measure.restrict_sum _ hR]
      congr 1
      funext j
      rw [Measure.restrict_restrict hR, inter_eq_right.mpr
        ((disjointed_subset S j).trans (hAll ▸ subset_iUnion S j))]
    · rw [hAll, Measure.restrict_restrict_of_subset Subset.rfl]
  have hRegular : ∀ᵐ u : ℝ ∂volume, f ⁻¹' {u} ⊆ R := by
    let N := ⋃ i, (f ∘ p i) '' {z ∈ V i | fderiv ℝ (f ∘ p i) z = 0}
    have hN : volume N = 0 := measure_iUnion_null fun i ↦
      volume_image_critical_points_eq_zero_of_contDiffOn (a i).open_target (hfChart i)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with u hu
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ i, U i from hCover.symm ▸ mem_univ x)
    have hz := (a j).map_source hj
    have hpz : p j (a j x) = x := (hInv j hz).trans ((a j).left_inv hj)
    refine ⟨j, hj, ?_⟩
    intro hzero
    apply hu
    refine mem_iUnion.mpr ⟨j, a j x, ⟨hz, hzero⟩, ?_⟩
    rw [Function.comp_apply, hpz]
    exact mem_singleton_iff.mp hx
  refine ⟨e, q, slice, hAll, (fun j ↦ ⟨hq j, hQInv j, hSmallFirst j⟩),
    hFq, hTrans, hAtoE, hEtoA, hQImm, hSmallGrad, hArc, ?_, hRegular, ?_⟩
  · simpa only [hAll] using hSupport
  intro w hw
  obtain ⟨hwMeas, hwEq⟩ := hIntegral w hw
  refine ⟨hwMeas, ?_⟩
  have hn (x : M) (hx : x ∉ R) : g x = 0 := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ i, U i from hCover.symm ▸ mem_univ x)
    have hz := (a j).map_source hj
    have hpz : p j (a j x) = x := (hInv j hz).trans ((a j).left_inv hj)
    have hzero : fderiv ℝ (f ∘ p j) (a j x) = 0 := by
      by_contra h
      exact hx ⟨j, hj, h⟩
    have hG := hGrad j _ hz
    rw [hpz] at hG
    simpa only [LeanGeometry.Huisken1990.chartGradient, hzero, zero_apply, zero_smul, Finset.sum_const_zero, norm_zero,
      ENNReal.ofReal_zero, Pi.zero_apply] using hG
  change (∫⁻ x, w x * g x ∂μR) = ∫⁻ u : ℝ, ∫⁻ x, w x ∂slice u at hwEq
  change (∫⁻ x, w x * g x ∂μ) = _
  rw [← hwEq, hAgree, ← lintegral_indicator hR]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ R
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hn x hx, mul_zero]

/-- Material coarea and Sard's almost-everywhere regularity on a compatible atlas. -/
public theorem exists_lintegral_coarea_material_atlas {M E : Type*}
    [TopologicalSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ i, (a i).source) = univ)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : M → E) (hF : ∀ i, ContDiffOn ℝ 1 (F ∘ p i) (a i).target)
    (hImm : ∀ i z, z ∈ (a i).target → Injective (fderiv ℝ (F ∘ p i) z))
    (f : M → ℝ) (hf : Measurable f) (hfChart : ∀ i, ContDiffOn ℝ 2 (f ∘ p i) (a i).target)
    (g : M → ℝ≥0∞) (hg : Measurable g)
    (hGrad : ∀ i z, z ∈ (a i).target →
      g (p i z) = ENNReal.ofReal ‖grad (F ∘ p i) frame (f ∘ p i) z‖) :
    let U (i : ℕ) := (a i).source
    let area (i : ℕ) := (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i)
    let μ := Measure.sum fun i ↦ (area i).restrict (disjointed U i)
    let R := {x : M | ∃ i, x ∈ U i ∧ fderiv ℝ (f ∘ p i) (a i x) ≠ 0}
    (∀ i, μ.restrict (U i) = area i) ∧
      ∃ (e : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M) (slice : ℝ → Measure M),
        (⋃ i, (e i).source) = R ∧
        (∀ i, Measurable (q i) ∧ EqOn (q i) (e i).symm (e i).target ∧
          EqOn (Prod.fst ∘ e i) f (e i).source) ∧
        (∀ i u, (slice u).restrict (e i).source =
          (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ q i) (e i).target (u, s))).map
            (fun s ↦ q i (u, s))) ∧
        (∀ u, (slice u).restrict (R ∩ f ⁻¹' {u}) = slice u) ∧
        (∀ᵐ u : ℝ ∂volume, f ⁻¹' {u} ⊆ R) ∧
        ∀ w : M → ℝ≥0∞, Measurable w →
          Measurable (fun u ↦ ∫⁻ x, w x ∂slice u) ∧
          (∫⁻ x, w x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, w x ∂slice u := by
  obtain ⟨hArea, e, q, slice, hAll, hCharts, _, _, _, _, _, _, hArc, hSupport, hRegular, hIntegral⟩ :=
    exists_lintegral_coarea_material_atlas_with_smooth_product a hCover ha p hp hInv
      F hF hImm f hf hfChart g hg hGrad
  exact ⟨hArea, e, q, slice, hAll, hCharts, hArc, hSupport, hRegular, hIntegral⟩

end LeanGeometry.Ilmanen1995
