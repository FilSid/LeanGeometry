module

public import LeanGeometry.Ilmanen1995.ImmersedChartAreaFormula
public import LeanGeometry.Ilmanen1995.C1TangentGraphMetric
public import LeanGeometry.Ilmanen1995.ProperImmersionLocalSheets
public import LeanGeometry.Ilmanen1995.MaterialFiberCounting
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Material multiplicity and surface area -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace M] in
/-- On an embedded part of one material chart the genuine area is the
normalized Hausdorff measure of the image. -/
public theorem area_eq_euclideanHausdorffMeasure_image_of_chart
    (S : ProperImmersedSurfaceSlice M E) (i : ℕ) {V T : Set M}
    (hV : IsOpen V) (hVa : V ⊆ (S.charts i).source) (hInj : InjOn S.position V)
    (hT : MeasurableSet T) (hTV : T ⊆ V) :
    S.area T = μHE[2] (S.position '' T) := by
  let a := S.charts i
  let p := S.inverse i
  let F := S.position ∘ p
  let U := a '' V
  have hU : IsOpen U := a.isOpen_image_of_subset_source hV hVa
  have hUt : U ⊆ a.target := image_subset_iff.mpr (fun x hx ↦ a.map_source (hVa hx))
  have hSet {B : Set M} (hB : B ⊆ a.source) : a '' B = p ⁻¹' B ∩ a.target := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have ha := a.map_source (hB hx)
      refine ⟨?_,ha⟩
      change S.inverse i (a x) ∈ B
      rwa [S.inverse_eq i ha,a.left_inv (hB hx)]
    · rintro ⟨hz,ht⟩
      refine ⟨p z,hz,?_⟩
      change a (S.inverse i z) = z
      rw [S.inverse_eq i ht,a.right_inv ht]
  have hInj' : InjOn F U := by
    intro x hx y hy hxy
    obtain ⟨a₁,ha₁,rfl⟩ := hx
    obtain ⟨a₂,ha₂,rfl⟩ := hy
    have hp (m : M) (hm : m ∈ V) : p (a m) = m :=
      (S.inverse_eq i (a.map_source (hVa hm))).trans (a.left_inv (hVa hm))
    change S.position (p (a a₁)) = S.position (p (a a₂)) at hxy
    rw [hp a₁ ha₁,hp a₂ ha₂] at hxy
    exact congrArg a (hInj ha₁ ha₂ hxy)
  have hImage : F '' (a '' T) = S.position '' T := by
    rw [← image_comp]
    apply image_congr
    intro x hx
    change S.position (S.inverse i (a x)) = S.position x
    rw [S.inverse_eq i (a.map_source (hVa (hTV hx))), a.left_inv (hVa (hTV hx))]
  have hAT : MeasurableSet (a '' T) := by
    rw [hSet (hTV.trans hVa)]
    exact ((S.inverseMeasurable i) hT).inter a.open_target.measurableSet
  have hArea := euclideanHausdorffMeasure_image_eq_gramArea hU
    ((S.smooth i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2) |>.mono hUt)
    (fun z hz ↦ S.frameIndependent i z (hUt hz)) hInj' (image_mono hTV) hAT
  rw [hImage] at hArea
  rw [hArea, withDensity_apply _ hAT]
  have hMaterial := congrArg (fun μ : Measure M ↦ μ T) (S.area_chart i)
  rw [Measure.restrict_apply hT, inter_eq_left.mpr (hTV.trans hVa),
    Measure.map_apply (S.inverseMeasurable i) hT,
    withDensity_apply _ ((S.inverseMeasurable i) hT)] at hMaterial
  calc
    _ = ∫⁻ z in p ⁻¹' T, coareaAreaDensity F a.target z := hMaterial
    _ = ∫⁻ z in a '' T, coareaAreaDensity F a.target z := by
      rw [coareaAreaDensity, lintegral_indicator a.open_target.measurableSet,
        Measure.restrict_restrict a.open_target.measurableSet]
      have hSetEq : a.target ∩ p ⁻¹' T = a '' T := by rw [hSet (hTV.trans hVa),inter_comm]
      rw [hSetEq]
      apply setLIntegral_congr_fun hAT
      intro z hz
      rw [indicator_of_mem (hUt (image_mono hTV hz))]
    _ = _ := by
      apply setLIntegral_congr_fun hAT
      intro z hz
      rw [coareaAreaDensity, coareaAreaDensity,
        indicator_of_mem (hUt (image_mono hTV hz)), indicator_of_mem (image_mono hTV hz)]

set_option maxHeartbeats 800000 in
/-- A proper surface's actual ambient area is a countable sum of normalized
Hausdorff area on images of disjoint material pieces. Overlapping image pieces
each contribute once, preserving material multiplicity. -/
public theorem exists_countedHausdorffArea
    [T2Space M] [SecondCountableTopology M] (S : ProperImmersedSurfaceSlice M E) :
    ∃ P : ℕ → Set M, (∀ n, MeasurableSet (P n)) ∧ Pairwise (Disjoint on P) ∧
      (⋃ n, P n) = univ ∧ (∀ n, InjOn S.position (P n)) ∧
      (∀ n, MeasurableSet (S.position '' P n)) ∧
      surfaceVarifoldMass S.varifold =
        Measure.sum (fun n ↦ (μHE[2] : Measure E).restrict (S.position '' P n)) := by
  classical
  cases isEmpty_or_nonempty M with
  | inl h =>
    refine ⟨fun _ ↦ ∅,fun _ ↦ MeasurableSet.empty,fun _ _ _ ↦ by simp,
      ?_, fun _ ↦ injOn_empty _,fun _ ↦ by simp,?_⟩
    · ext x
      exact isEmptyElim x
    · rw [S.surfaceVarifoldMass_eq]
      have h : S.area = 0 := Subsingleton.elim _ _
      simp [h, Measure.sum_zero]
  | inr h =>
    choose i L e he heSub hProj hEmb using S.exists_local_projection_sheet
    have hInj (x : M) : InjOn S.position (e x).source := by
      intro m hm n hn hpos
      exact congrArg Subtype.val ((hEmb x).injective
        (a₁ := ⟨m,hm⟩) (a₂ := ⟨n,hn⟩) hpos)
    let U (x : M) := (e x).source
    have hU : (⋃ x : M, U x) = univ := eq_univ_of_forall (fun x ↦ mem_iUnion.mpr ⟨x,he x⟩)
    obtain ⟨B,hB,hBC⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun x ↦ (e x).open_source)
    rw [hU] at hBC
    have hNE : B.Nonempty := by
      obtain ⟨x⟩ := h
      have hx : x ∈ ⋃ b ∈ B, U b := hBC.symm ▸ mem_univ x
      obtain ⟨y,hy⟩ := mem_iUnion.mp hx
      exact ⟨y,(mem_iUnion.mp hy).1⟩
    obtain ⟨b,hb⟩ := hB.exists_eq_range hNE
    have hCov : (⋃ n : ℕ, U (b n)) = univ := by rwa [hb,biUnion_range] at hBC
    let P := disjointed (U ∘ b)
    have hPS (n : ℕ) : P n ⊆ U (b n) := disjointed_subset (U ∘ b) n
    have hPM (n : ℕ) : MeasurableSet (P n) :=
      MeasurableSet.disjointed (fun m ↦ (e (b m)).open_source.measurableSet) n
    have hPD : Pairwise (Disjoint on P) := disjoint_disjointed (U ∘ b)
    have hPU : (⋃ n, P n) = univ :=
      (iUnion_disjointed (f := U ∘ b)).trans hCov
    have hPI (n : ℕ) : InjOn S.position (P n) := (hInj _).mono (hPS n)
    have hImgM (n : ℕ) : MeasurableSet (S.position '' P n) := by
      let p := S.inverse (i (b n))
      let a := S.charts (i (b n))
      have hPa : P n ⊆ a.source := (hPS n).trans (heSub (b n))
      have hImage : a '' P n = p ⁻¹' P n ∩ a.target := by
        ext z
        constructor
        · rintro ⟨x,hx,rfl⟩
          have ht := a.map_source (hPa hx)
          refine ⟨?_,ht⟩
          change S.inverse (i (b n)) (a x) ∈ P n
          rwa [S.inverse_eq _ ht,a.left_inv (hPa hx)]
        · rintro ⟨hz,ht⟩
          refine ⟨p z,hz,?_⟩
          change a (S.inverse (i (b n)) z) = z
          rw [S.inverse_eq _ ht,a.right_inv ht]
      have hPM' : MeasurableSet (a '' P n) := by
        rw [hImage]
        exact ((S.inverseMeasurable _) (hPM n)).inter a.open_target.measurableSet
      have hE : (S.position ∘ p) '' (a '' P n) = S.position '' P n := by
        rw [← image_comp]
        apply image_congr
        intro m hm
        change S.position (S.inverse (i (b n)) (a m)) = S.position m
        rw [S.inverse_eq _ (a.map_source (hPa hm)),a.left_inv (hPa hm)]
      rw [← hE]
      apply hPM'.image_of_continuousOn_injOn
      · exact (S.smooth _).continuousOn.mono (image_subset_iff.mpr (fun x hx ↦ a.map_source (hPa hx)))
      · intro x hx y hy hxy
        obtain ⟨m,hm,rfl⟩ := hx
        obtain ⟨l,hl,rfl⟩ := hy
        change S.position (S.inverse (i (b n)) (a m)) =
          S.position (S.inverse (i (b n)) (a l)) at hxy
        rw [S.inverse_eq _ (a.map_source (hPa hm)),a.left_inv (hPa hm),
          S.inverse_eq _ (a.map_source (hPa hl)),a.left_inv (hPa hl)] at hxy
        exact congrArg a (hPI n hm hl hxy)
    refine ⟨P,hPM,hPD,hPU,hPI,hImgM,?_⟩
    ext B hBM
    rw [S.surfaceVarifoldMass_eq,Measure.map_apply S.proper.continuous.measurable hBM,
      Measure.sum_apply _ hBM]
    let Q (n : ℕ) := S.position ⁻¹' B ∩ P n
    have hQM (n : ℕ) : MeasurableSet (Q n) :=
      (S.proper.continuous.measurable hBM).inter (hPM n)
    have hQD : Pairwise (Disjoint on Q) := by
      intro m n hmn
      exact (hPD hmn).mono inter_subset_right inter_subset_right
    have hQU : (⋃ n, Q n) = S.position ⁻¹' B := by
      simp only [Q,← inter_iUnion,hPU,inter_univ]
    rw [← hQU, measure_iUnion hQD hQM]
    apply tsum_congr
    intro n
    rw [Measure.restrict_apply hBM]
    have hQimage : S.position '' Q n = B ∩ S.position '' P n := by
      change S.position '' (S.position ⁻¹' B ∩ P n) = _
      rw [image_preimage_inter]
    rw [← hQimage]
    exact S.area_eq_euclideanHausdorffMeasure_image_of_chart (i (b n)) (e (b n)).open_source
      (heSub (b n)) (hInj (b n)) (hQM n) (inter_subset_right.trans (hPS n))


-- The density here is the actual finite fiber count on the whole ambient space.
/-- The Hausdorff weight of a proper immersed slice has a measurable,
integer-valued material multiplicity. No regular value condition on the
ambient center is needed. -/
public theorem surfaceVarifoldMass_eq_withDensity_fiber_card
    [T2Space M] [SecondCountableTopology M] (S : ProperImmersedSurfaceSlice M E) :
    Measurable (fun y : E ↦ (Nat.card ↥(S.position ⁻¹' {y}) : ℝ≥0∞)) ∧
      surfaceVarifoldMass S.varifold = (μHE[2] : Measure E).withDensity
        (fun y : E ↦ (Nat.card ↥(S.position ⁻¹' {y}) : ℝ≥0∞)) := by
  obtain ⟨P,_,hPair,hCover,hInj,hImage,hMass⟩ := S.exists_countedHausdorffArea
  refine ⟨measurable_fiber_card_ennreal_of_partition S.position P hPair hCover hInj
    S.finite_position_fiber hImage,?_⟩
  exact hMass.trans (sum_hausdorffTwo_restrict_image_eq_withDensity_fiber_card
    S.position P hPair hCover hInj S.finite_position_fiber hImage)

set_option maxHeartbeats 1000000 in
/-- At a point over which an open material portion is proper on a
neighborhood, its normalized density counts precisely the preimages
in that portion. Other sheets of the same immersion may meet it. -/
public theorem tendsto_normalized_mass_on_open
    [T2Space M] (S : ProperImmersedSurfaceSlice M E) (y : E)
    {O : Set M} (hO : IsOpen O) {R : ℝ} (hR : 0 < R)
    (hK : IsCompact (O ∩ S.position ⁻¹' Metric.closedBall y R)) :
    Tendsto (fun r : ℝ ↦ S.area.real (O ∩ S.position ⁻¹' Metric.ball y r) /
      (Real.pi * r^2)) (𝓝[>] 0) (𝓝 (Nat.card ↥(O ∩ S.position ⁻¹' {y}) : ℝ)) := by
  classical
  let P := O ∩ S.position ⁻¹' {y}
  let f := inclusion (show P ⊆ S.position ⁻¹' {y} from inter_subset_right)
  obtain ⟨hFin', _, i', _, e', _, hDisj, he', _, _⟩ :=
    S.exists_finite_local_sheets_preimage_ball y
  have hFin : P.Finite := hFin'.subset inter_subset_right
  let e := e' ∘ f
  let i := i' ∘ f
  have hSheet := fun x ↦ he' (f x)
  let a (x : P) := S.charts (i x)
  let z (x : P) := a x x
  let F (x : P) := S.position ∘ S.inverse (i x)
  have hAt (x : P) : ContDiffAt ℝ 1 (F x) (z x) :=
    ((S.smooth _).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
      ((a x).open_target.mem_nhds ((a x).map_source ((hSheet x).2.1 (hSheet x).1)))
  have hBasis : (![(1,0),(0,1)] : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j
    fin_cases j <;> simp
  have hRank (x : P) : Injective (fderiv ℝ (F x) (z x)) :=
    LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (F x) (z x)).toLinearMap)
      (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq])
      (S.frameIndependent _ _ ((a x).map_source ((hSheet x).2.1 (hSheet x).1)))
  have hO (x : P) : IsOpen (a x '' ((e x).source ∩ O)) :=
    (a x).isOpen_image_of_subset_source ((e x).open_source.inter hO) (inter_subset_left.trans (hSheet x).2.1)
  have hN (x : P) : a x '' ((e x).source ∩ O) ∈ 𝓝 (z x) :=
    (hO x).mem_nhds (mem_image_of_mem _ (show (x:M) ∈ (e x).source ∩ O from ⟨(hSheet x).1,x.property.1⟩))
  have hDim : Module.finrank ℝ Plane = 2 := by simp
  choose W hWO hWz hWS hWI hDensity using fun x : P ↦
    exists_local_sheet_with_unit_euclideanHausdorff_density hDim (hAt x) (hRank x) (hN x)
  have hWT (x : P) : W x ⊆ (a x).target :=
    (hWS x).trans (image_subset_iff.mpr (fun m hm ↦ (a x).map_source ((hSheet x).2.1 hm.1)))
  let V (x : P) := (a x).symm '' W x
  have hVSub (x : P) : V x ⊆ (e x).source := by
    rintro m ⟨w,hw,rfl⟩
    obtain ⟨l,hl,rfl⟩ := hWS x hw
    rw [(a x).left_inv ((hSheet x).2.1 hl.1)]
    exact hl.1
  have hVOpen (x : P) : IsOpen (V x) := (a x).isOpen_image_symm_of_subset_target (hWO x) (hWT x)
  have hVx (x : P) : (x : M) ∈ V x :=
    ⟨z x,hWz x,(a x).left_inv ((hSheet x).2.1 (hSheet x).1)⟩
  have hVI (x : P) : InjOn S.position (V x) := by
    intro u hu v hv h
    exact congrArg Subtype.val (((hSheet x).2.2.2.1).injective
      (a₁ := ⟨u,hVSub x hu⟩) (a₂ := ⟨v,hVSub x hv⟩) h)
  have hCenter (x : P) : F x (z x) = y := by
    change S.position (S.inverse (i x) (a x x)) = y
    rw [S.inverse_eq _ ((a x).map_source ((hSheet x).2.1 (hSheet x).1)),
      (a x).left_inv ((hSheet x).2.1 (hSheet x).1)]
    exact x.property.2
  have hImage (x : P) : F x '' W x = S.position '' V x := by
    rw [show F x = S.position ∘ S.inverse (i x) from rfl, image_comp]
    congr 1
    exact image_congr (fun v hv ↦ S.inverse_eq (i x) (hWT x hv))
  let B (r : ℝ) := S.position ⁻¹' Metric.ball y r
  let D (r : ℝ) (x : P) := V x ∩ B r
  have hDMeas (r : ℝ) (x : P) : MeasurableSet (D r x) :=
    ((hVOpen x).inter (Metric.isOpen_ball.preimage S.proper.continuous)).measurableSet
  have hLocal (x : P) : Tendsto (fun r : ℝ ↦ (S.area (D r x)).toReal / (Real.pi * r^2))
      (𝓝[>] 0) (𝓝 1) := by
    have hId (r : ℝ) : S.area (D r x) = μHE[2] ((F x '' W x) ∩ Metric.ball y r) := by
      rw [S.area_eq_euclideanHausdorffMeasure_image_of_chart (i x)
        (hVOpen x) ((hVSub x).trans (hSheet x).2.1) (hVI x) (hDMeas r x) inter_subset_left]
      change μHE[2] (S.position '' (V x ∩ S.position ⁻¹' Metric.ball y r)) = _
      rw [image_inter_preimage, hImage x]
    have h := hDensity x
    rw [hCenter x] at h
    simpa only [hId] using h
  let U : Set M := ⋃ x : P, V x
  have hU : IsOpen U := isOpen_iUnion hVOpen
  have hsub : U ⊆ O := by
    refine iUnion_subset fun x m hm ↦ ?_
    obtain ⟨w,hw,rfl⟩ := hm
    obtain ⟨l,hl,rfl⟩ := hWS x hw
    rw [(a x).left_inv ((hSheet x).2.1 hl.1)]
    exact hl.2
  let Z := (O ∩ S.position ⁻¹' Metric.closedBall y R) ∩ Uᶜ
  have hY : y ∉ S.position '' Z := by
    rintro ⟨m,hm,hy⟩
    exact hm.2 (mem_iUnion.mpr ⟨⟨m,hm.1.1,hy⟩,hVx ⟨m,hm.1.1,hy⟩⟩)
  have hZ : IsCompact Z := hK.inter_right hU.isClosed_compl
  obtain ⟨δ,hδ,hδsub⟩ :=
    Metric.mem_nhds_iff.mp ((hZ.image S.proper.continuous).isClosed.isOpen_compl.mem_nhds hY)
  have hDU (r : ℝ) (hr : r < min δ R) : (⋃ x : P, D r x) = O ∩ B r := by
    rw [show (⋃ x : P, D r x) = U ∩ B r by simp only [D,U,iUnion_inter]]
    refine Subset.antisymm (inter_subset_inter_left _ hsub) ?_
    rintro m ⟨hm,hm'⟩
    refine ⟨?_,hm'⟩
    by_contra h
    have hi : S.position m ∈ Metric.ball y δ := Metric.ball_subset_ball (lt_min_iff.mp hr).1.le hm'
    have hi' : S.position m ∈ Metric.closedBall y R :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (lt_min_iff.mp hr).2.le hm')
    exact hδsub hi ⟨m,⟨⟨hm,hi'⟩,h⟩,rfl⟩
  have hDD (r : ℝ) : Pairwise (Disjoint on D r) := by
    intro m n hmn
    have he : f m ≠ f n := fun h ↦ hmn (inclusion_injective _ h)
    exact (hDisj he).mono ((inter_subset_left : D r m ⊆ V m).trans (hVSub m))
      ((inter_subset_left : D r n ⊆ V n).trans (hVSub n))
  let : Fintype P := hFin.fintype
  let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
  have hFinite (r : ℝ) (x : P) : S.area (D r x) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono (s := D r x) (t := S.position ⁻¹' Metric.closedBall y r)
      (inter_subset_right.trans (preimage_mono Metric.ball_subset_closedBall))) ?_
    exact (S.proper.isCompact_preimage (isCompact_closedBall y r)).measure_lt_top
  have hSum (r : ℝ) (hr : r < min δ R) :
      S.area.real (O ∩ B r) / (Real.pi * r^2) =
        ∑ x : P, (S.area (D r x)).toReal / (Real.pi * r^2) := by
    unfold Measure.real
    rw [← hDU r hr, measure_iUnion (hDD r) (hDMeas r), tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ hFinite r x), Finset.sum_div]
  have hL := tendsto_finsetSum (s := (Finset.univ : Finset P)) (fun x _ ↦ hLocal x)
  have hEq : ∑ _ : P, (1 : ℝ) = (Nat.card P : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [hEq] at hL
  refine hL.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hR)] with r hr
  exact (hSum r hr.2).symm

set_option maxHeartbeats 1000000 in
/-- The standard two-dimensional density of the actual weight of a proper
immersion exists at every point and equals its number of material preimages. -/
public theorem tendsto_normalized_varifoldMass_ball
    [T2Space M] (S : ProperImmersedSurfaceSlice M E) (y : E) :
    Tendsto (fun r : ℝ ↦ ((surfaceVarifoldMass S.varifold) (Metric.ball y r)).toReal /
      (Real.pi * r^2)) (𝓝[>] 0) (𝓝 (Nat.card ↥(S.position ⁻¹' {y}) : ℝ)) := by
  have h := S.tendsto_normalized_mass_on_open y isOpen_univ (by norm_num : (0:ℝ) < 1)
    (by rw [univ_inter]; exact S.proper.isCompact_preimage (isCompact_closedBall y 1))
  simp only [univ_inter] at h
  apply h.congr
  intro r
  rw [S.surfaceVarifoldMass_eq, Measure.map_apply S.proper.continuous.measurable
    Metric.isOpen_ball.measurableSet]
  rfl

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
