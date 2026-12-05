module

public import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
import LeanGeometry.Ilmanen1995.RegularProductCharts

/-! # The squared second fundamental form as a material field -/

namespace LeanGeometry.Ilmanen1995

open Function Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "b" => Module.Basis.finTwoProd ℝ
local notation "spaceFrame" => (fun i : Fin 2 ↦ ((0 : ℝ), b i))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The spatial second fundamental energy of a time slice can be computed
by using just the two spatial directions of the jointly smooth chart. -/
public theorem chartSecondFundamentalSq_spatial_slice
    {G : ℝ × Plane → E} {s : ℝ} {x : Plane} (hG : ContDiffAt ℝ 2 G (s, x)) :
    chartSecondFundamentalSq (fun z ↦ G (s, z)) b x =
      chartSecondFundamentalSq G spaceFrame (s, x) := by
  let A := ContinuousLinearMap.inr ℝ ℝ Plane
  let i : Plane → ℝ × Plane := fun z ↦ (s, z)
  have hi : ContDiffAt ℝ 2 i x := contDiffAt_const.prodMk contDiffAt_id
  have hDi (z : Plane) : fderiv ℝ i z = A := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (c := s) z).prodMk (hasFDerivAt_id z)
    exact h.fderiv
  have hD₂ (v w : Plane) :
      fderiv ℝ (fderiv ℝ (G ∘ i)) x v w = fderiv ℝ (fderiv ℝ G) (s, x) (0, v) (0, w) := by
    rw [fderiv₂_chart_comp hi hG, funext hDi, fderiv_const_apply]
    simp only [zero_apply, map_zero, zero_add]
    rfl
  have hD : fderiv ℝ (G ∘ i) x = (fderiv ℝ G (i x)).comp (fderiv ℝ i x) :=
    fderiv_comp x (hG.differentiableAt (by norm_num)) (hi.differentiableAt (by norm_num))
  change chartSecondFundamentalSq (G ∘ i) b x = _
  simp only [chartSecondFundamentalSq, chartNormalHessian, hD, hD₂,
    ContinuousLinearMap.comp_apply, hDi]
  rfl

private theorem chartSecondFundamentalSq_congr {G H : Plane → E} {x : Plane}
    (h : G =ᶠ[𝓝 x] H) : chartSecondFundamentalSq G b x = chartSecondFundamentalSq H b x := by
  simp only [chartSecondFundamentalSq, chartNormalHessian, h.fderiv_eq (𝕜 := ℝ),
    h.fderiv.fderiv_eq (𝕜 := ℝ)]

/-- The squared second fundamental form has the same value in overlapping
regular material charts, including for different total inverse extensions. -/
public theorem chartSecondFundamentalSq_eq_of_material_chart_overlap
    {M : Type*} [TopologicalSpace M] (a c : OpenPartialHomeomorph M Plane)
    {p q : Plane → M} (hp : EqOn p a.symm a.target) (hq : EqOn q c.symm c.target)
    (hac : ContDiffOn ℝ 2 (a.symm.trans c) (a.symm.trans c).source)
    (hca : ContDiffOn ℝ 2 (c.symm.trans a) (c.symm.trans a).source)
    {F : M → E} {x : M} (hx : x ∈ a.source ∩ c.source)
    (hF : ContDiffAt ℝ 2 (F ∘ q) (c x))
    (hImm : Injective (fderiv ℝ (F ∘ q) (c x))) :
    chartSecondFundamentalSq (F ∘ p) b (a x) =
      chartSecondFundamentalSq (F ∘ q) b (c x) := by
  let φ := a.symm.trans c
  have hz : a x ∈ φ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨a.map_source hx.1, by simpa only [mem_preimage, a.left_inv hx.1] using hx.2⟩
  have hφx : φ (a x) = c x := by
    rw [OpenPartialHomeomorph.trans_apply, a.left_inv hx.1]
  have hφ := hac.contDiffAt (φ.open_source.mem_nhds hz)
  have hφInv : DifferentiableAt ℝ φ.symm (φ (a x)) :=
    (hca.contDiffAt (φ.open_target.mem_nhds (φ.map_source hz))).differentiableAt (by norm_num)
  have hBij := bijective_fderiv_symm_of_differentiableAt φ.symm hz hφInv
    (hφ.differentiableAt (by norm_num))
  have hEq : F ∘ p =ᶠ[𝓝 (a x)] (F ∘ q) ∘ φ :=
    (φ.open_source.eventually_mem hz).mono fun z hz ↦ by
      have ht : z ∈ a.target := hz.1
      have hs : a.symm z ∈ c.source := hz.2
      change F (p z) = F (q (c (a.symm z)))
      rw [hp ht, hq (c.map_source hs), c.left_inv hs]
  rw [chartSecondFundamentalSq_congr hEq,
    chartSecondFundamentalSq_comp_basis hφ (hφx ▸ hF) hBij (hφx ▸ hImm) b b, hφx]

set_option maxHeartbeats 900000 in
/-- The actual squared second fundamental form agrees on all smooth
material chart overlaps and gives a jointly continuous nonnegative field on
the open flow interval. No global orientation or choice of normal is used. -/
public theorem exists_continuousOn_material_secondFundamentalSq
    {M : Type*} [TopologicalSpace M] {I : Set ℝ} (hI : IsOpen I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (ha : ∀ i j, ContDiffOn ℝ 2 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (p : ℕ → Plane → M) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : ℝ × M → E)
    (hF : ∀ i, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1, p i z.2)) (I ×ˢ (a i).target))
    (hImm : ∀ i s z, s ∈ I → z ∈ (a i).target →
      Injective (fderiv ℝ (fun w ↦ F (s, p i w)) z)) :
    ∃ A₂ : ℝ × M → ℝ, ContinuousOn A₂ (I ×ˢ (univ : Set M)) ∧
      (∀ z ∈ I ×ˢ (univ : Set M), 0 ≤ A₂ z) ∧
      ∀ i s z, s ∈ I → z ∈ (a i).target →
        A₂ (s, p i z) = chartSecondFundamentalSq (fun w ↦ F (s, p i w)) b z := by
  classical
  let S (j : ℕ) := (a j).source
  let T (j : ℕ) := (a j).target
  let G (j : ℕ) (s : ℝ) (z : Plane) := F (s, p j z)
  have hChart (m : M) : ∃ j, m ∈ S j :=
    mem_iUnion.mp (show m ∈ ⋃ j, S j from hCover ▸ mem_univ m)
  choose idx hidx using hChart
  let A₂ (z : ℝ × M) := chartSecondFundamentalSq (G (idx z.2) z.1) b (a (idx z.2) z.2)
  have hGAt (j : ℕ) (s : ℝ) (hs : s ∈ I) (z : Plane) (hz : z ∈ T j) :
      ContDiffAt ℝ 2 (G j s) z := by
    have hsz : (s, z) ∈ I ×ˢ (a j).target := ⟨hs, hz⟩
    have hAt := (hF j).contDiffAt ((hI.prod (a j).open_target).mem_nhds hsz)
    exact hAt.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hSame (i j : ℕ) (s : ℝ) (hs : s ∈ I) (m : M) (hi : m ∈ S i) (hj : m ∈ S j) :
      chartSecondFundamentalSq (G i s) b (a i m) =
        chartSecondFundamentalSq (G j s) b (a j m) := by
    change chartSecondFundamentalSq ((fun w : M ↦ F (s, w)) ∘ p i) b (a i m) =
      chartSecondFundamentalSq ((fun w : M ↦ F (s, w)) ∘ p j) b (a j m)
    exact chartSecondFundamentalSq_eq_of_material_chart_overlap (a i) (a j)
      (hInv i) (hInv j) (ha i j) (ha j i) (F := fun w : M ↦ F (s, w)) (x := m) ⟨hi, hj⟩
      (hGAt j s hs (a j m) ((a j).map_source hj)) (hImm j s (a j m) hs ((a j).map_source hj))
  have hSpec (i : ℕ) {s : ℝ} (hs : s ∈ I) {m : M} (hm : m ∈ S i) :
      A₂ (s, m) = chartSecondFundamentalSq (G i s) b (a i m) :=
    hSame (idx m) i s hs m (hidx m) hm
  have hChartCont (i : ℕ) :
      ContinuousOn (fun z : ℝ × Plane ↦ chartSecondFundamentalSq (G i z.1) b z.2)
        (I ×ˢ T i) := by
    let Y (z : ℝ × Plane) := G i z.1 z.2
    have hAt (z : ℝ × Plane) (hz : z ∈ I ×ˢ T i) : ContDiffAt ℝ 2 Y z :=
      (hF i).contDiffAt ((hI.prod (a i).open_target).mem_nhds hz)
    have hCont : ContinuousOn (chartSecondFundamentalSq Y spaceFrame) (I ×ˢ T i) := by
      intro z hz
      have hDF (v : Plane) : fderiv ℝ (G i z.1) z.2 v = fderiv ℝ Y z (0, v) := by
        have hLine : HasFDerivAt (fun w : Plane ↦ (z.1, w)) (ContinuousLinearMap.inr ℝ ℝ Plane) z.2 :=
          (hasFDerivAt_const (c := z.1) z.2).prodMk (hasFDerivAt_id z.2)
        exact DFunLike.congr_fun
          (((hAt z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z.2 hLine).fderiv v
      refine (continuousAt_chartSecondFundamentalSq (hAt z hz) spaceFrame ?_).continuousWithinAt
      simp_rw [← hDF]
      exact (Module.Basis.finTwoProd ℝ).linearIndependent.map' (fderiv ℝ (G i z.1) z.2).toLinearMap
        (LinearMap.ker_eq_bot.mpr (hImm i z.1 z.2 hz.1 hz.2))
    refine ContinuousOn.congr hCont ?_
    intro z hz
    change chartSecondFundamentalSq (fun w ↦ Y (z.1, w)) b z.2 =
      chartSecondFundamentalSq Y spaceFrame z
    exact chartSecondFundamentalSq_spatial_slice (s := z.1) (x := z.2) (hAt z hz)
  refine ⟨A₂, ?_, ?_, ?_⟩
  · have hUnion : (⋃ i, I ×ˢ S i) = I ×ˢ univ := by rw [← prod_iUnion, hCover]
    rw [← hUnion, continuousOn_iUnion_iff_of_isOpen (fun i ↦ hI.prod (a i).open_source)]
    intro i
    have hComp : ContinuousOn (fun z : ℝ × M ↦ (z.1, a i z.2)) (I ×ˢ S i) :=
      continuousOn_fst.prodMk ((a i).continuousOn.comp continuousOn_snd (fun z hz ↦ hz.2))
    exact ((hChartCont i).comp hComp (fun z hz ↦ ⟨hz.1, (a i).map_source hz.2⟩)).congr
      (fun z hz ↦ hSpec i hz.1 hz.2)
  · intro z hz
    exact chartSecondFundamentalSq_nonneg _ b _
      (hImm (idx z.2) z.1 (a (idx z.2) z.2) hz.1 ((a (idx z.2)).map_source (hidx z.2)))
  · intro i s z hs hz
    have hm : p i z ∈ S i := hInv i hz ▸ (a i).map_target hz
    rw [hSpec i hs hm, hInv i hz, (a i).right_inv hz]

end LeanGeometry.Ilmanen1995
