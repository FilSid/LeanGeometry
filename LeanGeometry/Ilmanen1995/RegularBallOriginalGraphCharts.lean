module

public import LeanGeometry.Ilmanen1995.RegularBallOriginalInwardTranslations
public import LeanGeometry.Ilmanen1995.RegularBallCutOpenFace
public import LeanGeometry.Ilmanen1995.MaterialBankEpigraphChart
public import LeanGeometry.Ilmanen1995.VerticalScoreGraph
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Boundary graphs of original shores in the common material plane -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

local notation "Plane" => ℝ × ℝ

/-- Any nonzero prescribed inward vector is the vertical vector of a
real-linear coordinate system in the same complex material plane. -/
public theorem exists_complex_vertical_linearEquiv {v : ℂ} (hv : v ≠ 0) :
    ∃ L : Plane ≃L[ℝ] ℂ, L (0,1) = v := by
  let u := Units.mk0 (v / Complex.I) (div_ne_zero hv Complex.I_ne_zero)
  let E : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft u
  refine ⟨Complex.equivRealProdCLM.symm.trans E,?_⟩
  change (v / Complex.I) * Complex.equivRealProdCLM.symm (0,1) = v
  rw [Complex.equivRealProdCLM_symm_apply]
  simp only [Complex.ofReal_zero,Complex.ofReal_one,one_mul,zero_add,div_mul_cancel₀ _ Complex.I_ne_zero]

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- A chosen visit of an original regular boundary with no slit contact
has a graph in the common material plane. The actual native score fixes its
inward direction, and the strict epigraph is exactly the physical interior. -/
public theorem exists_final_unmarked_original_physicalBoundaryGraph (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U)
    (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) (v : MaterialCutOpen (F.finalFace f))
    (i : Option (Fin D.n)) (hi : D.score i v.project.val = 0)
    (hOnly : ∀ k, k ≠ i → D.score k v.project.val ≠ 0) (hNo : v.project.val ∉ F.closedFaceSlits f) :
    Nonempty (PhysicalBoundaryGraph (fun q : MaterialCutOpen (F.finalFace f) ↦ (F.chart f) q.project.val)
      {q | q.project.val ∈ F.finalFace f} v) := by
  let A := F.finalFace f
  let x := v.project.val
  let c := F.chart f
  let g := D.signedComplexScore (j f) (F.representative f).val i
  have hx := closure_mono (show A ⊆ connectedComponentIn U (F.representative f).val from sdiff_subset)
    v.project.property
  have hxS : x ∈ c.source := F.closure_source f hx
  obtain ⟨w,b,ε,hb,hε,hw,hBT,hFace,_⟩ := D.exists_final_unmarked_original_inwardTranslation
    hr F f (j f) (hCharts f) i (hC2 i (j f)) hx hi hOnly hNo
  have hwN : w ≠ 0 := by
    intro h
    rw [h,map_zero] at hw
    exact zero_ne_one hw
  obtain ⟨L,hL⟩ := exists_complex_vertical_linearEquiv hwN
  have hBF : Nonempty (MaterialCenteredBankFamily A x Unit) := by
    simpa only [ite_eq_right hNo] using D.exists_centered_finalFace_banks_of_one_active_score
      hr hC2 F f (j f) (hCharts f) (hMin f) hx i hi hOnly
  obtain ⟨B⟩ := hBF
  have hv : v.side.IsOn (B.banks.bank ()) := by
    obtain ⟨k,hk,_⟩ := v.side.existsUnique_isOn_bank B.banks B.banks.mem_window
    cases k
    exact hk
  let aff := L.toHomeomorph.trans (Homeomorph.addLeft (c x))
  let e := aff.transOpenPartialHomeomorph c.symm
  let Ω := aff ⁻¹' (ball (c x) b ∩ (c '' (B.banks.window ∩ c.source)))
  have hΩo : IsOpen Ω := (isOpen_ball.inter
    (c.isOpen_image_of_subset_source (B.banks.isOpen_window.inter c.open_source) inter_subset_right)).preimage aff.continuous
  have hAff (z : Plane) : aff z = c x + L z := rfl
  have hAff0 : aff 0 = c x := by simp [hAff]
  have h0 : (0 : Plane) ∈ Ω := by
    change aff 0 ∈ ball (c x) b ∩ (c '' (B.banks.window ∩ c.source))
    rw [hAff0]
    exact ⟨mem_ball_self hb,mem_image_of_mem _ ⟨B.banks.mem_window,hxS⟩⟩
  have hΩB : ∀ z ∈ Ω, aff z ∈ ball (c x) b := fun _ h ↦ h.1
  have hΩS : Ω ⊆ e.source := fun z hz ↦ hBT (hΩB z hz)
  have hWin : e '' Ω ⊆ B.banks.window := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨m,hm,he⟩ := hz.2
    change c.symm (aff z) ∈ B.banks.window
    rw [← he,c.left_inv hm.2]
    exact hm.1
  have hE0 : e 0 = x := by
    change c.symm (aff 0) = x
    rw [hAff0,c.left_inv hxS]
  have hG0 : g (c x) = 0 := by
    change D.faceScoreSide (F.representative f).val i *
      D.score i ((materialComplexChart (S.charts (j f))).symm (c x)) = 0
    rw [← hCharts f,c.left_inv hxS,hi,mul_zero]
  let G := g ∘ aff
  have hg : ContDiffOn ℝ 2 g c.target := by
    simpa only [c,hCharts f] using D.contDiffOn_signedComplexScore_of_atlas (j f) (F.representative f).val i
      (hC2 i (j f))
  have ha : ContDiff ℝ 2 aff := by
    change ContDiff ℝ 2 (fun z ↦ c x + L z)
    exact contDiff_const.add L.contDiff
  have hG : ContDiffOn ℝ 2 G Ω := hg.comp ha.contDiffOn (fun z hz ↦ hBT (hΩB z hz))
  have hG0' : G 0 = 0 := by change g (aff 0) = 0; rw [hAff0,hG0]
  have hDir : 0 < fderiv ℝ G 0 (0,1) := by
    have hAffD : HasFDerivAt aff (L : Plane →L[ℝ] ℂ) 0 := L.hasFDerivAt.const_add (c x)
    have hd := ((hg.contDiffAt (c.open_target.mem_nhds (hBT (hΩB 0 h0)))).differentiableAt (by decide)).hasFDerivAt
    rw [(hd.comp 0 hAffD).fderiv,ContinuousLinearMap.comp_apply]
    change 0 < fderiv ℝ g (aff 0) (L (0,1))
    rw [hL,hAff0,hw]
    exact zero_lt_one
  obtain ⟨a,d,φ,K,ha',hd',hφ,hCφ,hLip,_,hBox,hReadφ⟩ := exists_C2_verticalScoreGraph hΩo h0 hG hG0' hDir
  let W := Ioo (-a) a ×ˢ Ioo (-d) d
  have hBank (z : Plane) (hz : z ∈ W) : e z ∈ B.banks.bank () ↔ φ z.1 < z.2 := by
    have hBW := hWin (mem_image_of_mem _ (hBox hz))
    have hOne : B.banks.bank () = B.banks.window ∩ A := by
      rw [← B.banks.union_bank]
      ext x
      rw [mem_iUnion]
      exact ⟨fun h ↦ ⟨(),h⟩,fun ⟨k,h⟩ ↦ by cases k; exact h⟩
    rw [hOne,mem_inter_iff,and_iff_right hBW]
    exact (hFace (aff z) (hΩB z (hBox hz))).trans (hReadφ z hz).2.1
  have hLocal (z : ↥(closure A)) := D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f z.property
  exact MaterialCutOpen.exists_physicalBoundaryGraph_of_bank_epigraph v B () hv L c e a φ K W ha' hφ hLip
    (isOpen_Ioo.prod isOpen_Ioo) ⟨⟨neg_neg_of_pos ha',ha'⟩,neg_neg_of_pos hd',hd'⟩
    (hBox.trans hΩS) ((image_mono hBox).trans hWin) hE0
    (fun z hz ↦ (c.right_inv (hBT (hΩB z (hBox hz)))).trans (hAff z)) hBank hLocal

/-- At an actual original slit attachment, the chosen boundary visit has
a graph in the common material plane. In a common affine inward direction
its graph is the maximum of the regular score graph and the affine slit
height. This keeps the two visits separate at the shared physical tip. -/
public theorem exists_final_originalAttachment_physicalBoundaryGraph (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U)
    (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) (v : MaterialCutOpen (F.finalFace f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : v.project.val ∈ D.graph) (hProj : (F.chart f).symm z = v.project.val) :
    Nonempty (PhysicalBoundaryGraph (fun q : MaterialCutOpen (F.finalFace f) ↦ (F.chart f) q.project.val)
      {q | q.project.val ∈ F.finalFace f} v) := by
  let A := F.finalFace f
  let x := v.project.val
  let c := F.chart f
  let a := S.charts (j f)
  let R := Complex.equivRealProdCLM
  let p := R z
  have hzT : z ∈ c.target := by
    apply F.segment_target f k
    rcases hDir with h | h
    · rw [← h]; exact left_mem_segment ℝ _ _
    · rw [← h]; exact right_mem_segment ℝ _ _
  have hcx : c x = z := (congrArg c hProj).symm.trans (c.right_inv hzT)
  have hpX : a x = p := by
    have h := congrArg R hcx
    change R ((F.chart f) x) = R z at h
    rw [hCharts f] at h
    change R (R.symm (a x)) = R z at h
    rwa [R.apply_symm_apply] at h
  have hLocal (u : ↥(closure A)) := D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f u.property
  obtain ⟨J,_,⟨B⟩⟩ := hLocal v.project
  obtain ⟨i,hVi,_⟩ := v.side.existsUnique_isOn_bank B.banks B.banks.mem_window
  obtain ⟨l,ℓ,W,hWO,hpW,hWT,hg0,hRead,hShore,hInto⟩ := D.exists_final_originalAttachment_inwardTranslations
    hr hC2 F f (j f) (hCharts f) (hMin f) k hDir (hProj.symm ▸ hGraph)
  let g (u : Plane) := D.faceScoreSide (F.representative f).val l * D.score l (S.inverse (j f) u)
  have hChoose (u : M) (side : MaterialBankGerm A u) (hu : c.symm z = u) :
      ∃! s : Bool, side.IsOn {y | if s then ℓ p < ℓ (a y) else ℓ (a y) < ℓ p} := by
    subst u
    exact hShore side
  obtain ⟨s,hs,_⟩ := hChoose x v.side hProj
  obtain ⟨d,b,ε,hb,hε,hBW,hd,hℓ,_⟩ := hInto s
  have hdN : d ≠ 0 := by
    intro h
    rw [h,map_zero] at hd
    exact zero_ne_one hd
  obtain ⟨L,hL⟩ := exists_complex_vertical_linearEquiv (show R.symm d ≠ 0 from
    fun h ↦ hdN (R.symm.injective (h.trans R.symm.map_zero.symm)))
  have hdL : R (L (0,1)) = d := (congrArg R hL).trans (R.apply_symm_apply d)
  have hSide : MaterialBankGerm.ofBank B i = v.side := (v.side.eq_of_isOn_centered_bank B i hVi).symm
  obtain ⟨Y,hYS,hYO,hxY⟩ := eventually_nhds_iff.mp ((MaterialBankGerm.isOn_ofBank_iff B i).mp (hSide.symm ▸ hs))
  let Z := Y ∩ (B.banks.window ∩ a.source)
  have hZO : IsOpen Z := hYO.inter (B.banks.isOpen_window.inter a.open_source)
  have hZS : Z ⊆ a.source := inter_subset_right.trans inter_subset_right
  have hxS : x ∈ c.source := by
    change v.project.val ∈ (F.chart f).source
    rw [← hProj]
    exact c.map_target hzT
  have hxa : x ∈ a.source := by simpa only [c,a,hCharts f,materialComplexChart_source] using hxS
  have hxZ : x ∈ Z := ⟨hxY,B.banks.mem_window,hxa⟩
  let aff := L.toHomeomorph.trans (Homeomorph.addLeft (c x))
  let e := aff.transOpenPartialHomeomorph c.symm
  let Q (u : Plane) := p + R (L u)
  have hAff (u : Plane) : aff u = c x + L u := rfl
  have hAQ (u : Plane) : R (aff u) = Q u := by rw [hAff,map_add,hcx]
  have hQ0 : Q 0 = p := by simp [Q]
  let Ω := Q ⁻¹' (W ∩ a '' Z)
  have hQC : ContDiff ℝ 2 Q := contDiff_const.add (R.contDiff.comp L.contDiff)
  have hΩO : IsOpen Ω := (hWO.inter (a.isOpen_image_of_subset_source hZO hZS)).preimage hQC.continuous
  have h0 : (0 : Plane) ∈ Ω := by
    change Q 0 ∈ W ∩ a '' Z
    rw [hQ0]
    exact ⟨hpW,⟨x,hxZ,hpX⟩⟩
  have hΩA (u : Plane) (hu : u ∈ Ω) : Q u ∈ a.target := hWT hu.1
  have hΩS : Ω ⊆ e.source := by
    intro u hu
    change aff u ∈ (F.chart f).target
    rw [hCharts f]
    apply (mem_materialComplexChart_target_iff a _).2
    rw [hAQ]
    exact hΩA u hu
  have hE (u : Plane) : e u = a.symm (Q u) := by
    change (F.chart f).symm (aff u) = a.symm (Q u)
    rw [hCharts f]
    change a.symm (R (aff u)) = _
    rw [hAQ]
  have hWin (u : Plane) (hu : u ∈ Ω) : e u ∈ Z := by
    obtain ⟨m,hm,hEq⟩ := hu.2
    rw [hE,← hEq,a.left_inv (hZS hm)]
    exact hm
  have hE0 : e 0 = x := by
    rw [hE,hQ0,← hpX,a.left_inv (hZS hxZ)]
  let G := g ∘ Q
  have hg : ContDiffOn ℝ 2 g a.target := contDiffOn_const.mul (hC2 l (j f))
  have hG : ContDiffOn ℝ 2 G Ω := hg.comp hQC.contDiffOn hΩA
  have hG0 : G 0 = 0 := by
    change g (Q 0) = 0
    rw [hQ0]
    exact hg0
  have hDV : 0 < fderiv ℝ G 0 (0,1) := by
    have hQD : HasFDerivAt Q (R.toContinuousLinearMap.comp L.toContinuousLinearMap) 0 :=
      (R.toContinuousLinearMap.comp L.toContinuousLinearMap).hasFDerivAt.const_add p
    have hGD := ((hg.contDiffAt (a.open_target.mem_nhds (hΩA 0 h0))).differentiableAt (by decide)).hasFDerivAt
    rw [(hGD.comp 0 hQD).fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    change 0 < fderiv ℝ g (Q 0) (R (L (0,1)))
    rw [hQ0,hdL,hd]
    exact zero_lt_one
  let σ : ℝ := if s then 1 else -1
  let ψ (t : ℝ) := -(σ * ℓ (R (L (t,0))))
  have hψ0 : ψ 0 = 0 := by
    rw [show ψ 0 = -(σ * ℓ (R (L 0))) from rfl,map_zero,map_zero,map_zero,mul_zero,neg_zero]
  have hψ : ContDiff ℝ 2 ψ := by
    have ht : ContDiff ℝ 2 (fun t : ℝ ↦ (t,(0 : ℝ))) := contDiff_id.prodMk contDiff_const
    exact (contDiff_const.mul (ℓ.contDiff.comp (R.contDiff.comp (L.contDiff.comp ht)))).neg
  have hσ : σ * ℓ d = 1 := by
    rw [hℓ]
    cases s <;> norm_num [σ]
  have hLine (u : Plane) : σ * (ℓ (Q u) - ℓ p) = u.2 - ψ u.1 := by
    have hu : u = (u.1,0) + u.2 • ((0 : ℝ),1) := by
      exact Prod.ext (by change u.1 = u.1 + u.2 * 0; ring) (by change u.2 = 0 + u.2 * 1; ring)
    have hD : ℓ (R (L u)) = ℓ (R (L (u.1,0))) + u.2 * ℓ d := by
      conv_lhs => rw [hu]
      rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,hdL]
    rw [show Q u = p + R (L u) from rfl,map_add,add_sub_cancel_left,hD]
    dsimp [ψ]
    rw [mul_add,← mul_assoc, mul_comm σ u.2,mul_assoc,hσ,mul_one]
    ring
  have hSign (u : Plane) : (if s then ℓ p < ℓ (Q u) else ℓ (Q u) < ℓ p) ↔ ψ u.1 < u.2 := by
    have h := hLine u
    cases s <;> dsimp [σ] at h ⊢ <;> constructor <;> intro hh <;> linarith only [h,hh]
  obtain ⟨a₀,b₀,φ,K,ha₀,hb₀,hφ,_,hLip,_,hBox,hφRead⟩ := exists_C2_verticalScoreGraph hΩO h0 hG hG0 hDV
  obtain ⟨K',hLip'⟩ := (hψ.contDiffOn (s := Icc (-a₀) a₀)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  let W₀ := Ioo (-a₀) a₀ ×ˢ Ioo (-b₀) b₀
  let η (u : ℝ) := max (φ u) (ψ u)
  have hη0 : η 0 = 0 := by simp [η,hφ,hψ0]
  have hBank (u : Plane) (hu : u ∈ W₀) :
      (e u ∈ B.banks.bank i → η u.1 < u.2) ∧ (η u.1 < u.2 → e u ∈ A) := by
    have hΩ := hBox hu
    have haE : a (e u) = Q u := (congrArg a (hE u)).trans (a.right_inv (hΩA u hΩ))
    constructor
    · intro h
      have hA : e u ∈ A := (B.banks.union_bank ▸ mem_iUnion.mpr ⟨i,h⟩ : e u ∈ B.banks.window ∩ A).2
      have hGpos : 0 < G u := ((hRead _ hΩ.1).mp ((hE u) ▸ hA)).1
      have hSpos := hYS (e u) (hWin u hΩ).1 h
      change (if s then ℓ p < ℓ (a (e u)) else ℓ (a (e u)) < ℓ p) at hSpos
      rw [haE] at hSpos
      exact max_lt ((hφRead u hu).2.1.mp hGpos) ((hSign u).mp hSpos)
    · intro h
      have hSpos := (hSign u).mpr (lt_of_le_of_lt (le_max_right _ _) h)
      have hNot : ℓ (Q u) ≠ ℓ p := by cases s; exact hSpos.ne; exact hSpos.ne'
      rw [hE]
      exact (hRead _ hΩ.1).mpr ⟨(hφRead u hu).2.1.mpr (lt_of_le_of_lt (le_max_left _ _) h),hNot⟩
  exact MaterialCutOpen.exists_physicalBoundaryGraph_of_bank_epigraph_bounds
    v B i hVi L c e a₀ η (max K K') W₀ ha₀ hη0
    ((lipschitzOnWith_iff_restrict).2 (hLip.to_restrict.max hLip'.to_restrict))
    (isOpen_Ioo.prod isOpen_Ioo) ⟨⟨neg_neg_of_pos ha₀,ha₀⟩,neg_neg_of_pos hb₀,hb₀⟩
    (hBox.trans hΩS) (by rintro _ ⟨u,hu,rfl⟩; exact (hWin u (hBox hu)).2.1) hE0
    (fun u hu ↦ (c.right_inv (hΩS (hBox hu))).trans (hAff u)) hBank hLocal

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
