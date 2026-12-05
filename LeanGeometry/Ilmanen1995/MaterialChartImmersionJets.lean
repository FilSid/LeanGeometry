module

public import LeanGeometry.Ilmanen1995.PlanarImmersedGaussBonnet
public import LeanGeometry.Ilmanen1995.RegularProductCharts
import LeanGeometry.Ilmanen1995.SharedEdgeConormal
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! # Immersion differentials, angles and conormals on material overlaps -/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductGeometry Set
open scoped ContDiff InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "std" => (Module.Basis.finTwoProd ℝ)
local notation "coords" => (![(1,0),(0,1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem materialChartImmersion_germ
    (a b : OpenPartialHomeomorph M Plane) {p q : Plane → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    {Y : Type*} {X : M → Y} {F G : Plane → Y}
    (hF : EqOn F (X ∘ p) a.target) (hG : EqOn G (X ∘ q) b.target)
    {z : Plane} (hz : z ∈ (a.symm.trans b).source) :
    F =ᶠ[𝓝 z] G ∘ (a.symm.trans b) := by
  filter_upwards [(a.symm.trans b).open_source.eventually_mem hz] with w hw
  have hA : w ∈ a.target := hw.1
  have hB : a.symm w ∈ b.source := hw.2
  have hT : b (a.symm w) ∈ b.target := b.map_source hB
  change F w = G (b (a.symm w))
  rw [hF hA, hG hT, comp_apply, comp_apply, hp hA, hq hT, b.left_inv hB]

/-- The actual material transition differentiates to an invertible linear
map which identifies the two immersion differentials. The equality of
ambient positions holds on the material overlap, including when each
chart position is extended away from its physical domain. -/
public theorem exists_materialChartImmersionFirstJet
    (a b : OpenPartialHomeomorph M Plane) {p q : Plane → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hab : ContDiffOn ℝ 1 (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℝ 1 (b.symm.trans a) (b.symm.trans a).source)
    {X : M → E} {F G : Plane → E}
    (hF : EqOn F (X ∘ p) a.target) (hG : EqOn G (X ∘ q) b.target)
    {x : M} (hx : x ∈ a.source ∩ b.source) (hDiff : DifferentiableAt ℝ G (b x)) :
    let τ := a.symm.trans b
    ∃ D : Plane ≃L[ℝ] Plane,
      HasFDerivAt τ (D : Plane →L[ℝ] Plane) (a x) ∧
      HasFDerivAt F ((fderiv ℝ G (b x)).comp (D : Plane →L[ℝ] Plane)) (a x) ∧
      LinearMap.range (fderiv ℝ F (a x)).toLinearMap =
        LinearMap.range (fderiv ℝ G (b x)).toLinearMap := by
  intro τ
  have hax : a x ∈ τ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨a.map_source hx.1, by simpa only [mem_preimage, a.left_inv hx.1] using hx.2⟩
  have hτx : τ (a x) = b x := by rw [OpenPartialHomeomorph.trans_apply, a.left_inv hx.1]
  have hτ : DifferentiableAt ℝ τ (a x) :=
    (hab.contDiffAt (τ.open_source.mem_nhds hax)).differentiableAt_one
  have hInv : DifferentiableAt ℝ τ.symm (τ (a x)) :=
    (hba.contDiffAt (τ.open_target.mem_nhds (τ.map_source hax))).differentiableAt_one
  have hBi := bijective_fderiv_symm_of_differentiableAt τ.symm hax hInv hτ
  let D₀ := fderiv ℝ τ (a x)
  let D := ContinuousLinearEquiv.ofBijective D₀ (LinearMap.ker_eq_bot.mpr hBi.injective)
    (LinearMap.range_eq_top.mpr hBi.surjective)
  have hD : HasFDerivAt τ (D : Plane →L[ℝ] Plane) (a x) := hτ.hasFDerivAt
  have hNear := materialChartImmersion_germ a b hp hq hF hG hax
  have hDiff' : DifferentiableAt ℝ G (τ (a x)) := hτx ▸ hDiff
  have hFD₀ := (hDiff'.hasFDerivAt.comp (a x) hD).congr_of_eventuallyEq hNear
  have hFD : HasFDerivAt F ((fderiv ℝ G (b x)).comp (D : Plane →L[ℝ] Plane)) (a x) :=
    hτx ▸ hFD₀
  refine ⟨D, hD, hFD, ?_⟩
  rw [hFD.fderiv]
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨D z, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := D.surjective z
    exact ⟨w, congrArg (fderiv ℝ G (b x)) hw⟩

/-- The canonical conormal transforms by the sign of the edge velocity
under a positive transition of material chart. The differentiable target
path supplies a velocity in the genuine immersed tangent plane. -/
public theorem planarImmersionPathConormal_eq_smul_of_positive_chart_change
    {F G : Plane → E} {p q : ℝ → Plane} {s t : ℝ} (D : Plane ≃L[ℝ] Plane)
    (hD : fderiv ℝ F (p s) = (fderiv ℝ G (q t)).comp (D : Plane →L[ℝ] Plane))
    (hPos : 0 < D.toLinearEquiv.toLinearMap.det)
    (hG : DifferentiableAt ℝ G (q t)) (hImm : Injective (fderiv ℝ G (q t)))
    (hq : DifferentiableAt ℝ q t) {r : ℝ} (hr : r ≠ 0)
    (hVel : deriv (F ∘ p) s = r • deriv (G ∘ q) t) :
    planarImmersionPathConormal F p s =
      (if 0 < r then (1 : ℝ) else -1) • planarImmersionPathConormal G q t := by
  let L := fderiv ℝ G (q t)
  have hI : Injective (fderiv ℝ F (p s)) := hD.symm ▸ hImm.comp D.injective
  let P : Fin 2 → Plane := fun j ↦ chartGramSchmidtFrame F j (p s)
  let Q : Fin 2 → Plane := fun j ↦ chartGramSchmidtFrame G j (q t)
  have hP : Orthonormal ℝ (fun j ↦ fderiv ℝ F (p s) (P j)) := orthonormal_chartGramSchmidtFrame hI
  have hQ : Orthonormal ℝ (fun j ↦ L (Q j)) := orthonormal_chartGramSchmidtFrame hImm
  have hP' : Orthonormal ℝ (fun j ↦ L ((D ∘ P) j)) := by
    simpa only [L, hD, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, comp_apply] using hP
  have hDim : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by simp [Module.finrank_prod]
  let b : Module.Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank
    (hP'.linearIndependent.of_comp L.toLinearMap) hDim
  let c : Module.Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank
    (hQ.linearIndependent.of_comp L.toLinearMap) hDim
  have hb : (b : Fin 2 → Plane) = D ∘ P := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hc : (c : Fin 2 → Plane) = Q := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hbPos : 0 < (std).det b := by
    rw [hb, show (D : Plane → Plane) = D.toLinearEquiv.toLinearMap from rfl, (std).det_comp]
    exact mul_pos hPos (det_chartGramSchmidtFrame_pos hI)
  have hcPos : 0 < (std).det c := hc.symm ▸ det_chartGramSchmidtFrame_pos hImm
  have hbO : Orthonormal ℝ (fun j ↦ L (b j)) := hb.symm ▸ hP'
  have hcO : Orthonormal ℝ (fun j ↦ L (c j)) := hc.symm ▸ hQ
  let u := ‖deriv (G ∘ q) t‖⁻¹ • deriv q t
  have hu : NormedSpace.normalize (deriv (G ∘ q) t) = L u := by
    rw [NormedSpace.normalize, map_smul, (hG.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt).deriv]
  have hTurn := frameLeftTurn_eq_of_positive_material_frames L.toLinearMap hImm std b c
    hbO hcO hbPos hcPos u
  rw [hb,hc] at hTurn
  change frameLeftTurn (L (D (P 0))) (L (D (P 1))) (L u) =
      frameLeftTurn (L (Q 0)) (L (Q 1)) (L u) at hTurn
  change frameLeftTurn (fderiv ℝ F (p s) (P 0)) (fderiv ℝ F (p s) (P 1))
      (NormedSpace.normalize (deriv (F ∘ p) s)) =
    (if 0 < r then (1 : ℝ) else -1) • frameLeftTurn (L (Q 0)) (L (Q 1))
      (NormedSpace.normalize (deriv (G ∘ q) t))
  rw [hD, hVel, hu]
  change frameLeftTurn (L (D (P 0))) (L (D (P 1))) (NormedSpace.normalize (r • deriv (G ∘ q) t)) =
    (if 0 < r then (1 : ℝ) else -1) • frameLeftTurn (L (Q 0)) (L (Q 1)) (L u)
  by_cases hR : 0 < r
  · rw [ite_eq_left hR, one_smul, NormedSpace.normalize_smul_of_pos hR, hu]
    exact hTurn
  · have hN : r < 0 := lt_of_le_of_ne (le_of_not_gt hR) hr
    rw [ite_eq_right hR, neg_one_smul, NormedSpace.normalize_smul_of_neg hN, hu, ← hTurn]
    simp only [frameLeftTurn, inner_neg_left]
    module

/-- The signed relationship of conormals in positive overlapping charts
is determined by a genuine change of parameter of the common material arc.
In particular, a reversing transition of edge parameters negates the
conormal even when the charts use different positive frames. -/
public theorem planarImmersionPathConormal_eq_smul_of_material_chart_overlap
    (a b : OpenPartialHomeomorph M Plane) {p q : Plane → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hab : ContDiffOn ℝ 1 (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℝ 1 (b.symm.trans a) (b.symm.trans a).source)
    (X : M → E) {x : M} (hx : x ∈ a.source ∩ b.source)
    (hPos : 0 < (fderiv ℝ (a.symm.trans b) (a x)).toLinearMap.det)
    (hG : DifferentiableAt ℝ (X ∘ q) (b x)) (hImm : Injective (fderiv ℝ (X ∘ q) (b x)))
    {η ζ : ℝ → Plane} {s t : ℝ} (hη : η s = a x) (hζ : ζ t = b x)
    (hζD : DifferentiableAt ℝ ζ t) {φ : ℝ → ℝ} {r : ℝ}
    (hφ : HasDerivAt φ r s) (hφt : φ s = t) (hr : r ≠ 0)
    (hPath : p ∘ η =ᶠ[𝓝 s] (q ∘ ζ) ∘ φ) :
    planarImmersionPathConormal (X ∘ p) η s =
      (if 0 < r then (1 : ℝ) else -1) • planarImmersionPathConormal (X ∘ q) ζ t := by
  obtain ⟨D,hD,hF,_⟩ := exists_materialChartImmersionFirstJet a b hp hq hab hba
    (show EqOn (X ∘ p) (X ∘ p) a.target from fun _ _ ↦ rfl)
    (show EqOn (X ∘ q) (X ∘ q) b.target from fun _ _ ↦ rfl) hx hG
  have hDPos : 0 < D.toLinearEquiv.toLinearMap.det := by
    have hEq : ((D : Plane →L[ℝ] Plane).toLinearMap) =
        (fderiv ℝ (a.symm.trans b) (a x)).toLinearMap := congrArg _ hD.fderiv.symm
    change 0 < (D : Plane →L[ℝ] Plane).toLinearMap.det
    rw [hEq]
    exact hPos
  have hDiff : DifferentiableAt ℝ ((X ∘ q) ∘ ζ) (φ s) := by
    rw [hφt]
    exact (hζ.symm ▸ hG).comp t hζD
  have hP : (X ∘ p) ∘ η =ᶠ[𝓝 s] ((X ∘ q) ∘ ζ) ∘ φ :=
    hPath.mono fun _ h ↦ congrArg X h
  have hVel := hP.deriv_eq.trans (hDiff.hasDerivAt.scomp s hφ).deriv
  exact planarImmersionPathConormal_eq_smul_of_positive_chart_change D
    (by rw [hη,hζ,hF.fderiv]) hDPos (hζ.symm ▸ hG) (hζ.symm ▸ hImm) hζD hr
    (by simpa only [hφt] using hVel)

/-- Independently increasing changes of parameter on the two actual
ambient edge germs preserve the interior angle at their common vertex. -/
public theorem angle_neg_deriv_deriv_eq_of_positive_edge_germs
    {γ₁ γ₂ δ₁ δ₂ : ℝ → E} {φ₁ φ₂ : ℝ → ℝ} {s₁ s₂ t₁ t₂ r₁ r₂ : ℝ}
    (hGerm₁ : γ₁ =ᶠ[𝓝 s₁] δ₁ ∘ φ₁) (hGerm₂ : γ₂ =ᶠ[𝓝 s₂] δ₂ ∘ φ₂)
    (hφ₁ : HasDerivAt φ₁ r₁ s₁) (hφ₂ : HasDerivAt φ₂ r₂ s₂)
    (ht₁ : φ₁ s₁ = t₁) (ht₂ : φ₂ s₂ = t₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hδ₁ : DifferentiableAt ℝ δ₁ t₁) (hδ₂ : DifferentiableAt ℝ δ₂ t₂) :
    angle (-deriv γ₁ s₁) (deriv γ₂ s₂) = angle (-deriv δ₁ t₁) (deriv δ₂ t₂) := by
  have hD₁ := (((ht₁.symm ▸ hδ₁).hasDerivAt).scomp s₁ hφ₁).deriv
  have hD₂ := (((ht₂.symm ▸ hδ₂).hasDerivAt).scomp s₂ hφ₂).deriv
  rw [hGerm₁.deriv_eq,hGerm₂.deriv_eq,hD₁,hD₂,ht₁,ht₂,← smul_neg,
    angle_smul_left_of_pos _ _ hr₁,angle_smul_right_of_pos _ _ hr₂]

/-- Two true regular traversals of a shared material edge, presented in
positive overlapping charts with reversed endpoint labels, induce
opposite conormals at each matched interior point. -/
public theorem planarImmersionPathConormal_neg_of_reverse_material_chart_edges
    [T2Space M] (a b : OpenPartialHomeomorph M Plane) {p q : Plane → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hab : ContDiffOn ℝ 1 (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℝ 1 (b.symm.trans a) (b.symm.trans a).source)
    (X : M → E) {x : M} (hx : x ∈ a.source ∩ b.source)
    (hPos : 0 < (fderiv ℝ (a.symm.trans b) (a x)).toLinearMap.det)
    (hG : DifferentiableAt ℝ (X ∘ q) (b x)) (hImm : Injective (fderiv ℝ (X ∘ q) (b x)))
    {l u l' u' : ℝ} (hlu : l < u) (hlu' : l' < u') {η ζ : ℝ → Plane}
    (hCa : ContinuousOn (p ∘ η) (Icc l u)) (hCb : ContinuousOn (q ∘ ζ) (Icc l' u'))
    (hIa : InjOn (p ∘ η) (Icc l u)) (hIb : InjOn (q ∘ ζ) (Icc l' u'))
    (hSame : (p ∘ η) '' Icc l u = (q ∘ ζ) '' Icc l' u')
    (hEnds : p (η l) = q (ζ u') ∧ p (η u) = q (ζ l'))
    (hSmootha : ContDiffOn ℝ 1 (X ∘ p ∘ η) (Ioo l u))
    (hSmoothb : ContDiffOn ℝ 1 (X ∘ q ∘ ζ) (Ioo l' u'))
    (hVela : ∀ t ∈ Ioo l u, deriv (X ∘ p ∘ η) t ≠ 0)
    (hVelb : ∀ t ∈ Ioo l' u', deriv (X ∘ q ∘ ζ) t ≠ 0)
    {s t : ℝ} (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l' u')
    (hη : η s = a x) (hζ : ζ t = b x) (hζD : DifferentiableAt ℝ ζ t) :
    planarImmersionPathConormal (X ∘ p) η s = -planarImmersionPathConormal (X ∘ q) ζ t := by
  have hPoint : (p ∘ η) s = (q ∘ ζ) t := by
    change p (η s) = q (ζ t)
    rw [hη,hζ,hp (a.map_source hx.1),hq (b.map_source hx.2),a.left_inv hx.1,b.left_inv hx.2]
  obtain ⟨φ,_,_,_,_,_,hImage,hCurve,hSmooth,hNeg⟩ :=
    exists_smooth_reverse_sharedEdge_reparam one_ne_zero hlu hlu' hCa hCb hIa hIb hSame hEnds
      X hSmootha hSmoothb hVela hVelb
  have hφs : φ s ∈ Ioo l' u' := hImage ▸ mem_image_of_mem φ hs
  have hMatch : φ s = t := hIb (Ioo_subset_Icc_self hφs) (Ioo_subset_Icc_self ht)
    ((hCurve (Ioo_subset_Icc_self hs)).symm.trans hPoint)
  have hPath : p ∘ η =ᶠ[𝓝 s] (q ∘ ζ) ∘ φ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with w hw
    exact hCurve (Ioo_subset_Icc_self hw)
  have hφ := ((hSmooth s hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt_one.hasDerivAt
  simpa only [ite_eq_right (hNeg s hs).not_gt, neg_one_smul] using
    planarImmersionPathConormal_eq_smul_of_material_chart_overlap a b hp hq hab hba X hx hPos
      hG hImm hη hζ hζD hφ hMatch (hNeg s hs).ne hPath

/-- The actual Gaussian curvature density used in planar immersion charts
has a chart-independent scalar curvature factor. This follows from the
normal second differential and its two intrinsic contractions on the
material overlap. -/
public theorem planarImmersionGaussCurvature_eq_of_material_chart_overlap
    [FiniteDimensional ℝ E]
    (a b : OpenPartialHomeomorph M Plane) {p q : Plane → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hab : ContDiffOn ℝ 2 (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℝ 1 (b.symm.trans a) (b.symm.trans a).source)
    {X : M → E} {F G : Plane → E}
    (hF : EqOn F (X ∘ p) a.target) (hG : EqOn G (X ∘ q) b.target)
    {x : M} (hx : x ∈ a.source ∩ b.source) (hG₂ : ContDiffAt ℝ 2 G (b x))
    (hImm : Injective (fderiv ℝ G (b x))) :
    planarImmersionGaussCurvature F (a x) = planarImmersionGaussCurvature G (b x) := by
  let τ := a.symm.trans b
  have hax : a x ∈ τ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨a.map_source hx.1, by simpa only [mem_preimage, a.left_inv hx.1] using hx.2⟩
  have hτx : τ (a x) = b x := by rw [OpenPartialHomeomorph.trans_apply, a.left_inv hx.1]
  have hτ : ContDiffAt ℝ 2 τ (a x) := hab.contDiffAt (τ.open_source.mem_nhds hax)
  obtain ⟨D,hD,_,_⟩ := exists_materialChartImmersionFirstJet a b hp hq (hab.of_le (by norm_num))
    hba hF hG hx (hG₂.differentiableAt (by norm_num))
  have hD' : Bijective (fderiv ℝ τ (a x)) := hD.fderiv ▸ D.bijective
  have hG' : ContDiffAt ℝ 2 G (τ (a x)) := hτx ▸ hG₂
  have hImm' : Injective (fderiv ℝ G (τ (a x))) := hτx ▸ hImm
  have hNear := materialChartImmersion_germ a b hp hq hF hG hax
  have hstd : coords = ⇑(std) := by
    funext j
    fin_cases j <;> simp
  unfold planarImmersionGaussCurvature
  rw [chartMeanCurvatureVector_congr_of_eventuallyEq hNear, chartSecondFundamentalSq_congr_of_eventuallyEq hNear,
    hstd, chartMeanCurvatureVector_comp_basis hτ hG' hD' hImm' std std,
    chartSecondFundamentalSq_comp_basis hτ hG' hD' hImm' std std, hτx]

end LeanGeometry.Ilmanen1995
