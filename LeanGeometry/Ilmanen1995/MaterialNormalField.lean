module

public import LeanGeometry.Ilmanen1995.RegularProductCharts
public import LeanGeometry.Ilmanen1995.VectorFirstVariation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The normal position and velocity of a material surface

The normal position is chart independent in arbitrary codimension. Its
continuity follows from the inverse-Gram expression in each regular chart.
The time derivative uses the fixed material point and needs no choice of a
normal basis.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped BigOperators ContDiff InnerProductSpace Topology
open Huisken1990 (dualTangent contDiffAt_dualTangent)

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "tangentSpan" => fun (g : Plane → _) z ↦
  Submodule.span ℝ (range (fun i ↦ fderiv ℝ g z (frame i)))

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem frame_eq_basis : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
  funext i
  fin_cases i <;> simp

omit [TopologicalSpace M] in
private theorem tangentSpan_eq_range (g : Plane → E) (z : Plane) :
    tangentSpan g z = LinearMap.range (fderiv ℝ g z).toLinearMap := by
  rw [frame_eq_basis]
  change Submodule.span ℝ
    (range ((fderiv ℝ g z).toLinearMap ∘ Module.Basis.finTwoProd ℝ)) = _
  rw [range_comp, ← Submodule.map_span, (Module.Basis.finTwoProd ℝ).span_eq, Submodule.map_top]

/-- The immersed tangent plane is independent of the chosen compatible
material coordinates and of the total extensions of the inverse charts. -/
public theorem tangentSpan_eq_of_material_chart_overlap
    (a b : OpenPartialHomeomorph M Plane) {p q : Plane → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hab : ContDiffOn ℝ 1 (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℝ 1 (b.symm.trans a) (b.symm.trans a).source)
    {F : M → E} {x : M} (hx : x ∈ a.source ∩ b.source)
    (hF : DifferentiableAt ℝ (F ∘ q) (b x)) :
    tangentSpan (F ∘ p) (a x) = tangentSpan (F ∘ q) (b x) := by
  let φ := a.symm.trans b
  have hax : a x ∈ φ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨a.map_source hx.1, by simpa only [mem_preimage, a.left_inv hx.1] using hx.2⟩
  have hφx : φ (a x) = b x := by
    rw [OpenPartialHomeomorph.trans_apply, a.left_inv hx.1]
  have hφ : DifferentiableAt ℝ φ (a x) :=
    (hab.differentiableOn one_ne_zero).differentiableAt (φ.open_source.mem_nhds hax)
  have hφInv : DifferentiableAt ℝ φ.symm (φ (a x)) :=
    (hba.differentiableOn one_ne_zero).differentiableAt
      (φ.open_target.mem_nhds (φ.map_source hax))
  have hφBi : Bijective (fderiv ℝ φ (a x)) :=
    bijective_fderiv_symm_of_differentiableAt φ.symm hax hφInv hφ
  have hEq : F ∘ p =ᶠ[𝓝 (a x)] (F ∘ q) ∘ φ :=
    (φ.open_source.eventually_mem hax).mono fun z hz ↦ by
      have ht : z ∈ a.target := hz.1
      have hs : a.symm z ∈ b.source := hz.2
      change F (p z) = F (q (b (a.symm z)))
      rw [hp ht, hq (b.map_source hs), b.left_inv hs]
  have hF' : DifferentiableAt ℝ (F ∘ q) (φ (a x)) := hφx ▸ hF
  rw [tangentSpan_eq_range, tangentSpan_eq_range, hEq.fderiv_eq (𝕜 := ℝ),
    fderiv_comp _ hF' hφ, hφx]
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨fderiv ℝ φ (a x) z, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hφBi.2 z
    exact ⟨w, congrArg (fderiv ℝ (F ∘ q) (b x)) hw⟩

variable [FiniteDimensional ℝ E]

private theorem normalProjection_eq_sub_sum {v : Fin 2 → E}
    (hv : LinearIndependent ℝ v) (w : E) :
    (Submodule.span ℝ (range v))ᗮ.starProjection w =
      w - ∑ i, ⟪w, v i⟫_ℝ • dualTangent v i := by
  let L := Submodule.span ℝ (range v)
  let u := ∑ i, ⟪w, v i⟫_ℝ • dualTangent v i
  have hmem : u ∈ L := by
    apply L.sum_mem
    intro i _
    apply L.smul_mem
    unfold dualTangent
    exact L.sum_mem fun j _ ↦ L.smul_mem _ (Submodule.subset_span (mem_range_self j))
  have hdual (i j : Fin 2) : ⟪dualTangent v i, v j⟫_ℝ = if i = j then 1 else 0 := by
    have hdet := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
    have h := congrFun (congrFun ((Matrix.gram ℝ v).nonsing_inv_mul
      (isUnit_iff_ne_zero.mpr hdet.ne')) i) j
    simpa only [dualTangent, sum_inner, real_inner_smul_left, Matrix.mul_apply, Matrix.gram_apply, Matrix.one_apply] using h
  have hproj : L.starProjection w = u := by
    apply L.eq_starProjection_of_mem_orthogonal hmem
    rw [Submodule.mem_orthogonal']
    intro q hq
    have hker : range v ⊆ LinearMap.ker (innerSL ℝ (w - u)).toLinearMap := by
      rintro _ ⟨j, rfl⟩
      change ⟪w - u, v j⟫_ℝ = 0
      simp only [u, inner_sub_left, sum_inner, real_inner_smul_left, hdual, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    exact (Submodule.span_le.mpr hker) hq
  change Lᗮ.starProjection w = w - u
  rw [L.starProjection_orthogonal_val, hproj]

omit [FiniteDimensional ℝ E] in
private theorem fderiv_materialSpatial_eq {f : ℝ × Plane → E} {t : ℝ} {z u : Plane}
    (hf : DifferentiableAt ℝ f (t,z)) :
    fderiv ℝ (fun w ↦ f (t,w)) z u = fderiv ℝ f (t,z) (0,u) := by
  have hLin : HasFDerivAt (fun w : Plane ↦ (t,w))
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp z hLin).fderiv u

private theorem continuousAt_normalProjection_spatial {f : ℝ × Plane → E}
    {I : Set ℝ} {U : Set Plane} (hIU : IsOpen (I ×ˢ U))
    (hf : ContDiffOn ℝ 2 f (I ×ˢ U))
    (hImm : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ f z (0, frame i)))
    {z : ℝ × Plane} (hz : z ∈ I ×ˢ U) (y : E) :
    ContinuousAt (fun w : ℝ × Plane ↦
      (tangentSpan (fun q ↦ f (w.1,q)) w.2)ᗮ.starProjection (f w - y)) z := by
  let v (w : ℝ × Plane) (i : Fin 2) := fderiv ℝ f w (0, frame i)
  have hfz := (hf z hz).contDiffAt (hIU.mem_nhds hz)
  have hv (i : Fin 2) : ContDiffAt ℝ 1 (fun w ↦ v w i) z :=
    (hfz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hF : ContinuousAt (fun w ↦ f w - y) z := hfz.continuousAt.sub continuousAt_const
  have hTerm (i : Fin 2) : ContinuousAt
      (fun w ↦ ⟪f w - y, v w i⟫_ℝ • dualTangent (v w) i) z :=
    (hF.inner (hv i).continuousAt).smul (contDiffAt_dualTangent hv (hImm z hz) i).continuousAt
  have hFormula : ContinuousAt
      (fun w ↦ f w - y - ∑ i, ⟪f w - y, v w i⟫_ℝ • dualTangent (v w) i) z := by
    simp only [Fin.sum_univ_two]
    exact hF.sub ((hTerm 0).add (hTerm 1))
  apply hFormula.congr
  filter_upwards [hIU.eventually_mem hz] with w hw
  have hwDiff := ((hf w hw).contDiffAt (hIU.mem_nhds hw)).differentiableAt (by norm_num)
  have hIdent : (fun i ↦ fderiv ℝ (fun q ↦ f (w.1,q)) w.2 (frame i)) = v w :=
    funext fun i ↦ fderiv_materialSpatial_eq hwDiff
  change _ = (Submodule.span ℝ (range (fun i ↦ fderiv ℝ (fun q ↦ f (w.1,q)) w.2
    (frame i))))ᗮ.starProjection (f w - y)
  rw [hIdent, normalProjection_eq_sub_sum (hImm w hw)]

omit [FiniteDimensional ℝ E] in
private theorem deriv_materialTime_eq {f : ℝ × Plane → E} {t : ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f (t,z)) :
    deriv (fun s ↦ f (s,z)) t = fderiv ℝ f (t,z) (1,0) := by
  have hLin : HasDerivAt (fun s : ℝ ↦ (s,z)) (1,0) t := by
    simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  exact (hf.hasFDerivAt.comp_hasDerivAt t hLin).deriv

/-- The normal projection of the position relative to a fixed center and the
material time derivative give jointly continuous ambient fields. The formulas
hold in every material chart, including on overlapping sheets of the immersion. -/
public theorem exists_materialNormalPosition_velocity
    {I : Set ℝ} (hI : IsOpen I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hInv : ∀ k, EqOn (p k) (a k).symm (a k).target)
    (ha : ∀ k l, ContDiffOn ℝ 1 ((a k).symm.trans (a l)) ((a k).symm.trans (a l)).source)
    (hCover : ∀ x, ∃ k, x ∈ (a k).source)
    (F : ℝ × M → E) (y : E)
    (hF : ∀ k, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p k z.2)) (I ×ˢ (a k).target))
    (hImm : ∀ k (z : ℝ × Plane), z ∈ I ×ˢ (a k).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p k w.2)) z (0, frame i))) :
    ∃ N H : ℝ × M → E,
      ContinuousOn N (I ×ˢ univ) ∧ ContinuousOn H (I ×ˢ univ) ∧
      (∀ k t, t ∈ I → ∀ z ∈ (a k).target, N (t,p k z) =
        (tangentSpan (fun w ↦ F (t,p k w)) z)ᗮ.starProjection (F (t,p k z) - y)) ∧
      (∀ k t, t ∈ I → ∀ z ∈ (a k).target, H (t,p k z) =
        fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p k w.2)) (t,z) (1,0)) ∧
      (∀ w ∈ I ×ˢ univ, ‖N w‖ ≤ ‖F w - y‖) := by
  classical
  let k₀ (x : M) : ℕ := (hCover x).choose
  have hk₀ (x : M) : x ∈ (a (k₀ x)).source := (hCover x).choose_spec
  let f (k : ℕ) (z : ℝ × Plane) := F (z.1,p k z.2)
  let NChart (k : ℕ) (z : ℝ × Plane) :=
    (tangentSpan (fun w ↦ f k (z.1,w)) z.2)ᗮ.starProjection (f k z - y)
  let HChart (k : ℕ) (z : ℝ × Plane) := fderiv ℝ (f k) z (1,0)
  let N (w : ℝ × M) := NChart (k₀ w.2) (w.1,a (k₀ w.2) w.2)
  let H (w : ℝ × M) := deriv (fun s ↦ F (s,w.2)) w.1
  have hSlice (t : ℝ) (ht : t ∈ I) (k : ℕ) :
      DifferentiableOn ℝ (fun z ↦ f k (t,z)) (a k).target := by
    have hh : ContDiffOn ℝ 2 (fun z ↦ f k (t,z)) (a k).target :=
      (hF k).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ ⟨ht,hz⟩)
    exact hh.differentiableOn (by norm_num)
  have hpInv (k : ℕ) (x : M) (hx : x ∈ (a k).source) : p k (a k x) = x :=
    (hInv k ((a k).map_source hx)).trans ((a k).left_inv hx)
  have hN (k : ℕ) (w : ℝ × M) (ht : w.1 ∈ I) (hx : w.2 ∈ (a k).source) :
      N w = NChart k (w.1,a k w.2) := by
    have hSpan := tangentSpan_eq_of_material_chart_overlap (a (k₀ w.2)) (a k)
      (hInv (k₀ w.2)) (hInv k) (ha (k₀ w.2) k) (ha k (k₀ w.2)) (F := fun x ↦ F (w.1,x)) ⟨hk₀ w.2, hx⟩
      ((hSlice w.1 ht k).differentiableAt ((a k).open_target.mem_nhds ((a k).map_source hx)))
    change (tangentSpan ((fun x ↦ F (w.1,x)) ∘ p (k₀ w.2)) (a (k₀ w.2) w.2))ᗮ.starProjection
        (F (w.1,p (k₀ w.2) (a (k₀ w.2) w.2)) - y) =
      (tangentSpan ((fun x ↦ F (w.1,x)) ∘ p k) (a k w.2))ᗮ.starProjection
        (F (w.1,p k (a k w.2)) - y)
    rw [hSpan, hpInv _ _ (hk₀ w.2), hpInv _ _ hx]
  have hH (k : ℕ) (w : ℝ × M) (ht : w.1 ∈ I) (hx : w.2 ∈ (a k).source) :
      H w = HChart k (w.1,a k w.2) := by
    have hz : (w.1,a k w.2) ∈ I ×ˢ (a k).target := ⟨ht,(a k).map_source hx⟩
    have hD := ((hF k _ hz).contDiffAt ((hI.prod (a k).open_target).mem_nhds hz)).differentiableAt
      (by norm_num)
    have hEq := deriv_materialTime_eq hD
    simpa only [H, HChart, f, hpInv k w.2 hx] using hEq
  have hChart (k : ℕ) (w : ℝ × M) (hx : w.2 ∈ (a k).source) :
      ContinuousAt (fun z : ℝ × M ↦ (z.1,a k z.2)) w :=
    continuousAt_fst.prodMk
      ((((a k).continuousOn w.2 hx).continuousAt ((a k).open_source.mem_nhds hx)).comp
        continuousAt_snd)
  refine ⟨N,H,?_,?_,?_,?_,?_⟩
  · intro w hw
    let k := k₀ w.2
    have hz : (w.1,a k w.2) ∈ I ×ˢ (a k).target := ⟨hw.1,(a k).map_source (hk₀ w.2)⟩
    have hC := continuousAt_normalProjection_spatial (hI.prod (a k).open_target) (hF k)
      (hImm k) hz y
    have hC' : ContinuousAt (fun u : ℝ × M ↦ NChart k (u.1,a k u.2)) w :=
      ContinuousAt.comp (x := w) (g := NChart k) hC (hChart k w (hk₀ w.2))
    exact (hC'.congr (((hI.prod (a k).open_source).eventually_mem ⟨hw.1,hk₀ w.2⟩).mono
      (fun u hu ↦ (hN k u hu.1 hu.2).symm))).continuousWithinAt
  · intro w hw
    let k := k₀ w.2
    have hz : (w.1,a k w.2) ∈ I ×ˢ (a k).target := ⟨hw.1,(a k).map_source (hk₀ w.2)⟩
    have hFz := (hF k _ hz).contDiffAt ((hI.prod (a k).open_target).mem_nhds hz)
    have hC : ContinuousAt (HChart k) (w.1,a k w.2) :=
      (hFz.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    have hC' : ContinuousAt (fun u : ℝ × M ↦ HChart k (u.1,a k u.2)) w :=
      ContinuousAt.comp (x := w) (g := HChart k) hC (hChart k w (hk₀ w.2))
    exact (hC'.congr (((hI.prod (a k).open_source).eventually_mem ⟨hw.1,hk₀ w.2⟩).mono
      (fun u hu ↦ (hH k u hu.1 hu.2).symm))).continuousWithinAt
  · intro k t ht z hz
    have hx : p k z ∈ (a k).source := hInv k hz ▸ (a k).map_target hz
    have hCoord : a k (p k z) = z := (congrArg (a k) (hInv k hz)).trans ((a k).right_inv hz)
    have h := hN k (t,p k z) ht hx
    simpa only [Prod.fst, Prod.snd, hCoord, NChart, f] using h
  · intro k t ht z hz
    have hx : p k z ∈ (a k).source := hInv k hz ▸ (a k).map_target hz
    have hCoord : a k (p k z) = z := (congrArg (a k) (hInv k hz)).trans ((a k).right_inv hz)
    have h := hH k (t,p k z) ht hx
    simpa only [Prod.fst, Prod.snd, hCoord, HChart, f] using h
  · intro w _
    let k := k₀ w.2
    change ‖(tangentSpan (fun z ↦ F (w.1,p k z)) (a k w.2))ᗮ.starProjection
      (F (w.1,p k (a k w.2)) - y)‖ ≤ ‖F w - y‖
    rw [hpInv k w.2 (hk₀ w.2), Prod.mk.eta]
    exact Submodule.norm_starProjection_apply_le _ _

/-- A material mean curvature flow has a jointly continuous squared shrinker
defect before the pole time, with the usual chart formula at every material
point. In particular the defect is continuous on each time slice. -/
public theorem exists_materialSquaredDefect
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hBefore : ∀ t ∈ I, t < T)
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hInv : ∀ k, EqOn (p k) (a k).symm (a k).target)
    (ha : ∀ k l, ContDiffOn ℝ 1 ((a k).symm.trans (a l)) ((a k).symm.trans (a l)).source)
    (hCover : ∀ x, ∃ k, x ∈ (a k).source)
    (F : ℝ × M → E) (y : E)
    (hF : ∀ k, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p k z.2)) (I ×ˢ (a k).target))
    (hImm : ∀ k (z : ℝ × Plane), z ∈ I ×ˢ (a k).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p k w.2)) z (0, frame i)))
    (hFlow : ∀ k (z : ℝ × Plane), z ∈ I ×ˢ (a k).target →
      fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p k w.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p k w)) frame z.2) :
    ∃ δ : ℝ × M → ℝ, ContinuousOn δ (I ×ˢ univ) ∧
      (∀ t ∈ I, Continuous (fun x ↦ δ (t,x))) ∧ (∀ w, 0 ≤ δ w) ∧
      (∀ k t, t ∈ I → ∀ z ∈ (a k).target, δ (t,p k z) =
        ‖chartMeanCurvatureVector (fun w ↦ F (t,p k w)) frame z + (2 * (T - t))⁻¹ •
          (tangentSpan (fun w ↦ F (t,p k w)) z)ᗮ.starProjection (F (t,p k z) - y)‖ ^ 2) := by
  obtain ⟨N,H,hNC,hHC,hN,hH,_⟩ := exists_materialNormalPosition_velocity hI a p hInv ha hCover F y hF hImm
  let δ (w : ℝ × M) : ℝ := ‖H w + (2 * (T - w.1))⁻¹ • N w‖ ^ 2
  have hCoeff : ContinuousOn (fun w : ℝ × M ↦ (2 * (T - w.1))⁻¹) (I ×ˢ univ) :=
    (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn.inv₀
      (fun w hw ↦ mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hBefore w.1 hw.1).ne'))
  have hδ : ContinuousOn δ (I ×ˢ univ) := (hHC.add (hCoeff.smul hNC)).norm.pow 2
  refine ⟨δ,hδ,?_,fun _ ↦ sq_nonneg _,?_⟩
  · intro t ht
    exact continuousOn_univ.mp (hδ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ ↦ ⟨ht, mem_univ x⟩))
  · intro k t ht z hz
    dsimp only [δ]
    rw [hN k t ht z hz, hH k t ht z hz, hFlow k (t,z) ⟨ht,hz⟩]

end LeanGeometry.Ilmanen1995
