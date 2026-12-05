module

public import LeanGeometry.Ilmanen1995.AmbientCurvatureScaling
public import LeanGeometry.Ilmanen1995.MaterialGaussTrace
public import LeanGeometry.Ilmanen1995.RegularProductCharts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! # Material mean curvature of a regular immersed surface -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The mean curvature vector is unchanged by a regular reparametrization.
The Hessian of the coordinate change contributes only a tangent term. -/
public theorem chartMeanCurvatureVector_comp_basis [FiniteDimensional ℝ X]
    {F : X → E} {φ : X → X} {x : X}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x))
    (hBij : Bijective (fderiv ℝ φ x)) (hImm : Injective (fderiv ℝ F (φ x)))
    (e b : Module.Basis (Fin 2) ℝ X) :
    chartMeanCurvatureVector (F ∘ φ) e x = chartMeanCurvatureVector F b (φ x) := by
  have hdim : Module.finrank ℝ X = 2 := by simpa using Module.finrank_eq_card_basis b
  obtain ⟨v, hv⟩ := exists_orthonormal_inducedChartFrame hdim hImm
  let L : X ≃ₗ[ℝ] X := LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap hBij
  let u := v.map L.symm
  have hMap (i : Fin 2) : fderiv ℝ φ x (u i) = v i := by
    change L (L.symm (v i)) = v i
    exact L.apply_symm_apply _
  have hu : Orthonormal ℝ (fun i ↦ fderiv ℝ (F ∘ φ) x (u i)) := by
    simpa only [fderiv_comp x (hF.differentiableAt (by norm_num))
      (hφ.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply, hMap] using hv
  rw [chartMeanCurvatureVector_eq_sum_orthonormal (F ∘ φ) e u x hu,
    chartMeanCurvatureVector_eq_sum_orthonormal F b v (φ x) hv]
  apply Finset.sum_congr rfl
  intro i _
  rw [chartNormalHessian_comp hφ hF hBij.surjective u, hMap i]
  simp_rw [hMap]

/-- The mean curvature vector is continuous at a regular `C²` chart point. -/
public theorem continuousAt_chartMeanCurvatureVector {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : Fin 2 → X)
    (hImm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    ContinuousAt (chartMeanCurvatureVector F e) x := by
  let v (w : X) (i : Fin 2) := fderiv ℝ F w (e i)
  let G (w : X) := Matrix.gram ℝ (v w)
  have hv (i : Fin 2) : ContDiffAt ℝ 1 (fun w ↦ v w i) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hGram : ContinuousAt G x :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hv i).continuousAt.inner (hv j).continuousAt
  have hdet : (G x).det ≠ 0 := (Matrix.posDef_gram_of_linearIndependent hImm).det_pos.ne'
  have hG : ContinuousAt (fun w ↦ (G w)⁻¹) x := by
    exact (continuousAt_matrix_inv (G x)
      (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).comp hGram
  have hg (i j : Fin 2) : ContinuousAt (fun w ↦ (G w)⁻¹ i j) x :=
    continuousAt_pi.mp (continuousAt_pi.mp hG i) j
  have hb (i j : Fin 2) : ContinuousAt (fun w ↦ chartNormalHessian F w e (e i) (e j)) x :=
    continuousAt_chartNormalHessian hF e _ _ hImm
  have hEq : chartMeanCurvatureVector F e = fun w ↦
      ∑ i, ∑ j, (G w)⁻¹ i j • chartNormalHessian F w e (e i) (e j) := by
    funext w
    simp only [chartMeanCurvatureVector, chartNormalHessian, G, v, map_sum, map_smul]
  rw [hEq]
  simp only [Fin.sum_univ_two]
  fun_prop

variable {M : Type*} [TopologicalSpace M]

/-- At overlapping points, the material mean curvature agrees in the
two charts, independently of their total inverse extensions. -/
public theorem chartMeanCurvatureVector_eq_of_material_chart_overlap
    (a b : OpenPartialHomeomorph M Plane) {p q : Plane → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hab : ContDiffOn ℝ 2 (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℝ 2 (b.symm.trans a) (b.symm.trans a).source)
    {F : M → E} {x : M} (hx : x ∈ a.source ∩ b.source)
    (hF : ContDiffAt ℝ 2 (F ∘ q) (b x))
    (hImm : Injective (fderiv ℝ (F ∘ q) (b x))) :
    chartMeanCurvatureVector (F ∘ p) frame (a x) =
      chartMeanCurvatureVector (F ∘ q) frame (b x) := by
  let φ := a.symm.trans b
  have hax : a x ∈ φ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨a.map_source hx.1, by simpa only [mem_preimage, a.left_inv hx.1] using hx.2⟩
  have hφx : φ (a x) = b x := by rw [OpenPartialHomeomorph.trans_apply, a.left_inv hx.1]
  have hφ := hab.contDiffAt (φ.open_source.mem_nhds hax)
  have hφInv : DifferentiableAt ℝ φ.symm (φ (a x)) :=
    (hba.contDiffAt (φ.open_target.mem_nhds (φ.map_source hax))).differentiableAt (by norm_num)
  have hBij := bijective_fderiv_symm_of_differentiableAt φ.symm hax hφInv
    (hφ.differentiableAt (by norm_num))
  have hEq : F ∘ p =ᶠ[𝓝 (a x)] (F ∘ q) ∘ φ :=
    (φ.open_source.eventually_mem hax).mono fun z hz ↦ by
      have ht : z ∈ a.target := hz.1
      have hs : a.symm z ∈ b.source := hz.2
      change F (p z) = F (q (b (a.symm z)))
      rw [hp ht, hq (b.map_source hs), b.left_inv hs]
  have hBasis : frame = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext i
    fin_cases i <;> simp
  rw [chartMeanCurvatureVector_congr_of_eventuallyEq hEq, hBasis]
  rw [chartMeanCurvatureVector_comp_basis hφ (hφx ▸ hF) hBij (hφx ▸ hImm)
    (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ), hφx]

section MaterialCharts

variable (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
  (hCover : ∀ x, ∃ i, x ∈ (a i).source) (F : M → E)

/-- Mean curvature as a material field. The chart comparison makes the
selection of a covering chart irrelevant on a regular immersion. -/
@[expose] public noncomputable def materialMeanCurvature (x : M) : E :=
  chartMeanCurvatureVector (F ∘ p (hCover x).choose) frame (a (hCover x).choose x)

variable (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
  (ha : ∀ i j, ContDiffOn ℝ 2 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
  (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target)
  (hImm : ∀ i z, z ∈ (a i).target → LinearIndependent ℝ (fun j ↦ fderiv ℝ (F ∘ p i) z (frame j)))

include hInv ha hF hImm in
/-- The material mean curvature field agrees with each of its local chart
formulas at every point in the source. -/
public theorem materialMeanCurvature_eq_chart {i : ℕ} {x : M} (hx : x ∈ (a i).source) :
    materialMeanCurvature a p hCover F x = chartMeanCurvatureVector (F ∘ p i) frame (a i x) := by
  have hz := (a i).map_source hx
  have hBasis : (frame : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j
    fin_cases j <;> simp
  have hLocalImm : Injective (fderiv ℝ (F ∘ p i) (a i x)) :=
    LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (F ∘ p i) (a i x)).toLinearMap)
      (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq]) (hImm i _ hz)
  exact chartMeanCurvatureVector_eq_of_material_chart_overlap (a (hCover x).choose) (a i)
    (hInv _) (hInv i) (ha _ i) (ha i _) ⟨(hCover x).choose_spec, hx⟩
    ((hF i).contDiffAt ((a i).open_target.mem_nhds hz)) hLocalImm

include hInv ha hF hImm in
/-- The material mean curvature is continuous in the material topology,
even when the immersion has self-intersections. -/
public theorem continuous_materialMeanCurvature : Continuous (materialMeanCurvature a p hCover F) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨i, hi⟩ := hCover x
  have hz := (a i).map_source hi
  have hC := continuousAt_chartMeanCurvatureVector
    ((hF i).contDiffAt ((a i).open_target.mem_nhds hz)) frame (hImm i _ hz)
  apply (hC.comp ((a i).continuousOn.continuousAt ((a i).open_source.mem_nhds hi))).congr
  exact ((a i).open_source.eventually_mem hi).mono fun y hy ↦
    (materialMeanCurvature_eq_chart a p hCover F hInv ha hF hImm hy).symm

end MaterialCharts

end LeanGeometry.Ilmanen1995
