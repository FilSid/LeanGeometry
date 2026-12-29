module

public import LeanGeometry.Geometry.Kahler.FiberSubmersion
public import LeanGeometry.Geometry.Kahler.HomogeneousFlow
public import LeanGeometry.Geometry.Kahler.GradientTrajectory
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Regular values of a holomorphic submersion into affine space -/

public section
namespace LeanGeometry.Kahler

open KAWA Function Filter Set Topology Manifold IsManifold
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X]

/-- The affine complex space is regular in its standard embedding. -/
theorem regularBase_id_eq_univ : regularBase (id : V(d) → V(d)) d = univ := by
  ext y
  simp only [mem_univ, iff_true]
  refine ⟨OpenPartialHomeomorph.refl _, ?_⟩
  exact ⟨mem_univ _, contDiffAt_id, id, contDiffAt_id, EventuallyEq.rfl⟩

/-- Every value of a holomorphic submersion to affine space is regular. -/
theorem regularValues_id_eq_univ {Z : X → V(d)} (hh : ContMDiff I(n) I(d) ω Z)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x)) :
    regularValues n d Z id = univ := by
  have hchart (e : Chart n X) z (hz : z ∈ e.val.target) :
      ContDiffAt ℂ ω (Z ∘ e.val.symm) z := by
    have he := subset_maximalAtlas (I := I(n)) (n := ω) e.property
    exact contMDiffAt_iff_contDiffAt.mp ((hh _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas he hz))
  ext y
  simp only [mem_univ, iff_true]
  refine ⟨?_, ?_⟩
  · rw [regularBase_id_eq_univ]
    exact mem_univ _
  intro g hg e z hz hzy
  let x := e.val.symm z
  let a := achart V(n) x
  have ha : x ∈ a.val.source := mem_chart_source _ _
  have hsur := hs x
  rw [((hh x).mdifferentiableAt (by simp)).mfderiv_abuse,
    ModelWithCorners.range_eq_univ, fderivWithin_univ] at hsur
  change Surjective (fderiv ℂ (Z ∘ a.val.symm) (a.val x)) at hsur
  have hb : IsEmbeddedChartAt (id : V(d) → V(d)) (OpenPartialHomeomorph.refl _) (Z x) :=
    ⟨mem_univ _, contDiffAt_id, id, contDiffAt_id, EventuallyEq.rfl⟩
  have hs' : Surjective (fderiv ℂ ((OpenPartialHomeomorph.refl V(d)) ∘ Z ∘ a.val.symm)
      (a.val x)) := by
    change Surjective (fderiv ℂ (Z ∘ a.val.symm) (a.val x))
    exact hsur
  have hg' : IsEmbeddedChartAt (id : V(d) → V(d)) g (Z x) := by rwa [hzy]
  have ht := surjective_change_submersion_chart hh.continuous
    (by simpa only [id_comp] using hchart) a ha hb hs' e (e.val.map_target hz) hg'
  rwa [e.val.right_inv hz] at ht

/-- The diagonal holomorphic flow with arbitrary complex weights. -/
@[expose] noncomputable def diagonalFlow (c : Fin d → ℂ) : Flow ℝ V(d) where
  toFun t z i := Complex.exp (c i * t) * z i
  cont' := by
    apply continuous_pi fun i ↦ ?_
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).cexp).mul
      ((continuous_apply i).comp continuous_snd)
  map_add' t s z := by
    ext i
    simp only [Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  map_zero' z := by
    ext i
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

/-- The diagonal flow is holomorphic on the affine space. -/
theorem diagonalFlow_hasHolomorphicGerm (c : Fin d → ℂ) (t : ℝ) (y : V(d)) :
    HasHolomorphicGerm id (diagonalFlow c t) y := by
  refine ⟨diagonalFlow c t, contDiffAt_pi.mpr ?_, EventuallyEq.rfl⟩
  exact fun i ↦ contDiffAt_const.mul (contDiffAt_apply ℂ (fun _ : Fin d ↦ ℂ) i y)

/-- Homogeneous coordinates descend a flow to the diagonal affine flow.
No conditions on fibers, surjectivity, or metric are needed. -/
theorem diagonalFlow_equivariant {Z : X → V(d)} (Φ : Flow ℝ X) (c : Fin d → ℂ)
    (hd : ∀ x i, HasDerivAt (fun t ↦ Z (Φ t x) i) (c i * Z x i) 0) :
    ∀ t x, Z (Φ t x) = diagonalFlow c t (Z x) := by
  intro t x
  ext i
  exact eq_cexp_mul_of_hasDerivAt Φ (h := fun x ↦ Z x i) (c := c i) (fun x ↦ hd x i) x t

/-- Infinitesimal complex coordinate weights for a gradient flow integrate
 to the diagonal affine action. -/
theorem IsPositiveForm.diagonalFlow_equivariant_of_gradient
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {Z : X → V(d)} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ContMDiff I(n) I(d) ω Z) (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i =
        c i * Z (e.val.symm z) i) :
    ∀ t x, Z (Φ t x) = diagonalFlow c t (Z x) := by
  apply diagonalFlow_equivariant Φ c
  intro x i
  let e := achart V(n) x
  have hx : Φ 0 x ∈ e.val.source := by rw [Φ.map_zero_apply]; exact mem_chart_source _ _
  have hz := e.val.map_source hx
  have he := subset_maximalAtlas (I := I(n)) (n := ω) e.property
  have hc : ContDiffAt ℂ ω (Z ∘ e.val.symm) (e.val (Φ 0 x)) :=
    contMDiffAt_iff_contDiffAt.mp ((hh _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas he hz))
  have h := ((hc.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    0 ((hγ x 0 (mem_univ _)).2 e hx)
  have hwt := hwgt e _ hz i
  rw [e.val.left_inv hx, Φ.map_zero_apply] at hwt
  simp only [Φ.map_zero_apply, ContinuousLinearMap.coe_restrictScalars'] at h
  rw [← hwt]
  apply (hasDerivAt_pi.mp h i).congr_of_eventuallyEq
  filter_upwards [(hγ x 0 (mem_univ _)).1.eventually (e.val.open_source.eventually_mem hx)]
    with t ht
  exact congrArg (fun y ↦ Z y i) (e.val.left_inv ht).symm

end LeanGeometry.Kahler
