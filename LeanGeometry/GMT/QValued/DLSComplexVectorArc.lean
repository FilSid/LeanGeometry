module

public import LeanGeometry.GMT.QValued.DLSComplexArc
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Vector-valued Sobolev restrictions on circles

The angular derivative of the representative is the full weak
differential applied to the velocity of the parametrization.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace TauCeti
open scoped Topology ENNReal RealInnerProductSpace

local notation "X" => (Source 2)
local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "μ" => (volume.restrict 𝓘)

variable {c : X} {R r : ℝ} {n : ℕ} {G : Fin 2 → X → Source n} {u : X → Source n}

/-- The real-linear map whose columns are the given weak partial derivatives. -/
@[expose] def dlsPlaneJet (G : Fin 2 → X → Source n) (x : X) : X →L[ℝ] Source n :=
  (EuclideanSpace.proj 0).smulRight (G 0 x) + (EuclideanSpace.proj 1).smulRight (G 1 x)

theorem dlsPlaneJet_apply (G : Fin 2 → X → Source n) (x v : X) :
    dlsPlaneJet G x v = v 0 • G 0 x + v 1 • G 1 x := rfl

private theorem ac_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin n → ℝ → E) (hf : ∀ i, AbsolutelyContinuousOnInterval (f i) 0 𝓛)
    (s : Finset (Fin n)) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) 0 𝓛 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private theorem coordinate_w1p (hG : DLSVectorGradient ⟨ball c R,isOpen_ball⟩ 2 u G)
    (i : Fin n) :
    ∃ w : W1p volume ⟨ball c R,isOpen_ball⟩ 2,
      ∀ᵐ x ∂volume.restrict (ball c R), W1p.value w x = u x i ∧
        ∀ v, ⟪W1p.gradient w x,v⟫ = dlsPlaneJet G x v i := by
  let L : Source n →L[ℝ] ℝ := EuclideanSpace.proj i
  obtain ⟨w,hw,hd⟩ := dls_w1p_of_weak_partials (Ω := ⟨ball c R,isOpen_ball⟩)
    (hG.1.continuousLinearMap_comp L) (fun j => (hG.2 j).1.continuousLinearMap_comp L)
    (fun j => dls_partial_of_line ((hG.2 j).2.clm_comp L))
  simp only [W1p.valueL_apply] at hw
  refine ⟨w,?_⟩
  filter_upwards [hw,ae_all_iff.mpr hd] with x hx he
  refine ⟨hx,fun v => ?_⟩
  simp only [PiLp.inner_apply,Fin.sum_univ_two,
    he,dlsPlaneJet_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rfl

/-- DLS vector weak gradients restrict tangentially on almost every circle. -/
theorem DLSVectorGradient.circle_restriction
    (hG : DLSVectorGradient ⟨ball c R,isOpen_ball⟩ 2 u G) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∃ h : ℝ → Source n,
      AbsolutelyContinuousOnInterval h 0 𝓛 ∧ h 𝓛 = h 0 ∧
      MemLp (deriv h) 2 μ ∧
      (∀ᵐ t ∂μ, h t = u (dlsCirclePoint c r t) ∧
        HasDerivAt h (dlsPlaneJet G (dlsCirclePoint c r t) (r • dlsUnitTangent t)) t) := by
  choose w hw using coordinate_w1p hG
  filter_upwards [ae_all_iff.mpr fun i => dls_scalar_circle_restriction (w i),
    ae_all_iff.mpr fun i => dls_ae_angles (hw i)] with r hr hr'
  choose h hh hp hd he using hr
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let H (t : ℝ) := ∑ i, h i t • e i
  have Hcoord (t : ℝ) (i : Fin n) : H t i = h i t := by
    let a : Source n := WithLp.toLp 2 (fun i => h i t)
    have h : H t = a := e.sum_repr a
    rw [h]
  have ha : AbsolutelyContinuousOnInterval H 0 𝓛 :=
    ac_sum (fun i t => h i t • e i)
      (fun i => (hh i).fun_smul ((contDiff_const (c := e i)).contDiffOn.absolutelyContinuousOnInterval)) _
  have hder : ∀ᵐ t ∂μ, H t = u (dlsCirclePoint c r t) ∧
      HasDerivAt H (dlsPlaneJet G (dlsCirclePoint c r t) (r • dlsUnitTangent t)) t ∧
      ∀ i, deriv H t i = deriv (h i) t := by
    filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr hr'] with t ht ht'
    have hs (i) := (ht i).2
    have hs' (i) : HasDerivAt (h i)
        (dlsPlaneJet G (dlsCirclePoint c r t) (r • dlsUnitTangent t) i) t := by
      rw [← (ht' i).2]
      exact hs i
    have hd' : HasDerivAt H (dlsPlaneJet G (dlsCirclePoint c r t) (r • dlsUnitTangent t)) t := by
      have h' := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hs' i).smul_const (e i))
      rw [show (∑ i, dlsPlaneJet G (dlsCirclePoint c r t) (r • dlsUnitTangent t) i • e i) =
        dlsPlaneJet G (dlsCirclePoint c r t) (r • dlsUnitTangent t) from e.sum_repr _] at h'
      exact h'
    refine ⟨?_,hd',fun i => by rw [hd'.deriv,(hs' i).deriv]⟩
    ext i
    rw [Hcoord,(ht i).1,(ht' i).1]
  refine ⟨H,ha,?_,MemLp.of_eval_piLp (fun i =>
    (hd i).ae_eq (hder.mono fun _ ht => (ht.2.2 i).symm)),hder.mono fun _ ht => ⟨ht.1,ht.2.1⟩⟩
  ext i
  rw [Hcoord,Hcoord,hp i]

end LeanGeometry.QValued
