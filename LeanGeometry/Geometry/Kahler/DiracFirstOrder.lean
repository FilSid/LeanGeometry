module

public import LeanGeometry.Analysis.DiracSmoothingDualGraph
public import LeanGeometry.Geometry.Kahler.DiracBochnerOperators
public import LeanGeometry.Geometry.Kahler.DiracSection
import LeanGeometry.Geometry.Kahler.InverseMetric
import Mathlib.Tactic.Ring

/-!
# Real first-order coefficients of the weighted polyvector Dirac operator

The coordinate directions are the real and imaginary axes. Creation contributes
the raised antiholomorphic derivative and contraction contributes the negative
holomorphic derivative. The two signs agree on imaginary axes. The log density
enters only in the zeroth-order term.
-/

public section
noncomputable section

namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter LeanGeometry.Exterior DiracSmoothing
open scoped ContDiff Manifold Matrix.Norms.Elementwise Topology

variable {n a b : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
variable {z : Fin n → ℂ} {u : (Fin n → ℂ) → Finset (Fin n) → ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}

/-- Increasing exterior monomials of parity `b`. -/
abbrev PolyIndex (n b : ℕ) := {J : Finset (Fin n) // J.card % 2 = b}

/-- Real coordinate axes and their rotations by `I`. -/
@[expose] def polyDirection (n : ℕ) (d : Fin n × Bool) : Fin n → ℂ :=
  if d.2 then I • Pi.single d.1 1 else Pi.single d.1 1

/-- Coefficient of the real directional derivative in one graded Dirac block. -/
@[expose] def polyPrincipal (G : V → M n) (i : PolyIndex n b) (j : PolyIndex n a)
    (d : Fin n × Bool) (z : V) : ℂ :=
  let c := ∑ h, create h i.val j.val * (G z)⁻¹ h d.1
  let p := annihilate d.1 i.val j.val
  if d.2 then (2 : ℂ)⁻¹ * I * (c + p) else (2 : ℂ)⁻¹ * (c - p)

/-- Log-density term of the weighted contraction. -/
@[expose] def polyLower (L : V → ℝ) (i : PolyIndex n b) (j : PolyIndex n a) (z : V) : ℂ :=
  -(∑ h, annihilate h i.val j.val * wirtinger (fun y ↦ (L y : ℂ)) z (Pi.single h 1))

/-- Smoothness of the principal coefficients on the chart target. -/
theorem IsPositiveForm.polyPrincipal_smooth (hw : IsPositiveForm w) (e : Chart n X)
    (i : PolyIndex n b) (j : PolyIndex n a) (d : Fin n × Bool) :
    ContDiffOn ℝ ∞ (polyPrincipal (metricMatrix w e) i j d) e.val.target := by
  intro z hz
  have hc : ContDiffAt ℝ ∞
      (fun y ↦ ∑ h, create h i.val j.val * (metricMatrix w e y)⁻¹ h d.1) z :=
    ContDiffAt.sum fun h _ ↦ contDiffAt_const.mul
      (hw.contDiffAt_inverse_metric_entry e hz h d.1)
  apply ContDiffAt.contDiffWithinAt
  unfold polyPrincipal
  by_cases hd : d.2 = true
  · simp only [hd, ite_true]
    exact contDiffAt_const.mul (hc.add contDiffAt_const)
  · simp only [hd]
    exact contDiffAt_const.mul (hc.sub contDiffAt_const)

/-- Smoothness of the log-density term on the chart target. -/
theorem IsPositiveForm.polyLower_smooth [IsManifold 𝓘(ℂ, V) ω X] (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e : Chart n X) (i : PolyIndex n b) (j : PolyIndex n a) :
    ContDiffOn ℝ ∞ (polyLower (chartLogWeight w f e) i j) e.val.target := by
  intro z hz
  have hL : ContDiffAt ℝ ∞ (fun y ↦ (chartLogWeight w f e y : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (hw.chartLogWeight_smooth f e hz)
  have hd := hL.fderiv_right (m := ∞) (by simp)
  apply ContDiffAt.contDiffWithinAt
  unfold polyLower
  refine ContDiffAt.neg (ContDiffAt.sum fun h _ ↦ contDiffAt_const.mul ?_)
  exact ((hd.clm_apply contDiffAt_const).sub
    ((hd.clm_apply contDiffAt_const).const_smul I)).const_smul (2 : ℂ)⁻¹

variable (G : (Fin n → ℂ) → M n) (L : (Fin n → ℂ) → ℝ)

private def contribution (u : V → W) (z : V) (R S : Finset (Fin n)) : ℂ :=
  (∑ h, create h R S * raisedBar G h u z S) -
    ∑ h, annihilate h R S * weightedPartial L h u z S

private theorem polyDirac_sum (u : V → W) (z : V) (R : Finset (Fin n)) :
    polyDirac G L u z R = ∑ S, contribution G L u z R S := by
  simp only [polyDirac, polyDolbeault, polyCodifferential, Pi.add_apply, Pi.neg_apply,
    Finset.sum_apply, mulVec, dotProduct, ← sub_eq_add_neg, contribution, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) Finset.sum_comm Finset.sum_comm

private theorem contribution_eq (hu : DifferentiableAt ℝ u z)
    (i : PolyIndex n b) (j : PolyIndex n a) :
    contribution G L u z i.val j.val =
      (∑ d, polyPrincipal G i j d z * fderiv ℝ (fun y ↦ u y j.val) z (polyDirection n d)) +
      polyLower L i j z * u z j.val := by
  have hcreate : (∑ h, create h i.val j.val * raisedBar G h u z j.val) =
      ∑ k, (∑ h, create h i.val j.val * (G z)⁻¹ h k) *
        wirtingerBar u z (Pi.single k 1) j.val := by
    simp only [raisedBar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hann : (∑ h, annihilate h i.val j.val * weightedPartial L h u z j.val) =
      (∑ h, annihilate h i.val j.val * wirtinger u z (Pi.single h 1) j.val) +
      (∑ h, annihilate h i.val j.val * wirtinger (fun y ↦ (L y : ℂ)) z (Pi.single h 1)) *
        u z j.val := by
    simp only [weightedPartial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [contribution, hcreate, hann, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib,
    Fintype.sum_prod_type, polyLower, neg_mul, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [polyDirection, polyPrincipal, Bool.false_eq_true, ite_false, ite_true, wirtinger,
    wirtingerBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, fderiv_apply hu,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  ring

private theorem contribution_zero (hu : DifferentiableAt ℝ u z) (R S : Finset (Fin n))
    (h : ∀ᶠ y in 𝓝 z, u y S = 0) : contribution G L u z R S = 0 := by
  have he : (fun y ↦ u y S) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := h
  have hd (x : V) : fderiv ℝ u z x S = 0 := by
    have hh := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_apply hu, fderiv_const_apply] at hh
    exact congrArg (fun d : V →L[ℝ] ℂ ↦ d x) hh
  simp only [contribution, raisedBar, weightedPartial, Finset.sum_apply, Pi.smul_apply,
    wirtinger, wirtingerBar, Pi.add_apply, Pi.sub_apply, hd, h.self_of_nhds, smul_zero,
    add_zero, sub_zero, mul_zero, Finset.sum_const_zero]

/-- Real first-order expression on a germ supported in a fixed parity. -/
theorem polyDirac_eq_firstOrder (hu : DifferentiableAt ℝ u z)
    (hgrade : ∀ᶠ y in 𝓝 z, ∀ J : Finset (Fin n), J.card % 2 ≠ a → u y J = 0)
    (i : PolyIndex n b) :
    polyDirac G L u z i.val = firstOrder (polyDirection n) (polyPrincipal G) (polyLower L)
      (fun (j : PolyIndex n a) y ↦ u y j.val) i z := by
  rw [polyDirac_sum, ← Fintype.sum_subtype_add_sum_subtype
    (fun J : Finset (Fin n) ↦ J.card % 2 = a)]
  have hzero : ∀ j : {J : Finset (Fin n) // ¬J.card % 2 = a},
      contribution G L u z i.val j.val = 0 := fun j ↦
    contribution_zero G L hu i.val j.val (hgrade.mono fun _ h ↦ h j.val j.property)
  rw [Finset.sum_eq_zero (fun j _ ↦ hzero j), add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ contribution_eq G L hu i j

/-- In a chart the graded operator on global sections is a scalar first-order system. -/
theorem PolySection.polyDirac_eq_firstOrder {hw : IsPositiveForm w}
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} (s : PolySection hw f) (hs : s ∈ grade hw f a)
    (e : Chart n X) (hz : z ∈ e.val.target) (i : PolyIndex n b) :
    polyDirac (metricMatrix w e) (chartLogWeight w f e) (s.coeff e) z i.val =
      firstOrder (polyDirection n) (polyPrincipal (metricMatrix w e))
        (polyLower (chartLogWeight w f e)) (fun (j : PolyIndex n a) y ↦ s.coeff e y j.val) i z :=
  LeanGeometry.Kahler.polyDirac_eq_firstOrder _ _
    ((s.smooth e hz).differentiableAt (by simp))
    ((e.val.open_target.eventually_mem hz).mono fun y hy ↦ hs e y hy) i

/-- Extend a tuple of functions by zero in all exterior degrees of the other parity. -/
@[expose] def polyOfGrade (v : PolyIndex n a → V → ℂ) (z : V) (J : Finset (Fin n)) : ℂ :=
  if h : J.card % 2 = a then v ⟨J, h⟩ z else 0

variable {v : PolyIndex n a → (Fin n → ℂ) → ℂ}

@[simp] theorem polyOfGrade_apply (v : PolyIndex n a → V → ℂ) (z : V) (j : PolyIndex n a) :
    polyOfGrade v z j.val = v j z := by
  exact dite_eq_left j.property

theorem polyOfGrade_zero (v : PolyIndex n a → V → ℂ) (z : V) (J : Finset (Fin n))
    (h : J.card % 2 ≠ a) : polyOfGrade v z J = 0 :=
  dite_eq_right h

/-- Smooth coefficient functions give a smooth local polyvector field. -/
theorem contDiff_polyOfGrade (hv : ∀ j, ContDiff ℝ ∞ (v j)) : ContDiff ℝ ∞ (polyOfGrade v) := by
  refine contDiff_pi.mpr fun J ↦ ?_
  by_cases h : J.card % 2 = a
  · simpa only [polyOfGrade, dite_eq_left h] using hv ⟨J, h⟩
  simp only [polyOfGrade, dite_eq_right h]
  exact contDiff_const

/-- A common closed support bound is preserved under zero extension in the missing grades. -/
theorem tsupport_polyOfGrade_subset {K : Set V} (hK : IsClosed K)
    (hv : ∀ j, tsupport (v j) ⊆ K) : tsupport (polyOfGrade v) ⊆ K := by
  refine closure_minimal (fun x hx ↦ ?_) hK
  by_contra hn
  apply hx
  funext J
  by_cases h : J.card % 2 = a
  · rw [polyOfGrade, dite_eq_left h]
    exact image_eq_zero_of_notMem_tsupport (mt (@hv ⟨J, h⟩ x) hn)
  exact polyOfGrade_zero v x J h

/-- Coordinate expression on arbitrary differentiable local inputs of a single grade. -/
theorem polyDirac_polyOfGrade (hv : ∀ j, DifferentiableAt ℝ (v j) z) (i : PolyIndex n b) :
    polyDirac G L (polyOfGrade v) z i.val =
      firstOrder (polyDirection n) (polyPrincipal G) (polyLower L) v i z := by
  have hd : DifferentiableAt ℝ (polyOfGrade v) z := by
    refine differentiableAt_pi.mpr fun J ↦ ?_
    by_cases h : J.card % 2 = a
    · simpa only [polyOfGrade, dite_eq_left h] using hv ⟨J, h⟩
    simp only [polyOfGrade, dite_eq_right h]
    exact differentiableAt_const _
  have hs := polyDirac_eq_firstOrder G L hd
    (Eventually.of_forall fun y ↦ polyOfGrade_zero v y) i
  simpa only [polyOfGrade_apply] using hs

end LeanGeometry.Kahler
