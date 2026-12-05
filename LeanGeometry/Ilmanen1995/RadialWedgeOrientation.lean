module

public import LeanGeometry.Ilmanen1995.RadialWedgeTriangles
public import LeanGeometry.Ilmanen1995.EdgeNormalCollar
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive Jacobians for the explicit radial triangles -/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

private theorem fderiv_apply_fst_of_hasDerivAt {f : Plane → Plane} {z u : Plane}
    (hf : DifferentiableAt ℝ f z) (h : HasDerivAt (fun t : ℝ ↦ f (t,z.2)) u z.1) :
    fderiv ℝ f z (1,0) = u := by
  have hLine : HasDerivAt (fun t : ℝ ↦ (t,z.2)) (1,0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt z.1 hLine).unique h

private theorem fderiv_apply_snd_of_hasDerivAt {f : Plane → Plane} {z u : Plane}
    (hf : DifferentiableAt ℝ f z) (h : HasDerivAt (fun t : ℝ ↦ f (z.1,t)) u z.2) :
    fderiv ℝ f z (0,1) = u := by
  have hLine : HasDerivAt (fun t : ℝ ↦ (z.1,t)) (0,1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt z.2 hLine).unique h

/-- The outer chart preserves orientation wherever its radius and
radial thickness are positive. This is its exact Jacobian in the
ordered Cartesian coordinates. -/
public theorem radialWedgeOuter_jacobian (a : ℝ) {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) (z : Plane) :
    planarEdgeCross (fderiv ℝ (radialWedgeOuter a R) z (1,0))
      (fderiv ℝ (radialWedgeOuter a R) z (0,1)) =
      2 * (R z.2-a) * (radialWedgeOuter a R z).1 := by
  have hf := (radialWedgeOuter_contDiff hR a).differentiable (by norm_num) z
  let A := R z.2-a
  let X := fun s : ℝ ↦ a+z.1*(R s-a)
  let X' := z.1 * deriv R z.2
  let Y := fun s : ℝ ↦ 2*s-1
  have hA : HasDerivAt (fun t : ℝ ↦ a+t*A) A z.1 := by
    simpa using ((hasDerivAt_id z.1).mul_const A).const_add a
  have hX : HasDerivAt X X' z.2 :=
    ((((hR.differentiable (by norm_num) z.2).hasDerivAt).sub_const a).const_mul z.1).const_add a
  have hY : HasDerivAt Y 2 z.2 := by
    simpa [Y] using ((hasDerivAt_id z.2).const_mul (2 : ℝ)).sub_const 1
  have h₁ := fderiv_apply_fst_of_hasDerivAt hf (hA.prodMk (hA.mul_const (Y z.2)))
  have h₂ := fderiv_apply_snd_of_hasDerivAt hf (hX.prodMk (hX.mul hY))
  change fderiv ℝ (radialWedgeOuter a R) z (1,0) = (A,A*Y z.2) at h₁
  change fderiv ℝ (radialWedgeOuter a R) z (0,1) = (X',X'*Y z.2+X z.2*2) at h₂
  rw [h₁,h₂]
  unfold planarEdgeCross
  change A * (X'*Y z.2+X z.2*2) - (A*Y z.2)*X' = 2*A*X z.2
  ring

/-- The center fan triangle has constant positive Jacobian. -/
public theorem radialWedgeCenter_jacobian (a : ℝ) (z : Plane) :
    planarEdgeCross (fderiv ℝ (radialWedgeCenter a) z (1,0))
      (fderiv ℝ (radialWedgeCenter a) z (0,1)) = 2*a^2 := by
  have hf : DifferentiableAt ℝ (radialWedgeCenter a) z := by unfold radialWedgeCenter; fun_prop
  have hF : HasDerivAt (fun t : ℝ ↦ radialWedgeCenter a (t,z.2)) (a,-a) z.1 := by
    simpa [radialWedgeCenter] using
      (((hasDerivAt_id z.1).add_const z.2).const_mul a).prodMk
        (((hasDerivAt_id z.1).const_sub z.2).const_mul a)
  have hS : HasDerivAt (fun t : ℝ ↦ radialWedgeCenter a (z.1,t)) (a,a) z.2 := by
    simpa [radialWedgeCenter] using
      (((hasDerivAt_id z.2).const_add z.1).const_mul a).prodMk
        (((hasDerivAt_id z.2).sub_const z.1).const_mul a)
  rw [fderiv_apply_fst_of_hasDerivAt hf hF,fderiv_apply_snd_of_hasDerivAt hf hS]
  unfold planarEdgeCross
  dsimp
  ring

private theorem radialWedgeFlip_fderiv (z : Plane) :
    fderiv ℝ radialWedgeFlip z = -ContinuousLinearMap.id ℝ Plane := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) ((1,1) : Plane) z).sub (hasFDerivAt_id z)
  have he : ((fun _ : Plane ↦ ((1,1) : Plane)) - id) = radialWedgeFlip := rfl
  rw [he,zero_sub] at h
  exact h.fderiv

/-- The half-turn in parameter space preserves orientation, so the
upper radial chart has the same positive Jacobian formula at the
rotated coordinate. -/
public theorem radialWedgeOuterUpper_jacobian (a : ℝ) {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) (z : Plane) :
    planarEdgeCross (fderiv ℝ (radialWedgeOuterUpper a R) z (1,0))
      (fderiv ℝ (radialWedgeOuterUpper a R) z (0,1)) =
      2 * (R (radialWedgeFlip z).2-a) * (radialWedgeOuterUpper a R z).1 := by
  have hD := (radialWedgeOuter_contDiff hR a).differentiable (by norm_num) (radialWedgeFlip z)
  have hFlip : DifferentiableAt ℝ radialWedgeFlip z := by unfold radialWedgeFlip; fun_prop
  have hComp : fderiv ℝ (radialWedgeOuterUpper a R) z =
      (fderiv ℝ (radialWedgeOuter a R) (radialWedgeFlip z)).comp
        (-ContinuousLinearMap.id ℝ Plane) := by
    change fderiv ℝ (radialWedgeOuter a R ∘ radialWedgeFlip) z = _
    rw [fderiv_comp z hD hFlip,radialWedgeFlip_fderiv]
  rw [hComp]
  simp only [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg]
  have hNeg (u v : Plane) : planarEdgeCross (-u) (-v) = planarEdgeCross u v := by
    unfold planarEdgeCross
    simp
  rw [hNeg,radialWedgeOuter_jacobian a hR]
  rfl


/-- The determinant in the actual ordered Cartesian basis is the
two-coordinate cross product used in the explicit chart formula. -/
public theorem basis_det_finTwoProd_eq_planarEdgeCross (u v : Plane) :
    (Module.Basis.finTwoProd ℝ).det ![u,v] = planarEdgeCross u v := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply,Module.Basis.coe_finTwoProd_repr,planarEdgeCross,mul_comm]

/-- All three triangle charts induce the same positive Cartesian
orientation, including along their shared edges and vertices. -/
public theorem radialWedgeTriangle_positive_basis_det {a : ℝ} {R : ℝ → ℝ}
    (ha : 0 < a) (hR : ContDiff ℝ 1 R) (hRad : ∀ t ∈ Icc (0 : ℝ) 1, a < R t) :
    ∀ f ∈ ({radialWedgeCenter a,radialWedgeOuter a R,radialWedgeOuterUpper a R} :
      Set (Plane → Plane)), ∀ z ∈ standardCoordinateTriangle,
        0 < (Module.Basis.finTwoProd ℝ).det
          ![fderiv ℝ f z (1,0),fderiv ℝ f z (0,1)] := by
  have hPos (w : Plane) (h₁ : 0 ≤ w.1) (h₂ : w.2 ∈ Icc 0 1) :
      0 < 2 * (R w.2-a) * (radialWedgeOuter a R w).1 := by
    have hThickness := sub_pos.mpr (hRad _ h₂)
    exact mul_pos (mul_pos (by norm_num) hThickness)
      (add_pos_of_pos_of_nonneg ha (mul_nonneg h₁ hThickness.le))
  intro f hf z hz
  have hz₁ : z.1 ∈ Icc 0 1 := hz.1
  have hz₂ : z.2 ∈ Icc 0 1 := ⟨hz.2.1,by linarith [hz.2.2,hz₁.1]⟩
  rw [basis_det_finTwoProd_eq_planarEdgeCross]
  rcases hf with (rfl | rfl | rfl)
  · rw [radialWedgeCenter_jacobian]
    positivity
  · rw [radialWedgeOuter_jacobian a hR]
    exact hPos _ hz₁.1 hz₂
  · rw [radialWedgeOuterUpper_jacobian a hR]
    exact hPos (radialWedgeFlip z) (sub_nonneg.mpr hz₁.2)
      ⟨sub_nonneg.mpr hz₂.2,sub_le_self _ hz₂.1⟩

end LeanGeometry.Ilmanen1995
