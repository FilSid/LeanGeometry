module

public import LeanGeometry.Ilmanen1995.UnorientedChartConormal
public import LeanGeometry.Ilmanen1995.UnorientedTriangleSeams
import all LeanGeometry.Ilmanen1995.NonlinearBoundaryPeriod -- open-interval integral congruence
import all LeanGeometry.Ilmanen1995.RadialWedgeTriangles -- reference triangle inequality form
import LeanGeometry.Ilmanen1995.RadialWedgeOrientation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Reflection preserves an immersed triangle's actual inward edge integrals -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function InnerProductGeometry Set
open scoped ContDiff BigOperators

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "J" => Icc (0 : ℝ) 1
local notation "J°" => Ioo (0 : ℝ) 1

/-- The reflection of the reference triangle across its diagonal. -/
public def referenceTriangleReflection : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ

private def reflectedTriangleSide : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private theorem referenceTriangleReflection_mem {z : Plane} (hz : z ∈ Δ) :
    referenceTriangleReflection z ∈ Δ := by
  obtain ⟨h₀,h₁,h₂⟩ := mem_triangle_iff.mp hz
  apply mem_triangle_iff.mpr
  exact ⟨h₁,h₀,add_comm z.1 z.2 ▸ h₂⟩

/-- Reflection maps the entire closed reference triangle to itself. -/
public theorem referenceTriangleReflection_image :
    referenceTriangleReflection '' Δ = Δ := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact referenceTriangleReflection_mem hz
  · intro z hz
    exact ⟨referenceTriangleReflection z,referenceTriangleReflection_mem hz,rfl⟩

/-- The reflection reverses the ordered Cartesian orientation. -/
public theorem referenceTriangleReflection_det :
    referenceTriangleReflection.toLinearEquiv.toLinearMap.det = -1 := by
  let b := Module.Basis.finTwoProd ℝ
  have hB : (b : Fin 2 → Plane) = ![(1,0),(0,1)] := by
    funext i
    fin_cases i <;> simp [b]
  have h : b.det (referenceTriangleReflection.toLinearEquiv.toLinearMap ∘ b) =
      referenceTriangleReflection.toLinearEquiv.toLinearMap.det := by
    rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one]
  have hSwap : (referenceTriangleReflection.toLinearEquiv.toLinearMap ∘ b : Fin 2 → Plane) =
      ![(0,1),(1,0)] := by
    rw [hB]
    funext i
    fin_cases i <;> rfl
  rw [← h,hSwap,basis_det_finTwoProd_eq_planarEdgeCross]
  norm_num [planarEdgeCross]

private theorem referenceTriangleReflection_edge (i : Fin 3) (t : ℝ) :
    referenceTriangleReflection (coordinateTriangleEdge i t) =
      coordinateTriangleEdge (reflectedTriangleSide i) (1-t) := by
  fin_cases i
  · change ((0,t) : Plane) = (0,1-(1-t))
    rw [sub_sub_cancel]
  · change ((t,1-t) : Plane) = (1-(1-t),1-t)
    rw [sub_sub_cancel]
  · rfl

private theorem referenceTriangleReflection_angleIndex (i : Fin 3) :
    reflectedTriangleSide (i+1) + 1 = reflectedTriangleSide i := by
  fin_cases i <;> decide

private theorem reflect_time_mem {t : ℝ} (ht : t ∈ J) : 1-t ∈ J :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

private theorem reflect_open_time_mem {t : ℝ} (ht : t ∈ J°) : 1-t ∈ J° :=
  ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

private theorem reference_triangleEdge_regular (i : Fin 3) : ContDiff ℝ 2 (coordinateTriangleEdge i) := by
  fin_cases i
  · exact contDiff_id.prodMk contDiff_const
  · exact (contDiff_const.sub contDiff_id).prodMk contDiff_id
  · exact contDiff_const.prodMk (contDiff_const.sub contDiff_id)

/-- Reflection changes the reference orientation and reverses each side
parameter. These two reversals preserve the actual inward conormal and
hence the sum of geodesic-curvature integrals. The numerical corner
angles are preserved by the induced permutation of the three corners. -/
public theorem referenceTriangleReflection_preserves_edge_and_corner_sums
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Plane → E}
    (hH : ∀ z ∈ Δ, ContDiffAt ℝ 2 H z)
    (hRank : ∀ z ∈ Δ, Injective (fderiv ℝ H z)) :
    let G := H ∘ referenceTriangleReflection
    let edge₁ (i : Fin 3) := H ∘ coordinateTriangleEdge i
    let edge₂ (i : Fin 3) := G ∘ coordinateTriangleEdge i
    (∑ i : Fin 3, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (edge₂ i)
      (planarImmersionPathConormal G (coordinateTriangleEdge i)) t) =
    (∑ i : Fin 3, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (edge₁ i)
      (planarImmersionPathConormal H (coordinateTriangleEdge i)) t)
    ∧
    (∑ i : Fin 3, (Real.pi - angle (-(deriv (edge₂ i) 1)) (deriv (edge₂ (i+1)) 0))) =
    (∑ i : Fin 3, (Real.pi - angle (-(deriv (edge₁ i) 1)) (deriv (edge₁ (i+1)) 0))) := by
  intro G edge₁ edge₂
  have hΓ (i : Fin 3) (t : ℝ) : edge₂ i t = edge₁ (reflectedTriangleSide i) (1-t) :=
    congrArg H (referenceTriangleReflection_edge i t)
  have hDiff (i : Fin 3) (t : ℝ) (ht : t ∈ J) : DifferentiableAt ℝ (edge₁ i) t :=
    ((hH _ (coordinateTriangleEdge_mem i ht)).differentiableAt (by decide)).comp t
      ((reference_triangleEdge_regular i).differentiable (by decide) t)
  have hRevDer (i : Fin 3) (t : ℝ) (ht : t ∈ J) :
      deriv (edge₂ i) t = -deriv (edge₁ (reflectedTriangleSide i)) (1-t) := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1-x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h := ((hDiff (reflectedTriangleSide i) (1-t) (reflect_time_mem ht)).hasDerivAt.scomp t hd)
    rw [show edge₂ i = (edge₁ (reflectedTriangleSide i)) ∘ (fun x : ℝ ↦ 1-x) from funext (hΓ i),
      h.deriv,neg_one_smul]
  have hN (i : Fin 3) (t : ℝ) (ht : t ∈ J°) :
      planarImmersionPathConormal G (coordinateTriangleEdge i) t =
        planarImmersionPathConormal H (coordinateTriangleEdge (reflectedTriangleSide i)) (1-t) := by
    let p := coordinateTriangleEdge i
    let q := coordinateTriangleEdge (reflectedTriangleSide i)
    let r := q ∘ (fun x : ℝ ↦ 1-x)
    have hr : r = referenceTriangleReflection ∘ p :=
      funext (fun x ↦ (referenceTriangleReflection_edge i x).symm)
    have hz : r t ∈ Δ := coordinateTriangleEdge_mem _ (reflect_time_mem (Ioo_subset_Icc_self ht))
    have hHd := (hH _ hz).differentiableAt (by decide)
    have hFac : fderiv ℝ G (p t) =
        (fderiv ℝ H (r t)).comp (referenceTriangleReflection : Plane →L[ℝ] Plane) := by
      have hArg : r t = referenceTriangleReflection (p t) := congrFun hr t
      have hHd' : DifferentiableAt ℝ H (referenceTriangleReflection (p t)) := hArg ▸ hHd
      change fderiv ℝ (H ∘ referenceTriangleReflection) (p t) = _
      have hD : HasFDerivAt (referenceTriangleReflection : Plane → Plane)
          (referenceTriangleReflection : Plane →L[ℝ] Plane) (p t) :=
        referenceTriangleReflection.toContinuousLinearMap.hasFDerivAt
      rw [fderiv_comp (p t) hHd' hD.differentiableAt,hArg,hD.fderiv]
    have hrd : DifferentiableAt ℝ r t := by
      rw [hr]
      exact referenceTriangleReflection.differentiableAt.comp t
        ((reference_triangleEdge_regular i).differentiable (by decide) t)
    have hSame : G ∘ p = H ∘ r := by rw [hr]; rfl
    have hNeg := planarImmersionPathConormal_neg_of_negative_chart_change
      (F := G) (G := H) (p := p) (q := r) (s := t) (t := t)
      referenceTriangleReflection hFac (by rw [referenceTriangleReflection_det]; norm_num)
      hHd (hRank _ hz) hrd (r := 1) zero_lt_one (by rw [one_smul,hSame])
    have hqIn : Injective q := by
      dsimp [q]
      generalize reflectedTriangleSide i = j
      intro x y h
      fin_cases j
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
      · exact sub_right_inj.mp (congrArg Prod.snd h)
    have hR := planarImmersionPathConormal_reverse (X := H) (p := r) (q := q)
      (fun _ _ ↦ rfl) hqIn.injOn (fun u hu ↦ hDiff _ u (Ioo_subset_Icc_self hu))
      ht (reflect_open_time_mem ht) rfl
    rw [hNeg,hR,neg_neg]
  have hSide (i : Fin 3) :
      (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (edge₂ i)
        (planarImmersionPathConormal G (coordinateTriangleEdge i)) t) =
      ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (edge₁ (reflectedTriangleSide i))
        (planarImmersionPathConormal H (coordinateTriangleEdge (reflectedTriangleSide i))) t := by
    have h := integral_signedGeodesicEdgeDensity_congr_Ioo (E := E) (a := 0) (b := 1) zero_le_one
      (γ₂ := fun t ↦ edge₁ (reflectedTriangleSide i) (1-t))
      (n₂ := fun t ↦ planarImmersionPathConormal H (coordinateTriangleEdge (reflectedTriangleSide i)) (1-t))
      (fun t _ ↦ hΓ i t) (hN i)
    exact h.trans (integral_signedGeodesicEdgeDensity_reverse_same_conormal _ _)
  have hAngle (i : Fin 3) :
      angle (-(deriv (edge₂ i) 1)) (deriv (edge₂ (i+1)) 0) =
      angle (-(deriv (edge₁ (reflectedTriangleSide (i+1))) 1))
        (deriv (edge₁ (reflectedTriangleSide (i+1)+1)) 0) := by
    rw [hRevDer i 1 ⟨zero_le_one,le_rfl⟩,hRevDer (i+1) 0 ⟨le_rfl,zero_le_one⟩,
      sub_self,sub_zero,neg_neg,angle_comm,referenceTriangleReflection_angleIndex]
  constructor
  · simp_rw [hSide]
    exact Equiv.sum_comp reflectedTriangleSide (fun i ↦
      ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (edge₁ i)
        (planarImmersionPathConormal H (coordinateTriangleEdge i)) t)
  · simp_rw [hAngle]
    change (∑ i : Fin 3, (fun j ↦ Real.pi - angle (-(deriv (edge₁ j) 1))
      (deriv (edge₁ (j+1)) 0)) (reflectedTriangleSide (i+1))) = _
    exact Equiv.sum_comp ((Equiv.addRight (1 : Fin 3)).trans reflectedTriangleSide)
      (fun i ↦ Real.pi - angle (-(deriv (edge₁ i) 1)) (deriv (edge₁ (i+1)) 0))

end LeanGeometry.Ilmanen1995
