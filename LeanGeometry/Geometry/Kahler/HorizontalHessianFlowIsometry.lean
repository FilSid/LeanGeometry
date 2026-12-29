module

public import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! # The horizontal dilation in a pulled back metric

Pulling back the original form and a second form defining a projection
determines the change of lengths in each summand. Factoring out the
horizontal dilation leaves an isometry, and the differential intertwines
the two projections.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "B" => (V [⋀^Fin 2]→L[ℝ] ℝ)

private theorem pairing_raised (hw : IsPositiveForm w) (b : ↥(closedForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
    w.val e z ![P *ᵥ u, v] = b.val e z ![u, v] ∧
    w.val e z ![u, P *ᵥ v] = b.val e z ![u, v] := by
  let A := metricMatrix w e z
  let C := metricMatrix b e z
  let P := A⁻¹ * C
  have hAP : A * P = C := A.mul_nonsing_inv_cancel_left _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hw.posDef e hz).isUnit)
  have hPA : Pᴴ * A = C := by
    simpa only [conjTranspose_mul, (metricMatrix_isHermitian w e hz).eq,
      (metricMatrix_isHermitian b e hz).eq, A, C] using congrArg Matrix.conjTranspose hAP
  simp only [metricMatrix_eval w e hz, metricMatrix_eval b e hz]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hPA, mulVec_mulVec, hAP]
  exact ⟨rfl, rfl⟩

private theorem dilation_pairing (g b : B) (P : V →ₗ[ℝ] V)
    (hP : ∀ v, P (P v) = P v)
    (hp : ∀ u v, g ![P u,v] = b ![u,v] ∧ g ![u,P v] = b ![u,v]) (r : ℝ) (u v : V) :
    let R := r • P + (LinearMap.id - P)
    g ![R u,R v] = g ![u,v] + (r ^ 2 - 1) * b ![u,v] := by
  intro R
  have hl (x y : V) : g ![R x,y] = g ![x,y] + (r - 1) * g ![P x,y] := by
    change g.curryLeft (r • P x + (x - P x)) ![y] = _
    rw [map_add, map_smul, map_sub, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    change r * g ![P x,y] + (g ![x,y] - g ![P x,y]) = _
    ring
  have hr (x y : V) : g ![x,R y] = g ![x,y] + (r - 1) * g ![x,P y] := by
    change (g.curryLeft x).curryLeft (r • P y + (y - P y)) ![] = _
    rw [map_add, map_smul, map_sub, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    change r * g ![x,P y] + (g ![x,y] - g ![x,P y]) = _
    ring
  have hpp : g ![P u,P v] = b ![u,v] := by
    rw [(hp (P u) v).2, ← (hp (P u) v).1, hP, (hp u v).1]
  rw [hl, hr, hr, hpp, (hp u v).1, (hp u v).2]
  ring

/-- A holomorphic differential whose two pullbacks exhibit horizontal
dilation respects the projection. It factors as this dilation followed by
a real linear isometry for the original metric at the two base points. -/
theorem IsPositiveForm.exists_isometry_of_projection_pullback (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e q : Chart n X) {z y : V}
    (hz : z ∈ e.val.target) (hy : y ∈ q.val.target)
    (D : V →L[ℂ] V) {r : ℝ} (hr : r ≠ 0)
    (hP : let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
          P ^ 2 = P)
    (hg : ∀ u v, w.val q y ![D u, D v] = w.val e z ![u,v] + (r ^ 2 - 1) * b.val e z ![u,v])
    (hb : ∀ u v, b.val q y ![D u, D v] = r ^ 2 * b.val e z ![u,v]) :
    let J := LinearMap.toMatrix' D.toLinearMap
    let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
    let Q := (metricMatrix w q y)⁻¹ * metricMatrix b q y
    J * P = Q * J ∧
      ∃ L : V →L[ℝ] V, (∀ v, w.val q y ![L v, I • L v] = w.val e z ![v, I • v]) ∧
        ∀ v, D v = L (r • (P *ᵥ v) + (v - P *ᵥ v)) := by
  intro J P Q
  let A := P.mulVecLin.restrictScalars ℝ
  have ha (u : V) : A (A u) = A u := by
    change P *ᵥ (P *ᵥ u) = P *ᵥ u
    rw [mulVec_mulVec, ← sq, show P ^ 2 = P from hP]
  let R := r • A + (LinearMap.id - A)
  have hi : Function.Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    intro u hu
    change r • A u + (u - A u) = 0 at hu
    have h := congrArg A hu
    rw [map_add, map_smul, map_sub, ha, sub_self, add_zero, map_zero] at h
    rwa [(smul_eq_zero.mp h).resolve_left hr, smul_zero, zero_add, sub_zero] at hu
  have hs : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let E := LinearEquiv.ofBijective R ⟨hi, hs⟩
  let L := (D.restrictScalars ℝ).comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (v : V) : D v = L (R v) := by
    change D v = D (E.symm (E v))
    rw [E.symm_apply_apply]
  have he (v : V) : w.val q y ![L v, I • L v] = w.val e z ![v, I • v] := by
    obtain ⟨u,rfl⟩ := hs v
    rw [← hL, ← map_smul, hg]
    have hrot : I • R u = R (I • u) := by
      change I • (r • (P *ᵥ u) + (u - P *ᵥ u)) =
        r • (P *ᵥ (I • u)) + (I • u - P *ᵥ (I • u))
      rw [mulVec_smul, smul_add, smul_sub, smul_comm I r]
    rw [hrot]
    exact (dilation_pairing _ _ A ha (pairing_raised hw b e hz) r u (I • u)).symm
  refine ⟨?_, L, he, hL⟩
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    by_contra hn
    have h := hw e z hz v hn
    rw [← he, hv] at h
    change 0 < (w.val q y).curryLeft 0 ![I • (0 : V)] at h
    rw [map_zero] at h
    exact lt_irrefl _ h
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  have hD : Function.Surjective D := by
    intro v
    obtain ⟨u,hu⟩ := hsur v
    obtain ⟨t,ht⟩ := hs u
    exact ⟨t, by rw [hL, ht, hu]⟩
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_
  have hJ (x : V) : J *ᵥ x = D x := LinearMap.toMatrix'_mulVec D.toLinearMap x
  conv_lhs => rw [← mulVec_mulVec, hJ]
  conv_rhs => rw [← mulVec_mulVec, hJ]
  let d := D (P *ᵥ v) - Q *ᵥ D v
  by_contra hn
  have hd := hw q y hy d (sub_ne_zero.mpr hn)
  obtain ⟨u, hu⟩ := hD (I • d)
  rw [← hu] at hd
  change 0 < (w.val q y).curryLeft (D (P *ᵥ v) - Q *ᵥ D v) ![D u] at hd
  rw [map_sub, ContinuousAlternatingMap.sub_apply] at hd
  change 0 < w.val q y ![D (P *ᵥ v), D u] - w.val q y ![Q *ᵥ D v, D u] at hd
  have hv : b.val e z ![P *ᵥ v,u] = b.val e z ![v,u] := by
    rw [← (pairing_raised hw b e hz (P *ᵥ v) u).1, mulVec_mulVec, ← sq,
      show P ^ 2 = P from hP, (pairing_raised hw b e hz v u).1]
  rw [hg, (pairing_raised hw b e hz v u).1, hv, (pairing_raised hw b q hy (D v) (D u)).1,
    hb] at hd
  ring_nf at hd
  exact lt_irrefl _ hd

end LeanGeometry.Kahler
