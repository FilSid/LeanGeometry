module

public import LeanGeometry.GMT.QValued.Sobolev
public import LeanGeometry.GMT.QValued.DLSCubeEuclidean

/-!
# Orthogonal face projections on Euclidean cubes

Each interior point can be mapped to any face without increasing distances.
The squared changes in the distances to all faces add up to at most
twice the squared Euclidean distance, independently of the dimension.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric

variable {m : ℕ} {a x y : Source m} {R : ℝ}
local notation "X" => Source m
local notation "I" => Fin m × Bool

/-- Closed Euclidean cube of half-side length R. -/
@[expose] def dlsClosedCube (a : X) (R : ℝ) : Set X :=
  {z | ∀ i, |z i - a i| ≤ R}

/-- Replace one coordinate by the value on the selected face. -/
@[expose] def dlsCubeFace (a : X) (R : ℝ) (i : I) (x : X) : X :=
  WithLp.toLp 2 (fun j => if j = i.1 then a j + (if i.2 then R else -R) else x j)

/-- Distance to the topological boundary of a cube. -/
@[expose] def dlsCubeDepth (a : X) (R : ℝ) (x : X) : ℝ :=
  infDist x (frontier (dlsClosedCube a R))

local notation "C" => dlsClosedCube a R
local notation "F" => dlsCubeFace a R
local notation "δ" => dlsCubeDepth a R

theorem dlsCubeFace_lipschitz (a : X) (R : ℝ) (i : I) :
    LipschitzWith 1 (dlsCubeFace a R i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : j = i.1
  · simp only [dlsCubeFace,WithLp.ofLp_toLp,h,ite_true,dist_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow]
    exact sq_nonneg _
  · simp only [dlsCubeFace,WithLp.ofLp_toLp,ite_eq_right h,le_refl]

theorem dlsCubeDepth_lipschitz (a : X) (R : ℝ) :
    LipschitzWith 1 (dlsCubeDepth a R) :=
  lipschitz_infDist_pt _

theorem dlsCubeDepth_nonneg (a : X) (R : ℝ) (x : X) :
    0 ≤ dlsCubeDepth a R x := infDist_nonneg

theorem dlsCubeFace_dist (a : X) (R : ℝ) (i : I) (x : X) :
    dist (dlsCubeFace a R i x) x = dist (a i.1 + (if i.2 then R else -R)) (x i.1) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,Finset.sum_eq_single i.1]
  · simp [dlsCubeFace]
  · intro j _ hj
    simp [dlsCubeFace,hj]
  · simp

theorem dlsCubeFace_mem (hR : 0 < R) (hx : x ∈ C) (i : I) :
    F i x ∈ frontier C := by
  rw [dlsClosedCube,euclideanCube_frontier _ hR,mem_preimage,mem_sphere]
  apply le_antisymm
  · rw [dist_pi_le_iff hR.le]
    intro j
    by_cases hj : j = i.1
    · cases hb : i.2 <;> simp [dlsCubeFace,hj,hb,abs_of_pos hR]
    · simpa only [Real.dist_eq,dlsCubeFace,WithLp.ofLp_toLp,ite_eq_right hj] using hx j
  · refine le_trans ?_ (dist_le_pi_dist _ _ i.1)
    cases hb : i.2 <;> simp [dlsCubeFace,hb,abs_of_pos hR]

theorem dlsClosedCube_isClosed (a : X) (R : ℝ) : IsClosed (dlsClosedCube a R) := by
  rw [dlsClosedCube,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem dlsCubeDepth_le_face (hR : 0 < R) (hx : x ∈ C) (i : I) :
    δ x ≤ dist (F i x) x :=
  (infDist_le_dist_of_mem (dlsCubeFace_mem hR hx i)).trans_eq (dist_comm _ _)

theorem dlsCubeFace_sum_sq (a : X) (R : ℝ) (x y : X) :
    (∑ i : I, (dist (dlsCubeFace a R i x) x - dist (dlsCubeFace a R i y) y)^2)
      ≤ 2 * dist x y ^ 2 := by
  rw [Fintype.sum_prod_type,PiLp.dist_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Fintype.sum_bool,two_mul]
  apply add_le_add <;> rw [dlsCubeFace_dist,dlsCubeFace_dist] <;>
    apply sq_le_sq.mpr <;> rw [abs_of_nonneg dist_nonneg] <;> rw [dist_comm _ (x j),dist_comm _ (y j)] <;> exact abs_dist_sub_le _ _ _

variable [NeZero m]

theorem dlsCubeDepth_eq_zero_iff (hR : 0 < R) : δ x = 0 ↔ x ∈ frontier C :=
  (isClosed_frontier.mem_iff_infDist_zero
    ⟨_,dlsCubeFace_mem hR (x:=a) (fun _ => by simpa using hR.le) (0,true)⟩).symm

theorem dlsCubeFace_nearest (hR : 0 < R) (hx : x ∈ C) :
    ∃ i : I, dist (F i x) x = δ x := by
  obtain ⟨y,hy,he⟩ := isClosed_frontier.exists_infDist_eq_dist
    ⟨_,dlsCubeFace_mem hR hx (0,true)⟩ x
  rw [dlsClosedCube,euclideanCube_frontier _ hR,mem_preimage,mem_sphere] at hy
  have hh : ¬ ∀ j, dist (y j) (a j) < R := fun h =>
    hy.not_lt ((dist_pi_lt_iff hR).mpr h)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  have heq : |y j - a j| = R :=
    le_antisymm ((dist_le_pi_dist y.ofLp a.ofLp j).trans_eq hy) hj
  obtain ⟨b,hb⟩ : ∃ b : Bool, a j + (if b then R else -R) = y j := by
    rcases (abs_eq hR.le).mp heq with h|h
    · exact ⟨true,by simp; linarith⟩
    · exact ⟨false,by simp; linarith⟩
  refine ⟨(j,b),le_antisymm ?_ (dlsCubeDepth_le_face hR hx _)⟩
  rw [dlsCubeFace_dist,dlsCubeDepth,he,dist_comm x y]
  change dist (a j + (if b then R else -R)) (x j) ≤ _
  rw [hb]
  exact PiLp.dist_apply_le y x j

end LeanGeometry.QValued
