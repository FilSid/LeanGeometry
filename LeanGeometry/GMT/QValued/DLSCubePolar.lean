module

public import LeanGeometry.GMT.QValued.DLSCubeFaces
public import LeanGeometry.GMT.QValued.DLSSphereBoundary
public import LeanGeometry.GMT.QValued.DLSRadialLebesgue

/-!
# Polar chart for the boundary of an axis-parallel cube

The ray in direction θ meets the boundary at distance R / ‖θ‖∞ from
the center. This parametrization is Lipschitz, so an almost everywhere
statement in angular coordinates transfers to Hausdorff surface measure.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology

variable {d : ℕ} {R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "M" => ((d+1:ℕ):ℝ)
variable {x y : Source (d+1)}

/-- Cube with center x and half side length R. -/
@[expose] def dlsOpenCube (x : X) (R : ℝ) : Opens X :=
  ⟨WithLp.ofLp ⁻¹' ball x.ofLp R,
    isOpen_ball.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin (d+1) => ℝ))⟩

/-- Sup norm of a Euclidean unit vector. -/
@[expose] def dlsCubeGauge (θ : S) : ℝ := ‖θ.val.ofLp‖
local notation "H" => dlsCubeGauge

/-- The physical boundary point in a given unit direction. -/
@[expose] def dlsCubePolar (x : X) (R : ℝ) (θ : S) := x + (R / H θ) • θ.val

theorem dlsOpenCube_frontier (x : X) (hR : 0 < R) :
    frontier (dlsOpenCube x R : Set X) = frontier (dlsClosedCube x R) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin (d+1) => ℝ)
  change frontier (e ⁻¹' ball x.ofLp R) = _
  rw [← e.preimage_frontier,frontier_ball _ hR.ne',dlsClosedCube,euclideanCube_frontier x hR]
  rfl

theorem dls_cube_dist_le (x y : X) :
    dist x y ≤ M * dist x.ofLp y.ofLp := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [PiLp.dist_sq_eq_of_L2,mul_pow]
  have hM : 1 ≤ M := by simp
  calc
    _ ≤ ∑ _ : Fin (d+1), dist x.ofLp y.ofLp ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg
        (dist_le_pi_dist x.ofLp y.ofLp i) 2
    _ = M * dist x.ofLp y.ofLp ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem dls_cube_ofLp_le (x y : X) : dist x.ofLp y.ofLp ≤ dist x y := by
  simpa using (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin (d+1) => ℝ)).dist_le_mul x y

theorem dlsOpenCube_subset_ball (x : X) (R : ℝ) :
    (dlsOpenCube x R : Set X) ⊆ ball x (M*R) := fun y hy =>
  mem_ball.mpr ((dls_cube_dist_le y x).trans_lt
    (mul_lt_mul_of_pos_left (show dist y.ofLp x.ofLp < R from hy) (by positivity)))

theorem dlsOpenCube_bounded (x : X) (R : ℝ) :
    IsBounded (dlsOpenCube x R : Set X) :=
  isBounded_ball.subset (dlsOpenCube_subset_ball x R)

theorem dlsCubeGauge_bound (θ : S) : 1 ≤ M * H θ := by
  simpa only [dlsCubeGauge,WithLp.ofLp_zero,dist_zero_right,norm_eq_of_mem_sphere] using
    dls_cube_dist_le θ.val 0

theorem dlsCubeGauge_pos (θ : S) : 0 < H θ :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (dlsCubeGauge_bound θ)) (by positivity)

theorem dlsCubeGauge_le (θ : S) : H θ ≤ 1 := by
  simpa only [dlsCubeGauge,WithLp.ofLp_zero,dist_zero_right,norm_eq_of_mem_sphere] using
    dls_cube_ofLp_le θ.val 0

theorem dlsCubeGauge_radius (hR : 0 < R) (θ : S) : R / H θ ∈ Icc R (M*R) := by
  rw [mem_Icc,le_div_iff₀ (dlsCubeGauge_pos θ),div_le_iff₀ (dlsCubeGauge_pos θ)]
  exact ⟨mul_le_of_le_one_right hR.le (dlsCubeGauge_le θ),
    by nlinarith [mul_le_mul_of_nonneg_left (dlsCubeGauge_bound θ) hR.le]⟩

theorem dlsCubePolar_mem (x : X) (hR : 0 < R) (θ : S) :
    dlsCubePolar x R θ ∈ frontier (dlsClosedCube x R) := by
  rw [dlsClosedCube,euclideanCube_frontier x hR,mem_preimage,mem_sphere,dist_eq_norm]
  have hp := dlsCubeGauge_pos θ
  simp only [dlsCubePolar,WithLp.ofLp_add,WithLp.ofLp_smul,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (div_nonneg hR.le hp.le)]
  exact div_mul_cancel₀ R hp.ne'

theorem dlsCubePolar_direction (hR : 0 < R) (hy : y ∈ frontier (dlsClosedCube x R)) :
    dlsCubePolar x R (dlsDirection x y) = y := by
  rw [dlsClosedCube,euclideanCube_frontier x hR,mem_preimage,mem_sphere] at hy
  have he := dls_center_add_direction x y
  have hn : ‖((x + dist y x • (dlsDirection x y).val).ofLp - x.ofLp)‖ = R := by
    rwa [he,← dist_eq_norm]
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg dist_nonneg] at hn
  rw [dlsCubePolar,div_eq_of_eq_mul (dlsCubeGauge_pos _).ne' hn.symm,he]

theorem dlsCubeGauge_lipschitz : LipschitzWith 1 (fun θ : S => H θ) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  exact (abs_norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.trans_le
    (dls_cube_ofLp_le a.val b.val))

theorem dlsCubePolar_lipschitz (x : X) (hR : 0 < R) :
    LipschitzWith ⟨M*R+M^2*R,by positivity⟩ (dlsCubePolar x R) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have ha := dlsCubeGauge_pos a
  have hb := dlsCubeGauge_pos b
  have he : |R/H a - R/H b| ≤ M^2*R * dist a b := by
    rw [div_sub_div _ _ ha.ne' hb.ne',mul_comm (H a) R,← mul_sub,abs_div,abs_mul,abs_of_pos hR,
      abs_of_pos (mul_pos ha hb),div_le_iff₀ (mul_pos ha hb)]
    have hh : |H b - H a| ≤ dist a b := by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm b a] using
        dlsCubeGauge_lipschitz.dist_le_mul b a
    refine (mul_le_mul_of_nonneg_left hh hR.le).trans ?_
    have hh' := one_le_mul_of_one_le_of_one_le (dlsCubeGauge_bound a) (dlsCubeGauge_bound b)
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ R * dist a b) hh').trans_eq (by ring)
  rw [dlsCubePolar,dlsCubePolar,dist_add_left]
  change _ ≤ (M*R+M^2*R) * dist a b
  rw [add_mul]
  refine (dist_triangle _ ((R/H a) • b.val) _).trans (add_le_add ?_ ?_)
  · rw [dist_smul₀,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (dlsCubeGauge_radius hR a).2 dist_nonneg
  · rwa [dist_eq_norm,← sub_smul,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs]

theorem dls_ae_cube_boundary (x : X) (hR : 0 < R) {P : X → Prop}
    (hp : ∀ᵐ θ : S ∂σ, P (dlsCubePolar x R θ)) :
    ∀ᵐ y ∂dlsBoundaryMeasure (dlsOpenCube x R), P y := by
  have ha : (μH[(d:ℝ)] : Measure S) {θ | ¬ P (dlsCubePolar x R θ)} = 0 :=
    ae_iff.mp ((dls_hausdorff_ac_toSphere d).ae_le hp)
  have h := (dlsCubePolar_lipschitz x hR).hausdorffMeasure_image_le (Nat.cast_nonneg d)
    {θ | ¬ P (dlsCubePolar x R θ)}
  rw [ha,mul_zero] at h
  change ∀ᵐ y ∂(μH[((d+1:ℕ):ℝ)-1]).restrict (frontier (dlsOpenCube x R : Set X)), P y
  rw [ae_iff,Measure.restrict_apply' isClosed_frontier.measurableSet,
    dlsOpenCube_frontier x hR,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp h)
  intro y hy
  have he := dlsCubePolar_direction hR hy.2
  exact ⟨_,show ¬ P (dlsCubePolar x R (dlsDirection x y)) by rw [he]; exact hy.1,he⟩

end LeanGeometry.QValued
