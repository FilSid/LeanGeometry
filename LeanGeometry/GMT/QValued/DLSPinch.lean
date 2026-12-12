module

public import LeanGeometry.GMT.QValued.DLSVariationMap
import LeanGeometry.GMT.QValued.DLSBoundedExtension

/-! # A homotopy supported away from a configuration

For a short map F which fixes a ball of radius 2r around T, contract F(A)
towards a multiple point P and then expand out to A. The contraction stops
early near T, where F is the identity. The spatial cost vanishes on the
ball of radius r, and the target Lipschitz constant depends only on the
ratio of the distance from T to Q copies of P and r.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {n Q : ℕ} {s t r k : ℝ} {P : Source n}
  {T A W : Sym (Source n) Q} {F : Sym (Source n) Q → Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym (Source n) Q

/-- Contraction about a multiplicity-Q point. -/
@[expose] def dlsContract (P : Y) (s : ℝ) (A : Z) : Z :=
  A.map fun v => P + s • (v-P)

theorem dlsContract_one (P : Y) (A : Z) : dlsContract P 1 A = A := by
  simp [dlsContract]

theorem dlsContract_zero (P : Y) (A : Z) : dlsContract P 0 A = Sym.replicate Q P := by
  apply Subtype.ext
  change Multiset.map (fun v => P + (0:ℝ) • (v-P)) A.val = _
  simp only [zero_smul,add_zero,Sym.val_replicate]
  exact (Multiset.map_const A.val P).trans (by rw [A.property])

theorem dlsContract_short (P : Y) (hs : s ∈ Icc (0:ℝ) 1) :
    LipschitzWith 1 (dlsContract (Q:=Q) P s) := by
  apply dls_lipschitz_sym_map
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hs.1,dist_sub_right,NNReal.coe_one]
  exact mul_le_mul_of_nonneg_right hs.2 dist_nonneg

theorem dlsContract_speed (P : Y) (A : Z) (s t : ℝ) :
    dist (dlsContract P s A) (dlsContract P t A) ≤ |s-t| * dist A (Sym.replicate Q P) := by
  let a := WithLp.toLp 2 (sheets A)
  have he : forgetLabels a = A := Subtype.ext (ofFn_sheets A)
  have hdist : dist A (Sym.replicate Q P) =
      Real.sqrt (∑ i, dist (sheets A i) P ^ 2) := by
    change matchingDist _ _ = _
    rw [← he,matchingDist_forgetLabels_replicate,he,PiLp.dist_eq_of_L2]
  let f (r : ℝ) (i : Fin Q) := P + r • (sheets A i - P)
  have hf (r : ℝ) : (List.ofFn (f r) : Multiset Y) = (dlsContract P r A).val := by
    change _ = Multiset.map (fun v => P + r • (v-P)) A.val
    rw [← ofFn_sheets A,Multiset.map_coe,List.map_ofFn]
    rfl
  refine (matchingDist_le_pairingCost _ _ (hf s) (hf t)).trans_eq ?_
  rw [pairingCost_eq,hdist,← Real.sqrt_sq (abs_nonneg (s-t)),← Real.sqrt_mul (sq_nonneg _),
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,dist_eq_norm,mul_pow]

/-- Scale equals one near the center or at the ends of the homotopy. -/
@[expose] def dlsPinchScale (r u t : ℝ) : ℝ := min (max |t| (2-u/r)) 1

theorem dlsPinchScale_mem (r u t : ℝ) : dlsPinchScale r u t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min ((abs_nonneg t).trans (le_max_left ..)) zero_le_one,min_le_right ..⟩

theorem dlsPinchScale_parameter (r u s t : ℝ) :
    |dlsPinchScale r u s - dlsPinchScale r u t| ≤ |s-t| := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le ((abs_max_sub_max_le_abs ..).trans (abs_abs_sub_abs_le ..))
    (by rw [sub_self,abs_zero]; positivity)

theorem dlsPinchScale_radial (hr : 0 < r) (u v t : ℝ) :
    |dlsPinchScale r u t - dlsPinchScale r v t| ≤ |u-v|/r := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  apply max_le _ (by rw [sub_self,abs_zero]; positivity)
  apply (abs_max_sub_max_le_max ..).trans
  apply max_le (by rw [sub_self,abs_zero]; positivity)
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hr,abs_sub_comm]

theorem dlsPinchScale_near (hr : 0 < r) {u : ℝ} (hu : u ≤ r) (t : ℝ) :
    dlsPinchScale r u t = 1 :=
  min_eq_right (le_max_of_le_right (by linarith [(div_le_one hr).mpr hu]))

theorem dlsPinchScale_far (hr : 0 < r) {u : ℝ} (hu : 2*r ≤ u) (t : ℝ) :
    dlsPinchScale r u t = min |t| 1 := by
  unfold dlsPinchScale
  rw [max_eq_left ((sub_nonpos.mpr ((le_div_iff₀ hr).mpr hu)).trans (abs_nonneg _))]

end LeanGeometry.QValued
