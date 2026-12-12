module

public import LeanGeometry.GMT.QValued.DLSCubeMix
public import LeanGeometry.GMT.QValued.DLSCubeWeights

/-! # A dimension-independent extension from a Euclidean cube boundary

Use a nearest face for the labels only. For each label, average the local
centers supplied by every face with positive weight. Nearby points may
use unrelated nearest faces. The stability estimate for the local centers
controls this change of labels.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

set_option maxHeartbeats 800000 in
theorem dls_cube_blend (Q : ℕ) [NeZero Q] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m n : ℕ} [NeZero m] (a : Source m) {R : ℝ} (_ : 0 < R)
      (f : Source m → Sym (Source n) Q) (K : ℝ≥0) (_ : 0 < K),
      LipschitzOnWith K f (frontier (dlsClosedCube a R)) →
      ∃ g : Source m → Sym (Source n) Q,
        (∀ x ∈ dlsClosedCube a R, 0 < dlsCubeDepth a R x →
          ∀ y ∈ frontier (dlsClosedCube a R), dist (g x) (f y) ≤ C * K * dist x y) ∧
        ∀ x ∈ dlsClosedCube a R, 0 < dlsCubeDepth a R x →
          ∀ y ∈ dlsClosedCube a R, 0 < dlsCubeDepth a R y →
            dist (g x) (g y) ≤ C * K * dist x y := by
  classical
  let L := dlsGapBound Q
  let H := Q*L+2
  let B := 2*H*(2+L)
  let C := max B (dlsMixCost Q)
  have hL : 0 < L := dlsGapBound_pos Q
  have hH : 1 ≤ H := by unfold H; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) hL.le]
  have hB : H ≤ B := by unfold B; nlinarith
  have hC : B ≤ C := le_max_left ..
  refine ⟨C,hH.trans (hB.trans hC),?_⟩
  intro m n _ a R hR f K hK hf
  let U := dlsClosedCube a R
  let δ := dlsCubeDepth a R
  let F := dlsCubeFace a R
  let w := dlsCubeWeight a R
  let r (x : Source m) := (K:ℝ)*δ x
  let T := fun x i => f (F i x)
  have hK' : 0 < (K:ℝ) := hK
  have hp (x : Source m) : ∃ p, p ∈ frontier U ∧ dist x p = δ x :=
    isClosed_frontier.exists_infDist_eq_dist ⟨_,dlsCubeFace_mem hR
      (show a ∈ dlsClosedCube a R from fun i => by simp [hR.le]) (0,true)⟩ x |>.imp
        (fun _ h => ⟨h.1,h.2.symm⟩)
  choose p hp hp' using hp
  let A := fun x => f (p x)
  let g := fun x => dlsMix (T x) (w x) (r x) (A x)
  have hT (x : Source m) (hx : x ∈ U) (i : Fin m × Bool) (hi : 0 < w x i) :
      dist (A x) (T x i) ≤ 4*r x := by
    refine (hf.dist_le_mul _ (hp x) _ (dlsCubeFace_mem hR hx i)).trans ?_
    have he := dist_triangle (p x) x (F i x)
    rw [dist_comm (p x) x,hp',dist_comm x (F i x)] at he
    have hu : dist (F i x) x < 2*δ x := dlsCubeWeight_support hR hx hi
    unfold r
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x:=F i x) (y:=x)]) hK'.le
  have hn (x : Source m) (hx : x ∈ U) (hd : 0 < δ x) (y : Source m) (hy : y ∈ frontier U) :
      dist (g x) (f y) ≤ H * K * dist x y := by
    have hδ : δ x ≤ dist x y := infDist_le_dist_of_mem hy
    have hc := dlsMix_near (mul_pos hK' hd) (dlsCubeWeight_nonneg a R x)
      (dlsCubeWeight_sum hR hx hd) (hT x hx)
    have he := dist_triangle (p x) x y
    rw [dist_comm (p x) x,hp'] at he
    refine (dist_triangle _ (A x) _).trans ((add_le_add hc (hf.dist_le_mul _ (hp x) _ hy)).trans ?_)
    change Q*(L*((K:ℝ)*δ x)) + K * dist (p x) y ≤ H * K * dist x y
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ (Q:ℝ)*L*K by positivity),
      mul_le_mul_of_nonneg_left (show dist (p x) y ≤ 2*dist x y by linarith) hK'.le]
  refine ⟨g,fun x hx hd y hy => (hn x hx hd y hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB.trans hC) hK'.le) dist_nonneg),?_⟩
  intro x hx hdx y hy hdy
  let D := (K:ℝ)*dist x y
  have hD : 0 ≤ D := by unfold D; positivity
  have hr : 0 < r x := mul_pos hK' hdx
  have hs : 0 < r y := mul_pos hK' hdy
  have hrs : |r x - r y| ≤ D := by
    unfold r D
    rw [← mul_sub,abs_mul,abs_of_pos hK']
    exact mul_le_mul_of_nonneg_left (by
      simpa only [δ,Real.dist_eq,NNReal.coe_one,one_mul] using
        (dlsCubeDepth_lipschitz a R).dist_le_mul x y) hK'.le
  by_cases hsmall : (1+L)*D ≤ r x
  · have hDx : D ≤ r x := by nlinarith
    have hAx : dist (A x) (A y) ≤ 8*r x := by
      have h := dist_triangle4 (p x) x y (p y)
      rw [dist_comm (p x) x,hp',hp'] at h
      refine (hf.dist_le_mul _ (hp x) _ (hp y)).trans ?_
      have he := mul_le_mul_of_nonneg_left h hK'.le
      rw [mul_add,mul_add] at he
      change _ ≤ r x + D + r y at he
      linarith [(abs_le.mp hrs).1]
    have hT' (i : Fin m × Bool) : dist (T x i) (T y i) ≤ D := by
      refine (hf.dist_le_mul _ (dlsCubeFace_mem hR hx i) _ (dlsCubeFace_mem hR hy i)).trans ?_
      exact mul_le_mul_of_nonneg_left (by
        simpa only [NNReal.coe_one,one_mul] using (dlsCubeFace_lipschitz a R i).dist_le_mul x y) hK'.le
    have hv : r x * (∑ i, |w x i - w y i|) ≤ 12*D := by
      unfold r D
      rw [mul_assoc,mul_left_comm (12:ℝ)]
      exact mul_le_mul_of_nonneg_left (dlsCubeWeight_variation hR hx hy hdx hdy) hK'.le
    rw [mul_assoc]
    exact (dlsMix_close hr hs hDx hrs (show L*D ≤ r x by linarith) hAx
      (dlsCubeWeight_nonneg a R x) (dlsCubeWeight_sum hR hx hdx)
      (dlsCubeWeight_nonneg a R y) (dlsCubeWeight_sum hR hy hdy)
      (hT x hx) (hT y hy) hT' hv).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hD)
  have hbig := (lt_of_not_ge hsmall).le
  have he := dist_triangle y x (p x)
  rw [hp',dist_comm y x] at he
  refine (dist_triangle _ (f (p x)) _).trans ((add_le_add (hn x hx hdx _ (hp x))
    ((dist_comm ..).le.trans (hn y hy hdy _ (hp x)))).trans ?_)
  rw [hp',mul_assoc,mul_assoc,mul_assoc]
  have hu := mul_le_mul_of_nonneg_left he hK'.le
  rw [mul_add] at hu
  change H * r x + H * ((K:ℝ) * dist y (p x)) ≤ C * D
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC hD)
  change _ ≤ D + r x at hu
  have hH' : 0 ≤ H := by linarith
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hu hH', mul_le_mul_of_nonneg_left hbig hH',
    mul_nonneg hH' hD]

end LeanGeometry.QValued
