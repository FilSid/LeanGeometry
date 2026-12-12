module

public import LeanGeometry.GMT.QValued.DLSIntrinsicPath
public import LeanGeometry.GMT.QValued.DLSVariationMin
import LeanGeometry.GMT.QValued.DLSLipschitzTest
import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.LipschitzSobolev

/-!
# Intrinsic Sobolev interpolation with variable time

Estimate the lower envelope of cones based at pairs of test tuples.
The competitor at the diagonal pair (f,f) bounds the distance between
the two labels of an active cone in terms of dist(f,g). This removes
any dependence of the time derivative estimate on a fixed origin.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {p : ℝ≥0∞} {b c : Fin m → Source m → ℝ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
local notation "μΩ" => volume.restrict (Ω : Set X)

/-- The pointwise distance of two Sobolev maps admits the sum of their
coordinate bounds. -/
theorem IsSobolevBound.dist_scalar (hb : IsBounded (Ω : Set X)) (hp : 1 ≤ p)
    (hf : IsSobolevBound Ω p f b) (hg : IsSobolevBound Ω p g c) :
    DLSScalarBound Ω p (fun x => dist (f x) (g x)) (b+c) := by
  let : ProperSpace Z := matching_properSpace
  let : Nonempty Z := ⟨f 0⟩
  let A := denseSeq Z
  let v (i : ℕ) (x : X) := dist (f x) (A i) + dist (g x) (A i)
  have hv (i : ℕ) : DLSScalarBound Ω p (v i) (b+c) :=
    DLSScalarBound.add hp (hf.2 _) (hg.2 _)
  refine dls_scalarBound_of_inf hb hp (fun j => (hf.1 j).1.add (hg.1 j).1)
    hv (hv 0).1 (fun x => (neg_nonpos.mpr dist_nonneg).trans (add_nonneg dist_nonneg dist_nonneg))
    (fun _ => le_rfl) ?_
  intro x
  refine ⟨forall_mem_range.mpr (fun i => dist_triangle_right ..),?_⟩
  intro z hz
  have h : z ≤ dist (f x) (g x) + dist (g x) (g x) :=
    (denseRange_denseSeq _).induction_on (p:=fun T => z ≤ dist (f x) T + dist (g x) T) (g x)
      (isClosed_le continuous_const (by fun_prop)) (fun i => hz (mem_range_self i))
  simpa using h

/-- A constant for simultaneous movement of the endpoints and time. -/
@[expose] def dlsIntrinsicCost (Q : ℕ) : ℝ :=
  2 * dlsCenterCost Q * (2 * dlsCenterCost Q + 2) + (dlsCenterCost Q + 2)

theorem dlsIntrinsicCost_pos (Q : ℕ) : 0 < dlsIntrinsicCost Q := by
  unfold dlsIntrinsicCost
  positivity

variable [NeZero Q] {τ : Source m → ℝ} {L : ℝ≥0}
local notation "K" => (dlsCenterCost Q : ℝ)
local notation "C" => dlsIntrinsicCost Q

private theorem cone_bound (hb : IsBounded (Ω : Set X)) (hp : 1 ≤ p)
    (hf : IsSobolevBound Ω p f b) (hg : IsSobolevBound Ω p g c)
    (hτ : LipschitzWith L τ) (A B T : Z) :
    DLSScalarBound Ω p (fun x => dist (dlsIntrinsicPath (τ x) A B) T +
      (K+1) * (dist (f x) A + dist (g x) B))
      (fun j x => 2*K*L*dist A B + (K+1) * (b j x + c j x)) := by
  have hl : LipschitzWith (2 * dlsCenterCost Q * L * nndist A B)
      (fun x => dlsIntrinsicPath (τ x) A B) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_ofNat,coe_nndist]
    refine (dlsIntrinsicPath_time _ _ _ _).trans ?_
    have ht := hτ.dist_le_mul x y
    rw [Real.dist_eq] at ht
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ 2*K)) dist_nonneg).trans_eq (by ring)
  have h₁ : DLSScalarBound Ω p (fun x => dist (dlsIntrinsicPath (τ x) A B) T)
      (fun _ _ => 2*K*L*dist A B) := by
    have hh := (memMetricSobolev_of_lipschitz Ω Ω.isOpen hb hl.dist_le_mul p hp).2.2 T
    simp only [NNReal.coe_mul,NNReal.coe_ofNat,coe_nndist] at hh
    exact hh
  have h₂ : DLSScalarBound Ω p (fun x => dist (f x) A + dist (g x) B) (b+c) :=
    DLSScalarBound.add hp (hf.2 _) (hg.2 _)
  have h₃ := h₂.affine hp hb 0 (K+1)
  simp only [zero_add,abs_of_nonneg (by positivity : 0 ≤ K+1)] at h₃
  exact h₁.add hp h₃


private theorem fixed_bound {k t u v : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ u) (hc : 0 ≤ v)
    (hK : 0 ≤ k) :
    u + (k+1) * (u+v) ≤ (2*k*(2*k+2) + (k+2)) * (t + (u+v)) := by
  have h₁ : 0 ≤ 2*k*(2*k+2)*(u+v) := by positivity
  have h₂ : 0 ≤ (2*k*(2*k+2)+(k+2))*t := by positivity
  linarith only [h₁,h₂,hc]

private theorem moving_bound {k l d r u v : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : r ≤ (2*k+2)*d) :
    2*k*l*r + (k+1)*(u+v) ≤ (2*k*(2*k+2) + (k+2)) * (l*d + (u+v)) := by
  have h₁ : 0 ≤ 2*k*(2*k+2)*(u+v) := by positivity
  have h₂ : 0 ≤ (k+2)*(l*d) := by positivity
  linarith only [h₁,h₂,hu,hv,mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*k*l)]

private theorem active_cone (A B F G T : Z) (t : ℝ)
    (h : dist (dlsIntrinsicPath t A B) T + (K+1) * (dist F A + dist G B) ≤
      dist F T + (K+1) * dist F G) : dist A B ≤ (2*K+2) * dist F G := by
  have h₁ := dlsIntrinsicPath_space t F G A B
  have h₂ := dlsIntrinsicPath_space t F F F G
  rw [dlsIntrinsicPath_diagonal,dist_self,zero_add] at h₂
  have h₃ := dist_triangle4 F (dlsIntrinsicPath t F G) (dlsIntrinsicPath t A B) T
  have h₄ := dist_triangle4 A F G B
  rw [dist_comm A F] at h₄
  linarith only [h,h₁,h₂,h₃,h₄]

private theorem path_continuous (t : ℝ) :
    Continuous (fun U : Z × Z => dlsIntrinsicPath t U.1 U.2) := by
  suffices LipschitzWith (2 * dlsCenterCost Q)
      (fun U : Z × Z => dlsIntrinsicPath t U.1 U.2) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro U V
  refine (dlsIntrinsicPath_space t _ _ _ _).trans ?_
  rw [NNReal.coe_mul,NNReal.coe_ofNat,mul_comm (2:ℝ) K,mul_assoc,two_mul,Prod.dist_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left ..) (le_max_right ..))
    (NNReal.coe_nonneg _)

omit [NeZero Q] in
private theorem bound_mem (hb : IsBounded (Ω : Set X)) (hp : 1 ≤ p)
    (hf : IsSobolevBound Ω p f b) (hg : IsSobolevBound Ω p g c) (L : ℝ≥0) (j : Fin m) :
    MemLp (fun x => C * (L * dist (f x) (g x) + (b j x + c j x))) p μΩ :=
  (((hf.dist_scalar hb hp hg).1.const_mul _).add ((hf.1 j).1.add (hg.1 j).1)).const_mul _

set_option maxHeartbeats 500000 in
private theorem intrinsic_probe (hb : IsBounded (Ω : Set X)) (hp : 1 ≤ p)
    (hf : IsSobolevBound Ω p f b) (hg : IsSobolevBound Ω p g c)
    (hτ : LipschitzWith L τ) (T : Z) :
    DLSScalarBound Ω p (fun x => dist (dlsIntrinsicPath (τ x) (f x) (g x)) T)
      (fun j x => C * (L * dist (f x) (g x) + (b j x + c j x))) := by
  let : ProperSpace Z := matching_properSpace
  let : Nonempty Z := ⟨T⟩
  let A := denseSeq (Z × Z)
  let v (P : Z × Z) (x : X) := dist (dlsIntrinsicPath (τ x) P.1 P.2) T +
    (K+1) * (dist (f x) P.1 + dist (g x) P.2)
  let w (x : X) := dist (f x) T + (K+1) * dist (f x) (g x)
  have hw : DLSScalarBound Ω p w (fun j x => b j x + (K+1) * (b j x + c j x)) := by
    have h := (hf.dist_scalar hb hp hg).affine hp hb 0 (K+1)
    simp only [zero_add,abs_of_nonneg (by positivity : 0 ≤ K+1)] at h
    exact DLSScalarBound.add hp (hf.2 _) h
  let z (i : ℕ) (x : X) := min (v (A i) x) (w x)
  let u (x : X) := dist (dlsIntrinsicPath (τ x) (f x) (g x)) T
  have hle (x : X) (P : Z × Z) : u x ≤ v P x := by
    have h := dlsIntrinsicPath_space (τ x) (f x) (g x) P.1 P.2
    unfold u v
    linarith only [h,dist_triangle (dlsIntrinsicPath (τ x) (f x) (g x))
      (dlsIntrinsicPath (τ x) P.1 P.2) T,dist_nonneg (x:=f x) (y:=P.1),
      dist_nonneg (x:=g x) (y:=P.2)]
  have hle' (x : X) : u x ≤ w x := by
    simpa only [v,w,dlsIntrinsicPath_diagonal,dist_self,zero_add,dist_comm (g x) (f x)]
      using hle x (f x,f x)
  refine dls_scalarBound_of_inf hb hp (bound_mem hb hp hf hg L) (a:=z)
    ?_ hw.1 (fun x => (neg_nonpos.mpr dist_nonneg).trans (dist_nonneg.trans (hle' x)))
    (fun _ => min_le_right ..) ?_
  · intro i
    apply DLSScalarBound.min_of_active hb hp
      (cone_bound hb hp hf hg hτ (A i).1 (A i).2 T) hw
    · intro j
      filter_upwards [(hf.1 j).2,(hg.1 j).2] with x hx hy h
      exact moving_bound (NNReal.coe_nonneg _) L.coe_nonneg dist_nonneg hx hy
        (active_cone _ _ _ _ _ _ h)
    · intro j
      filter_upwards [(hf.1 j).2,(hg.1 j).2] with x hx hy _
      exact fixed_bound (mul_nonneg L.coe_nonneg dist_nonneg) hx hy (NNReal.coe_nonneg _)
  intro x
  refine ⟨forall_mem_range.mpr fun i => le_min (hle x (A i)) (hle' x),?_⟩
  intro y hy
  have h : y ≤ v (f x,g x) x :=
    (denseRange_denseSeq _).induction_on (p := fun P => y ≤ v P x) (f x,g x)
      (isClosed_le continuous_const (((path_continuous (Q:=Q) (n:=n) (τ x)).dist continuous_const).add
        (continuous_const.mul (by fun_prop))))
      (fun i => (hy (mem_range_self i)).trans (min_le_left _ _))
  simpa only [v,dist_self,add_zero,mul_zero] using h

/-- Intrinsic interpolation preserves the metric Sobolev class with an
explicit pointwise cost, including the sharp dependence on dist(f,g). -/
theorem IsSobolevBound.intrinsic_path (hb : IsBounded (Ω : Set X)) (hp : 1 ≤ p)
    (hf : IsSobolevBound Ω p f b) (hg : IsSobolevBound Ω p g c)
    (hτ : LipschitzWith L τ) :
    IsSobolevBound Ω p (fun x => dlsIntrinsicPath (τ x) (f x) (g x))
      (fun j x => C * (L * dist (f x) (g x) + (b j x + c j x))) := by
  refine ⟨fun j => ⟨bound_mem hb hp hf hg L j,?_⟩,intrinsic_probe hb hp hf hg hτ⟩
  filter_upwards [(hf.1 j).2,(hg.1 j).2] with x hx hy
  exact mul_nonneg (dlsIntrinsicCost_pos Q).le
    (add_nonneg (mul_nonneg L.coe_nonneg dist_nonneg) (add_nonneg hx hy))

end LeanGeometry.QValued
