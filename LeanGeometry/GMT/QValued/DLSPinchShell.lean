module

public import LeanGeometry.GMT.QValued.DLSPinchLipschitz
public import LeanGeometry.GMT.QValued.DLSAnnulusTrace
import LeanGeometry.GMT.QValued.DLSComplexFilling

/-! # A localized annular homotopy and its actual boundary traces -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n Q : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "B" => (Opens.mk (ball (0:X) 1) isOpen_ball)
variable {P : Source n} {T : Sym (Source n) Q}
  {F : Sym (Source n) Q → Sym (Source n) Q} {r k ε : ℝ}
  {u : (sphere (0:Source (d+1)) 1 : Type) → Sym (Source n) Q}
local notation "Aε" => dlsAnnulus (0:X) (1-ε) 1

@[expose] def dlsPinchTime (ε : ℝ) (y : X) := 2 / ε * (dist y 0 - 1) + 1

@[expose] def dlsPinchShell (T : Z) (P : Source n) (F : Z → Z) (r ε : ℝ)
    (u : S → Z) (y : X) : Z :=
  dlsPinch T P F r (dlsPinchTime ε y) (u (dlsDirection 0 y))

private theorem time_bound (hε : 0 < ε) (y z : X) :
    |dlsPinchTime ε y - dlsPinchTime ε z| ≤ 2/ε * dist y z := by
  unfold dlsPinchTime
  rw [add_sub_add_right_eq_sub,← mul_sub,sub_sub_sub_cancel_right,
    abs_mul,abs_of_pos (by positivity : 0 < 2/ε)]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Real.dist_eq] using dist_dist_dist_le_left y z 0) (by positivity)

@[expose] def dlsPinchRate (r k ε : ℝ) (T A : Z) : ℝ≥0 :=
  Real.toNNReal ((if dist A T ≤ r then 0 else (1+k)*dist A T) * (2/ε))

theorem dlsPinch_spatial (hr : 0 < r) (hk : 0 ≤ k) (hε : 0 < ε)
    (hP : dist T (Sym.replicate Q P) ≤ k*r)
    (hF : LipschitzWith 1 F) (hfix : ∀ A, dist A T ≤ 2*r → F A = A)
    (A : Z) :
    LipschitzWith (dlsPinchRate r k ε T A)
      (fun y : X => dlsPinch T P F r (dlsPinchTime ε y) A) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hn : 0 ≤ if dist A T ≤ r then 0 else (1+k)*dist A T := by split <;> positivity
  rw [dlsPinchRate,Real.coe_toNNReal _ (by positivity),mul_assoc]
  exact (dlsPinch_speed hr hk hP hF hfix A _ _).trans
    (mul_le_mul_of_nonneg_left (time_bound hε y z) hn)

theorem dlsPinchShell_trace (hr : 0 < r) (hk : 0 ≤ k) (hε : ε ∈ Ioo (0:ℝ) 1)
    (hP : dist T (Sym.replicate Q P) ≤ k*r)
    (hF : LipschitzWith 1 F) (hfix : ∀ A, dist A T ≤ 2*r → F A = A)
    (hu : MemSphereSobolev 2 u)
    (hv : MemMetricSobolev Aε 2 (dlsPinchShell T P F r ε u)) :
    HasSobolevTrace Aε (dlsPinchShell T P F r ε u) (dlsAnnulusData 0 (1-ε) (F ∘ u) u) := by
  have ha := sub_pos.mpr hε.2
  have ha' := sub_lt_self (1:ℝ) hε.1
  apply dls_annulus_trace_of_density ha ha' hv
  intro t ht ht'
  have h : IsDLSShell (0:X) (1-ε) 1 Aε := IsDLSShell.annulus _ ha.le ha'
  filter_upwards [h.radial_density ht ht' hu] with θ hθ
  let l := dlsInteriorDensity Aε (0 + t • θ.val)
  let W (y : X) := dlsPinch T P F r (dlsPinchTime ε y)
  let z := (0:X) + t • θ.val
  have hz : dlsAnnulusData (0:X) (1-ε) (F ∘ u) u z = W z (u θ) := by
    have hdist : dist z 0 = t := dls_dist_polar _ ht.le _
    have hdir : dlsDirection 0 z = θ := dls_direction_polar _ ht _
    unfold dlsAnnulusData W dlsPinchTime
    rw [hdist,hdir]
    rcases ht' with he|he
    · rw [he,ite_eq_left rfl,show 2/ε*(1-ε-1)+1 = -1 by field_simp [hε.1.ne']; ring,
        dlsPinch_left]
      rfl
    · rw [he,ite_eq_right ha'.ne',sub_self,mul_zero,zero_add,dlsPinch_right]
      rfl
  change Tendsto _ l (𝓝 (dlsAnnulusData (0:X) (1-ε) (F ∘ u) u z))
  rw [hz]
  have h₁ : Tendsto (fun y => W y (u θ)) l (𝓝 (W z (u θ))) :=
    (dlsPinch_spatial (d:=d) hr hk hε.1 hP hF hfix (u θ)).continuous.continuousAt.tendsto.mono_left
      (dlsInteriorDensity_le_nhds Aε z)
  rw [tendsto_iff_dist_tendsto_zero] at h₁ hθ ⊢
  have hl := (hθ.const_mul (3+k)).add h₁
  rw [mul_zero,add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => dist_nonneg) ?_
  intro y
  exact (dist_triangle _ (W y (u θ)) _).trans
    (add_le_add ((dlsPinch_lip hr hk hP hF (hfix T (by rw [dist_self]; positivity))
      (dlsPinchTime ε y)).dist_le_mul _ _) le_rfl)

end LeanGeometry.QValued
