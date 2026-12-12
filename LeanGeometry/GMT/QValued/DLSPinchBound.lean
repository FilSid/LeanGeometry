module

public import LeanGeometry.GMT.QValued.DLSPinchShell
public import LeanGeometry.GMT.QValued.DLSVariationMin
import LeanGeometry.GMT.QValued.DLSJoin

/-! # Localizing the spatial derivative of the annular homotopy -/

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
variable {v : (sphere (0:Source (d+1)) 1 : Type) → ℝ}
    {b : Fin (d+1) → (sphere (0:Source (d+1)) 1 : Type) → ℝ}
local notation "T₀" => (2 * (3+k) + 2)
local notation "H₀" => ((1+k)*T₀*2)

theorem dlsPinchShell_bound (hd : 3 ≤ d+1) (hr : 0 < r) (hk : 0 ≤ k)
    (hε : ε ∈ Ioo (0:ℝ) 1) (hP : dist T (Sym.replicate Q P) ≤ k*r)
    (hF : LipschitzWith 1 F) (hfix : ∀ A, dist A T ≤ 2*r → F A = A)
    (hb : IsSphereSobolevBound 2 u b)
    (hv : MemLp v 2 σ) (hn : ∀ θ, 0 ≤ v θ)
    (hfar : ∀ θ, r < T₀ * dist (u θ) T → dist (u θ) T ≤ v θ) :
    IsSobolevBound Aε 2 (dlsPinchShell T P F r ε u)
      (fun j y => H₀/ε * v (dlsDirection 0 y) +
        (3+k+1)*((dist y 0)⁻¹ * b j (dlsDirection 0 y))) := by
  have h : IsDLSShell (0:X) (1-ε) 1 Aε :=
    IsDLSShell.annulus _ (sub_pos.mpr hε.2).le (sub_lt_self _ hε.1)
  have hg := hb.radial (by omega) h (Or.inl hd)
  have hT := hfix T (by rw [dist_self]; positivity)
  have hK (y : X) := dlsPinch_lip hr hk hP hF hT (dlsPinchTime ε y)
  have hC := dlsPinch_spatial (d:=d) hr hk hε.1 hP hF hfix
  refine hg.moving (Ω:=Aε) (R := fun y => dlsPinch T P F r (dlsPinchTime ε y))
    (isBounded_ball.subset sdiff_subset) one_le_two hK T hC
    ((h.memLp_lift hv).const_mul (H₀/ε)) ?_
  intro y A hA
  let θ := dlsDirection 0 y
  change dist A T ≤ T₀ * dist (u θ) T at hA
  have hε₀ := hε.1
  change (dlsPinchRate r k ε T A : ℝ) ≤ H₀/ε * v θ
  unfold dlsPinchRate
  split
  next hnear =>
    have := hn θ
    rw [zero_mul,Real.toNNReal_zero,NNReal.coe_zero]
    positivity
  next hnear =>
    have hle := hA.trans (mul_le_mul_of_nonneg_left
      (hfar θ ((lt_of_not_ge hnear).trans_le hA)) (by positivity))
    rw [Real.coe_toNNReal _ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity :
      0 ≤ 1+k)) (by positivity : 0 ≤ 2/ε)).trans_eq (by ring)

/-- The volume factor for a homogeneous density is at most the thickness. -/
theorem dls_shell_density_le (hε : ε ∈ Ioo (0:ℝ) 1)
    {w : S → ℝ} (hw : Integrable w σ) (hn : ∀ θ, 0 ≤ w θ) :
    IntegrableOn (fun y => w (dlsDirection 0 y)) (Aε : Set X) ∧
    (∫ y in (Aε : Set X), w (dlsDirection 0 y)) ≤ ε * ∫ θ : S, w θ ∂σ := by
  have ha := sub_pos.mpr hε.2
  have ha' := sub_lt_self (1:ℝ) hε.1
  have h : IsDLSShell (0:X) (1-ε) 1 Aε := IsDLSShell.annulus _ ha.le ha'
  have hi : IntegrableOn (fun y => w (dlsDirection 0 y)) (Aε : Set X) := by
    simpa only [one_mul] using h.integrable_product (w := fun _ => 1)
      ((show Continuous (fun t : ℝ => t^((d+1)-1)*1) by fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) hw
  refine ⟨hi,?_⟩
  rw [h.integral_spheres hi]
  have he : (∫ t in Ioo (1-ε) 1, t^d * ∫ θ : S, w θ ∂σ) ≤ ε * ∫ θ : S, w θ ∂σ := by
    rw [integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg hn)
    have hc : IntegrableOn (fun t : ℝ => t^d) (Icc (1-ε) 1) :=
      (show Continuous (fun t : ℝ => t^d) by fun_prop).integrableOn_Icc
    have hle := setIntegral_mono_on (μ:=volume) (g:=fun _ => (1:ℝ))
      (hc.mono_set Ioo_subset_Icc_self) (integrableOn_const measure_Ioo_lt_top.ne)
      measurableSet_Ioo (fun t ht => pow_le_one₀ (ha.trans ht.1).le ht.2.le)
    simpa [setIntegral_const,Real.volume_real_Ioo,hε.1.le] using hle
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioo ?_)) he
  intro t ht
  simp only [dls_direction_polar _ (ha.trans ht.1),Nat.add_sub_cancel]

end LeanGeometry.QValued
