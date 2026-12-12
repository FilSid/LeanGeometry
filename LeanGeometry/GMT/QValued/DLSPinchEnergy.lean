module

public import LeanGeometry.GMT.QValued.DLSPinchBound
import LeanGeometry.GMT.QValued.DLSJoin

/-! # Energy cost of the localized annular competitor -/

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

@[expose] def dlsPinchCost (d : ℕ) (k : ℝ) : ℝ :=
  ((d+1:ℕ):ℝ) * (2 * ((1+k)*(2*(3+k)+2)*2)^2) + 8*(3+k+1)^2

private theorem shell_square (hε : ε ≤ 1/2) (y : X) (hy : y ∈ (Aε : Set X))
    (w z c : ℝ) : (w + c * ((dist y 0)⁻¹ * z)) ^ 2 ≤ 2*w^2 + 8*c^2*z^2 := by
  have h : 1-ε < dist y 0 := not_le.mp (mt mem_closedBall.mpr hy.2)
  have hi : (dist y 0)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith : 0 < dist y 0)).mpr
    (by linarith)
  have he : (c*((dist y 0)⁻¹*z))^2 ≤ 4*c^2*z^2 := by
    rw [mul_pow,mul_pow]
    have hsq : ((dist y 0)⁻¹)^2 ≤ 4 := (pow_le_pow_left₀ (by positivity) hi 2).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg z))
      (sq_nonneg c)).trans_eq (by ring)
  nlinarith only [he,sq_nonneg (w-c*((dist y 0)⁻¹*z))]

private theorem shell_angular_energy (hu : IsSphereSobolevBound 2 u b)
    (hε : ε ∈ Ioo (0:ℝ) 1) (hv : MemLp v 2 σ) {G : ℝ}
    (he : (∫ θ : S, ∑ j, b j θ ^ 2 ∂σ) = G)
    (ht : (∫ θ : S, v θ^2 ∂σ) ≤ ε^2 * G) :
    let W := fun θ : S => ∑ j, (2*(H₀/ε * v θ)^2 + 8*(3+k+1)^2*(b j θ)^2)
    Integrable W σ ∧ (∫ θ, W θ ∂σ) ≤ dlsPinchCost d k * G := by
  let L := ((d+1:ℕ):ℝ) * (2 * (H₀/ε)^2)
  let M := 8*(3+k+1)^2
  have heq (θ : S) : (∑ j, (2*(H₀/ε * v θ)^2 + 8*(3+k+1)^2*(b j θ)^2)) =
      L * v θ^2 + M * ∑ j, b j θ^2 := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum]
    unfold L M
    ring
  dsimp only
  simp_rw [heq]
  have hb := integrable_finsetSum Finset.univ fun j _ => (hu.1 j).1.integrable_sq
  have hi := hv.integrable_sq.const_mul L
  have hi' := hb.const_mul M
  refine ⟨hi.add hi',?_⟩
  rw [integral_add hi hi',integral_const_mul,integral_const_mul,he]
  have hL : 0 ≤ L := by unfold L; positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left ht hL) le_rfl).trans_eq ?_
  unfold L M dlsPinchCost
  have hε₀ := hε.1
  field_simp

theorem dls_pinch_energy (hd : 3 ≤ d+1) (hr : 0 < r) (hk : 0 ≤ k)
    (hε : ε ∈ Ioo (0:ℝ) 1) (hε' : ε ≤ 1/2)
    (hP : dist T (Sym.replicate Q P) ≤ k*r)
    (hF : LipschitzWith 1 F) (hfix : ∀ A, dist A T ≤ 2*r → F A = A)
    {G : ℝ} (hu : HasSphereDirichletEnergy 1 u G)
    (hv : MemLp v 2 σ) (hn : ∀ θ, 0 ≤ v θ)
    (hfar : ∀ θ, r < T₀ * dist (u θ) T → dist (u θ) T ≤ v θ)
    (ht : (∫ θ : S, v θ^2 ∂σ) ≤ ε^2 * G) :
    ∃ (w : X → Z) (D : ℝ), HasDirichletEnergy Aε w D ∧
      HasSobolevTrace Aε w (dlsAnnulusData 0 (1-ε) (F ∘ u) u) ∧
      D ≤ dlsPinchCost d k * ε * G := by
  obtain ⟨hu,b,hb,hG⟩ := hu
  simp only [one_pow,div_one,one_mul] at hG
  have hc := dlsPinchShell_bound hd hr hk hε hP hF hfix hb.1 hv hn hfar
  have hm := hc.memMetric one_le_two
  obtain ⟨D,hD,_⟩ := hm.existsUnique_dirichletEnergy (Aε).isOpen
    (isBounded_ball.subset sdiff_subset)
  refine ⟨_,D,hD,dlsPinchShell_trace hr hk hε hP hF hfix hu hm,
    (hD.le_bound_integral hc).trans ?_⟩
  obtain ⟨hi,he⟩ := shell_angular_energy (k:=k) hb.1 hε hv hG.symm ht
  obtain ⟨hi',he'⟩ := dls_shell_density_le hε hi (fun _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (by positivity) (by positivity))
  refine le_trans ?_ (he'.trans ((mul_le_mul_of_nonneg_left he hε.1.le).trans_eq (by ring)))
  apply integral_mono_ae (integrable_finsetSum _ fun j _ => (hc.1 j).1.integrable_sq) hi'
  filter_upwards [ae_restrict_mem (Aε).isOpen.measurableSet] with y hy
  exact Finset.sum_le_sum fun j _ => shell_square hε' y hy _ _ _

end LeanGeometry.QValued
