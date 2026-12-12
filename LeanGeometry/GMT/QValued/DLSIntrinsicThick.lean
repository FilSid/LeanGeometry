module

public import LeanGeometry.GMT.QValued.DLSIntrinsicAngular
public import LeanGeometry.GMT.QValued.DLSIntrinsicCut
import LeanGeometry.GMT.QValued.DLSBlendIntegral

/-!
# Intrinsic filling on thick annuli

When the inner radius is very small, direct radial interpolation can
introduce a logarithm in dimension two. Instead both maps are deformed
to a common constant in layers with radius ratio two. A finite-net
Poincaré estimate controls the cost of this constant.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {d n Q : ℕ} {a R r ε F G D : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "𝒜" => dlsAnnulus (0:X) a R
local notation "μA" => volume.restrict (𝒜 : Set X)
local notation "M" => ((d+1:ℕ):ℝ)
local notation "E" => dlsIntrinsicEnergyCost Q
variable {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}

private theorem transfer (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g) (T : Z) :
    (∫ θ : S, dist T (g θ)^2 ∂σ) ≤
      2 * (∫ θ : S, dist (f θ) T^2 ∂σ) + 2 * ∫ θ : S, dist (f θ) (g θ)^2 ∂σ := by
  obtain ⟨_,hb⟩ := hf.2.2
  obtain ⟨_,hc⟩ := hg.2.2
  simp_rw [dist_comm T]
  have h₁ : Integrable (fun θ => dist (f θ) T ^ 2) σ := (hb.2 T).1.integrable_sq
  have h₂ : Integrable (fun θ => dist (f θ) (g θ) ^ 2) σ := (hf.memLp_dist hg).integrable_sq
  have h₃ : Integrable (fun θ => dist (g θ) T ^ 2) σ := (hc.2 T).1.integrable_sq
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h₁.const_mul 2) (h₂.const_mul 2)]
  refine integral_mono h₃ ((h₁.const_mul 2).add (h₂.const_mul 2)) (fun θ => ?_)
  have hd := dist_triangle (g θ) (f θ) T
  rw [dist_comm (g θ) (f θ)] at hd
  nlinarith [sq_nonneg (dist (f θ) T - dist (f θ) (g θ)),
    pow_le_pow_left₀ dist_nonneg hd 2]

private theorem combine {A B L N H P k J : ℝ} (hJ : 0 ≤ J) (hk : 0 ≤ k)
    (hG : 0 ≤ G) (hP : 0 ≤ P)
    (hA : A ≤ J * (F + k*2*L)) (hB : B ≤ J * (G + k*2*N))
    (hL : L ≤ P*F) (hN : N ≤ 2*L + 2*H) :
    A+B ≤ J * ((1 + 6*k*P) * (F+G) + 4*k*H) := by
  refine (add_le_add hA hB).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hJ
  linarith only [mul_le_mul_of_nonneg_left hN hk,mul_le_mul_of_nonneg_left hL hk,
    mul_nonneg (mul_nonneg hk hP) hG]

private theorem cost_layer {u v : S → Z} {b H : ℝ} (hd : 2 ≤ d+1) (hb : 0 < b)
    (h : 2*b ≤ 1) [NeZero Q]
    (hu : HasDirichletEnergy (dlsAnnulus (0:X) b (2*b)) (u ∘ dlsDirection 0) F)
    (hv : HasDirichletEnergy (dlsAnnulus (0:X) b (2*b)) (v ∘ dlsDirection 0) G)
    (hFG : F + G ≤ H) :
    ∃ D : ℝ, HasDirichletEnergy (dlsAnnulus (0:X) b (2*b)) (dlsShellPath b (2*b) u v) D ∧
      D ≤ E * (H + M * 2 * (∫ θ : S, dist (u θ) (v θ)^2 ∂σ)) := by
  obtain ⟨D,hD,h'⟩ := dlsShellPath_energy hd hb (by linarith) h hu hv
  rw [show 2*b/(2*b-b) = 2 by field_simp; ring] at h'
  exact ⟨D,hD,h'.trans (mul_le_mul_of_nonneg_left (add_le_add_left hFG _)
    (dlsIntrinsicEnergyCost_pos Q).le)⟩

/-- The constant intervening in the two transitions can be chosen from f
alone, independently of the inner radius. -/
theorem dls_intrinsic_thick [NeZero Q] (hd : 2 ≤ d+1) (ha : 0 < a) (h : 2*a < 1/2)
    (hf : HasSphereDirichletEnergy 1 f F) (hg : HasSphereDirichletEnergy 1 g G)
    {T : Z} {P : ℝ} (hP : 0 ≤ P) (hT : (∫ θ : S, dist (f θ) T^2 ∂σ) ≤ P*F) :
    ∃ D : ℝ, HasDirichletEnergy (dlsAnnulus (0:X) a 1) (dlsDoubleShellPath a f g T) D ∧
      D ≤ E * ((1 + 6*M*P) * (F+G) + 4*M*(∫ θ : S, dist (f θ) (g θ)^2 ∂σ)) := by
  have hi : a < 2*a := by linarith
  have h' : 2*a ≤ 1 := by linarith
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have he : 2*((1:ℝ)/2) = 1 := by norm_num
  have hc (a R : ℝ) : HasDirichletEnergy (dlsAnnulus (0:X) a R)
      ((fun _ : S => T) ∘ dlsDirection (0:X)) 0 :=
    dls_constant_energy (U:=dlsAnnulus (0:X) a R) (isBounded_ball.subset sdiff_subset) T
  obtain ⟨F',hF,hF'⟩ := hf.shell hd ha hi h'
  rw [two_mul,add_sub_cancel_right,div_self ha.ne',one_mul] at hF'
  obtain ⟨G',hG,hG'⟩ := hg.shell hd hhalf (show (1:ℝ)/2 < 2*(1/2) by norm_num) he.le
  norm_num at hG'
  obtain ⟨D₁,h₁,h₁'⟩ := cost_layer (u:=f) (v:=fun _ => T) hd ha h' hF (hc _ _)
    (show F'+0 ≤ F by simpa using hF')
  obtain ⟨D₂,h₂,h₂'⟩ := cost_layer (u:=fun _ => T) (v:=g) hd hhalf he.le (hc _ _) hG
    (show 0+G' ≤ G by simpa using hG')
  rw [he] at h₂
  refine ⟨_,dlsDoubleShellPath_energy hd ha h hf.1 hg.1 T h₁ h₂,?_⟩
  exact combine (dlsIntrinsicEnergyCost_pos Q).le (by positivity) (hG.nonneg.trans hG')
    hP h₁' h₂' hT (transfer hf.1 hg.1 T)

end LeanGeometry.QValued
