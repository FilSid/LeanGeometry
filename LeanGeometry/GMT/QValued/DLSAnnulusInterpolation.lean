module

public import LeanGeometry.GMT.QValued.DLSAnnulusTrace
import LeanGeometry.GMT.QValued.DLSAnnulusPoincare

/-!
# Simultaneous interpolation estimate for DLS Lemmas 2.15 and 4.12

The constant is independent of both radii. In particular the ratio of
the radii need not be bounded away from zero.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n N Q : ℕ} {a R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Y" => Source N
local notation "Z" => Sym (Source n) Q
variable {x : Source (d+1)} {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}

set_option maxHeartbeats 500000 in
private theorem absorb_center {m : ℕ} (hm : 2 ≤ m) (ha : 0 < a) (hR : a < R)
    {F G L M k P : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hM : M ≤ P * G) (C : ℝ) (hC : 32 * (m:ℝ)^3 * k^2 * (1 + P) ≤ C) :
    2 * (R-a) / R * (16 * (m:ℝ)^3 * k^2 *
      (a^(m-2) * F + R^(m-2) * (G + (R/(R-a))^2 * L + M))) ≤
      C * ((R-a)/R) * (a^(m-2) * F + R^(m-2) * G) + C/(R-a) * (R^(m-1) * L) := by
  have hr := ha.trans hR
  have hw := sub_pos.mpr hR
  let T := a^(m-2) * F + R^(m-2) * (G + (R/(R-a))^2 * L)
  have hT : 0 ≤ T := by unfold T; positivity
  have hle : a^(m-2) * F + R^(m-2) * (G + (R/(R-a))^2 * L + M) ≤ (1+P) * T := by
    have h₁ : 0 ≤ P * (a^(m-2) * F + R^(m-2) * ((R/(R-a))^2 * L)) := by positivity
    have h₂ := mul_le_mul_of_nonneg_left hM (show 0 ≤ R^(m-2) by positivity)
    unfold T
    linarith only [h₁,h₂]
  calc
    _ ≤ 2 * (R-a) / R * (16 * (m:ℝ)^3 * k^2 * ((1+P)*T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
    _ = 32 * (m:ℝ)^3 * k^2 * (1+P) * ((R-a)/R) * T := by ring
    _ ≤ C * ((R-a)/R) * T := by gcongr
    _ = _ := by
      rw [show R^(m-1) = R^(m-2)*R by rw [← pow_succ,show m-2+1=m-1 by omega]]
      unfold T
      field_simp
      ring

/-- Angular derivative formulation. The factor a^(m−2) is harmless even
for a vanishingly small inner radius and has the correct scaling. -/
theorem dls_annulus_interpolation (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (a R : ℝ), 0 < a → a < R →
      ∀ (f g : S → Sym (Source n) Q) (b c : Fin (d+1) → S → ℝ),
      MemSphereSobolev 2 f → MemSphereSobolev 2 g →
      IsSphereSobolevBound 2 f b → IsSphereSobolevBound 2 g c →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsAnnulus x a R) h D ∧
        HasSobolevTrace (dlsAnnulus x a R) h (dlsAnnulusData x a f g) ∧
        D ≤ C * ((R-a)/R) * (a^(d+1-2) * (∫ θ : S, ∑ j, b j θ ^ 2 ∂σ) +
          R^(d+1-2) * (∫ θ : S, ∑ j, c j θ ^ 2 ∂σ)) +
          C / (R-a) * (R^d * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := by
  obtain ⟨P,hP,hp⟩ := dls_angular_poincare Q n hd
  obtain ⟨N,K,ξ,ρ,hξ,hρ,hleft⟩ := dls_lipschitz_inverse Q n
  let C := 32 * ((d+1:ℕ):ℝ)^3 * (K:ℝ)^2 * (1+P) + 1
  refine ⟨C,by unfold C; positivity,fun x a R ha hR f g b c hf hg hb hc => ?_⟩
  obtain ⟨T,hT⟩ := hp g c hc
  obtain ⟨D,hD,he⟩ := dls_annulus_blend_energy hd ha hR hξ hρ hf hg hb hc x T
  refine ⟨_,D,hD,dls_annulus_blend_trace ha hR hξ hρ hleft hf hg T hD.1,he.trans ?_⟩
  rw [(dls_blend_cost_integral hf hg hb hc T a R).2]
  have hC : 32 * ((d+1:ℕ):ℝ)^3 * (K:ℝ)^2 * (1+P) ≤ C :=
    le_add_of_nonneg_right zero_le_one
  simpa only [Nat.add_sub_cancel] using absorb_center hd ha hR
    (F := ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ)
    (L := ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ)
    (integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    (integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    (integral_nonneg (fun _ => sq_nonneg _)) hP hT C hC

end LeanGeometry.QValued
