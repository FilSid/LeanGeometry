module

public import LeanGeometry.GMT.QValued.DLSAnnulusInterpolation

/-!
# DLS Lemmas 2.15 and 4.12

Two versions of interpolation with actual Sobolev traces. The first
uses physical boundary energies on the two distinct spheres. The second
expresses both boundary energies on the unit sphere.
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

private theorem inner_scaling {d : ℕ} (hd : 2 ≤ d+1) {a R : ℝ}
    (ha : 0 < a) (hr : a ≤ R) :
    a^(d+1-2) ≤ R * (a^d / a^2) := by
  have he : a^d = a^(d+1-2)*a := by rw [← pow_succ,show d+1-2+1=d by omega]
  calc
    _ = a * (a^d / a^2) := by rw [he]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)

set_option maxHeartbeats 450000 in
/-- DLS Lemma 2.15. For arbitrary concentric spheres of positive radii the
interpolation cost is bounded by the thickness times the two actual
energies, plus the outer-surface discrepancy divided by the thickness. -/
theorem dls_lemma_2_15 (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (R ε : ℝ), 0 < R → 0 < ε → ε < 1 →
      ∀ (f g : S → Sym (Source n) Q) (F G : ℝ),
      HasSphereDirichletEnergy (R*(1-ε)) f F → HasSphereDirichletEnergy R g G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsAnnulus x (R*(1-ε)) R) h D ∧
        HasSobolevTrace (dlsAnnulus x (R*(1-ε)) R) h (dlsAnnulusData x (R*(1-ε)) f g) ∧
        D ≤ C * ε * R * (F + G) +
          C / (ε*R) * (R^d * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := by
  obtain ⟨C,hC,h⟩ := dls_annulus_interpolation hd Q n
  refine ⟨C,hC,fun x R ε hR hε hε' f g F G hf hg => ?_⟩
  let a := R * (1-ε)
  have ha : 0 < a := mul_pos hR (sub_pos.mpr hε')
  have hR' : a < R := mul_lt_of_lt_one_right hR (sub_lt_self _ hε)
  obtain ⟨hf,b,hb,rfl⟩ := hf
  obtain ⟨hg,c,hc,rfl⟩ := hg
  obtain ⟨v,D,hv,ht,he⟩ := h x a R ha hR' f g b c hf hg hb.1 hc.1
  refine ⟨v,D,hv,ht,he.trans ?_⟩
  rw [show R-a=ε*R by unfold a; ring,mul_div_cancel_right₀ _ hR.ne']
  apply add_le_add_left
  let B := ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ
  let L := ∫ θ : S, ∑ j, c j θ ^ 2 ∂σ
  have hB : 0 ≤ B := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : 0 ≤ L := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [Nat.add_sub_cancel]
  calc
    _ ≤ C * ε * (R * (a^d/a^2) * B + R * (R^d/R^2) * L) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (inner_scaling hd ha hR'.le) hB)
        (mul_le_mul_of_nonneg_right (inner_scaling hd hR le_rfl) hL)) (by positivity)
    _ = _ := by unfold B L a; ring

/-- DLS Lemma 4.12, including the full range 0 < ε < 1. -/
theorem dls_lemma_4_12 (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ (f g : S → Sym (Source n) Q) (F G : ℝ),
      HasSphereDirichletEnergy 1 f F → HasSphereDirichletEnergy 1 g G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsAnnulus (0:X) (1-ε) 1) h D ∧
        HasSobolevTrace (dlsAnnulus (0:X) (1-ε) 1) h (dlsAnnulusData (0:X) (1-ε) f g) ∧
        D ≤ C * (ε * F + ε * G + ε⁻¹ * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := by
  obtain ⟨C,hC,h⟩ := dls_annulus_interpolation hd Q n
  refine ⟨C,hC,fun ε hε hε' f g F G hf hg => ?_⟩
  obtain ⟨hf,b,hb,rfl⟩ := hf
  obtain ⟨hg,c,hc,rfl⟩ := hg
  have ha := sub_pos.mpr hε'
  have hR := sub_lt_self (1:ℝ) hε
  obtain ⟨v,D,hv,ht,he⟩ := h 0 (1-ε) 1 ha hR f g b c hf hg hb.1 hc.1
  refine ⟨v,D,hv,ht,he.trans ?_⟩
  simp only [one_pow,one_mul,div_one,sub_sub_cancel]
  have hi : 0 ≤ ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_of_le_one_left hi (pow_le_one₀ ha.le hR.le)) _)
    (by positivity : 0 ≤ C*ε)) _).trans_eq ?_
  ring

end LeanGeometry.QValued
