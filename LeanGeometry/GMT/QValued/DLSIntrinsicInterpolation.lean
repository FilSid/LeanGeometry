module

public import LeanGeometry.GMT.QValued.DLSIntrinsicThick

/-!
# DLS Lemma 4.12 by intrinsic interpolation

The metric interpolation and the scalar-test proof of Poincaré bypass
both the target embedding and the incorrect extension on noncubical
cells in the original proof. The same estimate holds for all thicknesses
strictly between zero and one.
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

private theorem thick_estimate {K P m H : ℝ} (hm : 0 ≤ m)
    (hk : 2*(1+6*m*P) ≤ K) (hk' : 4*m ≤ K) (he : 1/2 ≤ ε) (he' : ε ≤ 1)
    (hf : 0 ≤ F) (hg : 0 ≤ G) (hh : 0 ≤ H) :
    (1+6*m*P)*(F+G) + 4*m*H ≤ K * (ε*F + ε*G + ε⁻¹*H) := by
  rw [mul_add K _ (ε⁻¹*H),← mul_add ε,← mul_assoc K,← mul_assoc K]
  have hk₀ : 0 ≤ K := (by positivity : 0 ≤ 4*m).trans hk'
  have h₁ : 1+6*m*P ≤ K*ε := by
    linarith only [hk,mul_le_mul_of_nonneg_left he hk₀]
  have h₂ : 4*m ≤ K*ε⁻¹ := hk'.trans (le_mul_of_one_le_right hk₀
    ((one_le_inv₀ (by linarith : 0 < ε)).mpr he'))
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (add_nonneg hf hg))
    (mul_le_mul_of_nonneg_right h₂ hh)

private theorem thin_estimate {K m H A B : ℝ} (hm : 0 ≤ m) (hk : 4 ≤ K) (hk' : 4*m ≤ K)
    (ha : 1/4 ≤ a) (he : 0 < ε) (hf : 0 ≤ F) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (hA : A ≤ ε/a*F) (hB : B ≤ ε/a*G) :
    A+B + m*(1/ε)*H ≤ K * (ε*F + ε*G + ε⁻¹*H) := by
  rw [mul_add K _ (ε⁻¹*H),← mul_add ε,← mul_assoc K,← mul_assoc K,one_div]
  apply add_le_add
  · have h : ε/a ≤ K*ε := by
      rw [div_le_iff₀ (by linarith : 0<a)]
      have h₁ : 1 ≤ K*a := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right h₁ he.le]
    refine (add_le_add hA hB).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right h (add_nonneg hf hg)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hm,hk'] : m ≤ K) (inv_nonneg.mpr he.le)) hh

private theorem sphere_nonneg (hf : HasSphereDirichletEnergy 1 f F) : 0 ≤ F := by
  obtain ⟨_,b,_,rfl⟩ := hf
  simp only [one_pow,div_one,one_mul]
  exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The intrinsic version of Lemma 4.12 with actual Sobolev traces. -/
theorem dls_lemma_4_12_intrinsic (hd : 2 ≤ d+1) (Q n : ℕ) [NeZero Q] :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ (f g : S → Sym (Source n) Q) (F G : ℝ),
      HasSphereDirichletEnergy 1 f F → HasSphereDirichletEnergy 1 g G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsAnnulus (0:X) (1-ε) 1) h D ∧
        HasSobolevTrace (dlsAnnulus (0:X) (1-ε) 1) h (dlsAnnulusData (0:X) (1-ε) f g) ∧
        D ≤ C * (ε * F + ε * G + ε⁻¹ * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := by
  obtain ⟨P,hP,h⟩ := dls_intrinsic_angular_poincare Q n hd
  let K := max (max 4 (2*(1+6*M*P))) (4*M)
  have hk : 4 ≤ K := le_trans (le_max_left ..) (le_max_left ..)
  have hk' : 4*M ≤ K := le_max_right ..
  have hk'' : 2*(1+6*M*P) ≤ K := le_trans (le_max_right ..) (le_max_left ..)
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hk
  refine ⟨dlsIntrinsicEnergyCost Q * K,mul_pos (dlsIntrinsicEnergyCost_pos Q) hK,?_⟩
  intro ε he he' f g F G hf hg
  have ha := sub_pos.mpr he'
  have hR := sub_lt_self (1:ℝ) he
  have hM : 0 ≤ M := by positivity
  have hh : 0 ≤ ∫ θ : S, dist (f θ) (g θ)^2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have hf' := sphere_nonneg hf
  have hg' := sphere_nonneg hg
  have heq : 1-(1-ε) = ε := by ring
  rcases le_or_gt (1/4) (1-ε) with hthin|hthick
  · obtain ⟨A,hA,hA'⟩ := hf.shell hd ha hR le_rfl
    obtain ⟨B,hB,hB'⟩ := hg.shell hd ha hR le_rfl
    obtain ⟨D,hD,hd'⟩ := dlsShellPath_energy hd ha hR le_rfl hA hB
    rw [heq] at hA' hB' hd'
    refine ⟨_,D,hD,dlsShellPath_trace ha hR hf.1 hg.1 hD.1,hd'.trans ?_⟩
    rw [mul_assoc _ K]
    exact mul_le_mul_of_nonneg_left (thin_estimate hM hk hk' hthin he hf' hg' hh hA' hB')
      (dlsIntrinsicEnergyCost_pos Q).le
  have hs : 2*(1-ε) < 1/2 := by linarith
  obtain ⟨b,hb,hF⟩ := hf.2
  simp only [one_pow,div_one,one_mul] at hF
  obtain ⟨T,hT⟩ := h _ _ hb.1
  rw [← hF] at hT
  obtain ⟨D,hD,hd'⟩ := dls_intrinsic_thick hd ha hs hf hg hP hT
  refine ⟨_,D,hD,dlsDoubleShellPath_trace ha hs hf.1 hg.1 T hD.1,hd'.trans ?_⟩
  rw [mul_assoc _ K]
  exact mul_le_mul_of_nonneg_left
    (thick_estimate hM hk'' hk' (by linarith) he'.le hf' hg' hh)
    (dlsIntrinsicEnergyCost_pos Q).le

end LeanGeometry.QValued
