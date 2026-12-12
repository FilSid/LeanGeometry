module

public import LeanGeometry.GMT.QValued.DLSFillingScale
import LeanGeometry.GMT.QValued.DLSAnnulusPaste
import LeanGeometry.GMT.QValued.DLSInterpolation

/-! # The induction step in the high-dimensional comparison

Choose the annulus thickness ε before splitting, and require squared L²
error at most ε² times the given energy. The annulus then costs at most
3Lε times that energy, strictly less than the available gap.
-/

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

private theorem annulus_cost {D L F G E ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hF : F ≤ G) (hE : E ≤ ε^2*G)
    (hD : D ≤ L * (ε*F + ε*G + ε⁻¹*E)) :
    D ≤ 3*L*ε*G := by
  have he : ε⁻¹ * E ≤ ε * G := (inv_mul_le_iff₀ hε).mpr (by
    rw [← mul_assoc,← sq]
    exact hE)
  calc
    _ ≤ _ := hD
    _ ≤ L * (ε*G + ε*G + ε*G) := by gcongr
    _ = _ := by ring

theorem dls_angular_step (hd : 3 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n]
    {C : ℝ} (hC : 0 < C) (hgap : C < 1 / (((d+1:ℕ):ℝ)-2))
    (ih : ∀ k, 0 < k → k < Q → DLSFillingBound d n k C) :
    ∃ M A : ℝ, 0 ≤ M ∧ 0 < A ∧ A < 1 / (((d+1:ℕ):ℝ)-2) ∧
      ∀ (u : S → Sym (Source n) Q) (G : ℝ), HasSphereDirichletEnergy 1 u G →
      (∃ P, (∫ θ : S, matchingDist (u θ) (Sym.replicate Q P)^2 ∂σ) ≤ M*G) ∨
      ∃ (h : X → Sym (Source n) Q) (D : ℝ), HasDirichletEnergy (ball 0 1) h D ∧
        HasSobolevTrace B h (u ∘ dlsDirection 0) ∧ D ≤ A*G := by
  obtain ⟨L,hL,h⟩ := dls_lemma_4_12 (d:=d) (by omega) Q n
  let a := 1 / (((d+1:ℕ):ℝ)-2)
  have hg : 0 < a-C := sub_pos.mpr hgap
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min zero_lt_one (div_pos hg
    (show 0 < 3*L by positivity)))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp hε'
  have he : 3*L*ε < a-C := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp he₂
  obtain ⟨M,hM,hM'⟩ := dls_angular_split hd Q n (show 0 < ε^2 by positivity)
  refine ⟨M,C+3*L*ε,hM,by positivity,?_,fun u G hu => ?_⟩
  · change C+3*L*ε < a
    linarith
  rcases (hu.nonneg zero_le_one).eq_or_lt with hz|hG
  · right
    refine ⟨_,_,hu.radial_exact hd 0,hu.1.trace_unit_radial hd,?_⟩
    rw [← hz,mul_zero,mul_zero]
  rcases hM' u G hG hu with hsmall|⟨K,J,hK,hJ,hc,v,w,F,H,hF,hH,hle,herr⟩
  · exact Or.inl hsmall
  right
  obtain ⟨g,D,hg',ht,hD⟩ := dls_lower_pair_filling (ih K hK (by omega))
    (ih J hJ (by omega)) hF hH hc hC.le hle hd (sub_pos.mpr he₁) (sub_le_self _ hε.le)
  obtain ⟨Y,hY,hY'⟩ := hF.join_le hd hH hc
  obtain ⟨w',W,hw,htw,hW⟩ := h ε hε he₁ _ _ Y G hY hu
  obtain ⟨z,hz,htz⟩ := dls_annulus_paste hd (sub_pos.mpr he₁) (sub_lt_self _ hε)
    hY.1 hu.1 hg' ht hw htw
  refine ⟨z,_,hz,htz,?_⟩
  rw [add_mul]
  exact add_le_add hD (annulus_cost hL hε (hY'.trans hle) herr hW)

end LeanGeometry.QValued
