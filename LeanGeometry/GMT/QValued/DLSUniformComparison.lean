module

public import LeanGeometry.GMT.QValued.DLSInteriorRegularity
import LeanGeometry.GMT.QValued.DLSUniformStep
import LeanGeometry.GMT.QValued.DLSSmallFilling
import LeanGeometry.GMT.QValued.DLSVariationIntegrable

/-! # Target-independent comparison and interior Hölder exponents -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d : ℕ}
local notation "X" => Source (d+1)

private theorem strict_fillings_uniform (hd : 3 ≤ d+1) (Q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧
      ∀ k, 0 < k → k ≤ Q → ∀ (n : ℕ) [NeZero n], DLSFillingBound d n k C := by
  induction Q with
  | zero =>
    have hd' : (2:ℝ) < ((d+1:ℕ):ℝ) := by exact_mod_cast hd
    obtain ⟨C,hC,hC'⟩ := exists_between (show 0 < 1 / (((d+1:ℕ):ℝ)-2) by positivity)
    exact ⟨C,hC,hC',fun k hk hk' => by omega⟩
  | succ Q ih =>
    obtain ⟨C,hC,hC',ih⟩ := ih
    obtain ⟨M,A,hM,hA,hA',ha⟩ := dls_angular_step_uniform hd (Q+1) hC hC'
      (fun k hk hk' => ih k hk (by omega))
    obtain ⟨L,hL,hL',hl⟩ := dls_small_filling_uniform hd (Q+1) M hM
    refine ⟨max C (max A L),hC.trans_le (le_max_left ..),
      max_lt hC' (max_lt hA' hL'),fun k hk hk' n _ => ?_⟩
    rcases lt_or_eq_of_le hk' with h|rfl
    · exact (ih k hk (by omega) n).mono (le_max_left ..)
    intro u G hu
    rcases ha n u G hu with ⟨P,hP⟩|⟨v,D,hv,ht,hD⟩
    · obtain ⟨v,D,hv,ht,hD⟩ := hl n u G hu P hP
      exact ⟨v,D,hv,ht,hD.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (hu.nonneg zero_le_one))⟩
    · exact ⟨v,D,hv,ht,hD.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (hu.nonneg zero_le_one))⟩

theorem dls_strict_filling_uniform (hd : 3 ≤ d+1) (Q : ℕ) [NeZero Q] :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧ ∀ (n : ℕ) [NeZero n], DLSFillingBound d n Q C := by
  obtain ⟨C,hC,hC',h⟩ := strict_fillings_uniform hd Q
  exact ⟨C,hC,hC',h Q (NeZero.pos _) le_rfl⟩

/-- Proposition 3.10. A single improvement works for all target dimensions. -/
theorem dls_proposition_3_10_uniform (hd : 3 ≤ d+1) (Q : ℕ) [NeZero Q] :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧
    ∀ (n : ℕ) [NeZero n] (x : X) (r : ℝ), 0 < r → ∀ (f a : X → Sym (Source n) Q) (D G : ℝ),
      IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f → HasDirichletEnergy (ball x r) f D →
      HasSobolevTrace ⟨ball x r,isOpen_ball⟩ f a →
      HasSphereDirichletEnergy r (dlsSphereSlice x r a) G → D ≤ C*r*G := by
  obtain ⟨C,hC,hC',hc⟩ := dls_strict_filling_uniform hd Q
  exact ⟨C,hC,hC',fun n _ _ _ hr _ _ _ _ => (hc n).comparison hr⟩

/-- With Q = 1 in dimension two, the two requirements on the exponent
in the printed Theorem 3.9 are incompatible. -/
theorem dls_theorem_3_9_endpoint :
    ¬ ∃ α : ℝ, α ∈ Ioo (0:ℝ) 1 ∧ α = 1 / ((1:ℕ):ℝ) := by
  norm_num

theorem dls_radial_exponent_uniform (m Q : ℕ) [NeZero m] [NeZero Q] :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ (m = 2 → α = 1 / (Q:ℝ)) ∧
      (2 < m ∨ 1 < Q → α < 1) ∧
      ∀ (n : ℕ) [NeZero n] {c : Source m} {s : ℝ} {g : Source m → Sym (Source n) Q},
        IsDirMinimizing ⟨ball c s,isOpen_ball⟩ g →
          DLSRadialInequality ⟨ball c s,isOpen_ball⟩ g α := by
  by_cases hm : 2 ≤ m
  case neg =>
    have hpos := NeZero.pos m
    have he : m = 1 := by omega
    subst m
    -- For α = 1/2 the coefficient m - 2 + 2α vanishes. The derivative
    -- of the energy is the integral of a nonnegative density on the two endpoints.
    refine ⟨1/2, by norm_num, by norm_num, by simp, fun _ => by norm_num, ?_⟩
    intro n _ c s g hg
    obtain ⟨_,L,_,_,hd⟩ := dls_memLp_derivative_labels isBounded_ball hg.sobolev
    intro x R hR hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (dls_ball_energy_ac hg.sobolev hd hR.le hx).2] with r hr hder
    rw [hder.deriv, show ((↑(1:ℕ):ℝ) - 2 + 2 * (1 / 2)) = 0 by norm_num, zero_mul]
    exact mul_nonneg hr.1.le (mul_nonneg (pow_nonneg hr.1.le _)
      (integral_nonneg fun _ => dlsSheetEnergy_nonneg _))
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    have hq : (1:ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
    refine ⟨1/(Q:ℝ),by positivity,(div_le_one (by positivity)).mpr hq,fun _ => rfl,
      fun h' => ?_,fun _ _ {_ _ _} hg => hg.planar_radial_inequality isBounded_ball⟩
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1 < Q by omega))
  cases m with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hC',hc⟩ := dls_strict_filling_uniform h Q
    have hp := (dls_radial_exponent_of_filling h hC hC' (hc 1)).1
    refine ⟨min (1/C - (((d+1:ℕ):ℝ)-2)) (1/2),lt_min hp (by norm_num),
      (min_le_right ..).trans (by norm_num),fun he => by omega,
      fun _ => (min_le_right ..).trans_lt (by norm_num),?_⟩
    intro n _ c s g hg
    exact dls_radial_inequality_of_tangential_estimate hC (min_le_left ..) hg
      ((hc n).tangential hC.le hg)

/-- Theorem 3.9 with the Lipschitz endpoint for Q = 1 on the plane.
The estimate and the exponent are both uniform in the target dimension. -/
theorem dls_theorem_3_9 (m Q : ℕ) [NeZero m] [NeZero Q] :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ (m = 2 → α = 1 / (Q:ℝ)) ∧
      (2 < m ∨ 1 < Q → α < 1) ∧
      ∀ δ : ℝ, δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) [NeZero n] {c : Source m} {f : Source m → Sym (Source n) Q},
        IsDirMinimizing ⟨ball c 1,isOpen_ball⟩ f →
        f =ᵐ[volume.restrict (ball c δ)] dlsEssentialRep f ∧
        ∀ x ∈ ball c δ, ∀ y ∈ ball c δ,
          matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
            C * Real.sqrt (dlsBallEnergy f c 1) * dist x y ^ α := by
  obtain ⟨α,hα,hα',hp,hs,h⟩ := dls_radial_exponent_uniform m Q
  refine ⟨α,hα,hα',hp,hs,fun δ hδ => ?_⟩
  obtain ⟨C,hC,hc⟩ := dls_holder_of_radial_inequality m hα hδ
  exact ⟨C,hC,fun n _ {_ _} hf => hc hf.sobolev (h n hf) Subset.rfl⟩

/-- Theorem 0.9 in every positive source dimension. -/
theorem dls_theorem_0_9 (m Q : ℕ) [NeZero m] [NeZero Q] :
    ∃ α : ℝ≥0, 0 < α ∧ (m = 2 → (α:ℝ) = 1 / (Q:ℝ)) ∧
      ∀ (n : ℕ) [NeZero n] {U : Opens (Source m)} {f : Source m → Sym (Source n) Q},
        IsDirMinimizing U f → DLSInteriorHolder U f α := by
  obtain ⟨α,hα,_,hp,_,h⟩ := dls_radial_exponent_uniform m Q
  refine ⟨⟨α,hα.le⟩,hα,hp,fun n _ {U f} hf => dls_interior_holder_of_radial_inequality hα ?_⟩
  intro x R _ hx
  have ht := hf.mono_bounded (U := ⟨ball x R,isOpen_ball⟩) isBounded_ball hx
  exact ⟨ht.sobolev,h n ht⟩

end LeanGeometry.QValued
