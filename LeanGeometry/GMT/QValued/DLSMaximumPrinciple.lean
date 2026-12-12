module

public import LeanGeometry.GMT.QValued.DLSEmbeddedTrace
public import LeanGeometry.GMT.QValued.HirschRetraction
import LeanGeometry.GMT.QValued.DLSLipschitzDeficit
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-! # The maximum principle for Dirichlet minimizers

De Lellis–Spadaro, *Q-valued functions revisited*, Proposition 3.5, p. 36.
Pair the corrected retraction with a scaled positive part of the excess
distance. The total energy inequality and minimality force this scalar
function to have zero gradient. The boundary value and Poincaré then
exclude a positive excess, including on regions of zero energy density.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Filter Set Metric Bornology TauCeti
open scoped NNReal ENNReal
attribute [local instance] matchingMetric
variable {n Q : ℕ} {Ω : Opens (Source (n+1))}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f a : Source (n+1) → Sym E Q} {T : Sym E Q} {r : ℝ}
local notation "X" => Source (n+1)
local notation "μ" => volume.restrict (Ω : Set X)
local notation "ν" => dlsBoundaryMeasure Ω

/-- A contraction that fixes the trace cannot leave room for a nonzero
scalar oscillation in the interior. -/
theorem IsDirMinimizing.zero_of_joint_contraction (hf : IsDirMinimizing Ω f)
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (ha : HasSobolevTrace Ω f a) {θ : Sym E Q → Sym E Q} {ψ : Sym E Q → ℝ}
    (h : ∀ S U, dist (θ S) (θ U) + dist (ψ S) (ψ U) ≤ dist S U)
    (hfix : ∀ᵐ x ∂ν, θ (a x) = a x) (hz : ∀ᵐ x ∂ν, ψ (a x) = 0) :
    ∀ᵐ x ∂μ, ψ (f x) = 0 := by
  obtain ⟨D,hD,hcomp⟩ := hf
  obtain ⟨e,w,he,hw,hle⟩ := dls_joint_energy_le h hb hD
  have hθ : HasSobolevTrace Ω (θ ∘ f) a := by
    refine ⟨ha.1,ha.2.1,fun U => ?_⟩
    have hl : LipschitzWith 1 (fun S => matchingDist (θ S) U) := by
      apply LipschitzWith.of_dist_le_mul
      intro S V
      rw [NNReal.coe_one,one_mul]
      exact (dist_dist_dist_le_left (θ S) (θ V) U).trans
        ((le_add_of_nonneg_right dist_nonneg).trans (h S V))
    apply (ha.lipschitz_trace hb (hΩ.scalarTraceExists hb) hD.1 hl).2.congr EventuallyEq.rfl
    filter_upwards [hfix] with x hx
    simp only [Function.comp_apply,hx]
  have hmin := (hΩ.minimizing_iff hb hD ha).mp ⟨D,hD,hcomp⟩
  have hle' := hmin _ _ e he hθ EventuallyEq.rfl
  rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hle
  have hg : ‖W1p.gradient w‖ = 0 := by nlinarith [sq_nonneg ‖W1p.gradient w‖]
  have hψ : LipschitzWith 1 ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro S V
    rw [NNReal.coe_one,one_mul]
    exact (le_add_of_nonneg_left dist_nonneg).trans (h S V)
  have htr : dlsScalarTrace hΩ hb w = 0 := by
    apply Lp.ext
    have hmean := (ha.lipschitz_trace hb (hΩ.scalarTraceExists hb) hD.1 hψ).2
    exact (((dls_ballAverage_iff_trace hΩ hb hw).mp hmean).trans hz).trans
      (Lp.coeFn_zero ℝ 2 _).symm
  have hm : w ∈ w1p0Submodule volume Ω 2 := by
    have hk : w ∈ LinearMap.ker (dlsScalarTrace hΩ hb).toLinearMap := htr
    rw [dlsScalarTrace_ker hΩ hb] at hk
    exact hk
  obtain ⟨R,_,hR⟩ := hb.subset_ball_lt 0 0
  have hp := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR hm
  rw [hg,mul_zero] at hp
  rw [W1p.valueL_apply,norm_le_zero_iff.mp hp] at hw
  exact hw.symm.trans (Lp.coeFn_zero ℝ 2 _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem joint_excess {θ : Sym E Q → Sym E Q} {R δ : ℝ}
    (hδ : 0 < δ) (hl : ∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B)
    (hc : ∀ A B, R ≤ matchingDist A T →
      matchingDist (θ A) (θ B) ≤ (1-δ) * matchingDist A B) (A B : Sym E Q) :
    dist (θ A) (θ B) + dist (δ * max (dist A T - R) 0) (δ * max (dist B T - R) 0)
      ≤ dist A B := by
  have bound : dist (max (dist A T - R) 0) (max (dist B T - R) 0) ≤ dist A B := by
    have h := dist_dist_dist_le_left A B T
    rw [Real.dist_eq,abs_le] at h ⊢
    simp only [max_def]
    split_ifs <;> constructor <;> linarith [dist_nonneg (x := A) (y := B)]
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hδ,← Real.dist_eq]
  have hbound := mul_le_mul_of_nonneg_left bound hδ.le
  by_cases hx : R ≤ dist A T
  · have h : dist (θ A) (θ B) ≤ (1-δ) * dist A B := hc A B hx
    linarith
  by_cases hy : R ≤ dist B T
  · have h : dist (θ B) (θ A) ≤ (1-δ) * dist B A := hc B A hy
    rw [dist_comm,dist_comm B A] at h
    linarith
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hx)),
    max_eq_right (sub_nonpos.mpr (le_of_not_ge hy)),dist_self,mul_zero,add_zero]
  exact hl A B

/-- **DLS Proposition 3.5**. The boundary maximum principle for any
positive source dimension, including radius zero and a collapsed center. -/
theorem dls_proposition_3_5 (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hf : IsDirMinimizing Ω f) (ha : HasSobolevTrace Ω f a)
    (hr : 0 ≤ r) (hsep : ENNReal.ofReal (4*r) < dlsSeparation T)
    (hmax : ∀ᵐ x ∂ν, matchingDist (a x) T ≤ r) :
    ∀ᵐ x ∂μ, matchingDist (f x) T ≤ r := by
  rcases hr.eq_or_lt with rfl | hpos
  · have h : ∀ S U : Sym E Q, dist T T + dist (dist S T) (dist U T) ≤ dist S U := by
      intro S U
      rw [dist_self,zero_add]
      exact dist_dist_dist_le_left S U T
    have hz : ∀ᵐ x ∂ν, dist (a x) T = 0 := by
      filter_upwards [hmax] with x hx using le_antisymm hx dist_nonneg
    have hfix : ∀ᵐ x ∂ν, T = a x := hz.mono fun _ hx => (dist_eq_zero.mp hx).symm
    exact (hf.zero_of_joint_contraction hΩ hb ha (θ := fun _ => T) (ψ := fun S => dist S T)
      h hfix hz).mono fun _ hx => hx.le
  obtain ⟨θ,_,hfix,hl,hc⟩ := dls_lemma_3_7_uniform_of_separation hpos T hsep
  have hfix' : ∀ᵐ x ∂ν, θ (a x) = a x := hmax.mono fun x hx => hfix _ hx
  have step (ε : ℝ) (hε : 0 < ε) : ∀ᵐ x ∂μ, dist (f x) T ≤ r + ε := by
    obtain ⟨δ,hδ,hd⟩ := hc ε hε
    let ψ (S : Sym E Q) := δ * max (dist S T - (r + ε)) 0
    have hz : ∀ᵐ x ∂ν, ψ (a x) = 0 := by
      filter_upwards [hmax] with x hx
      have he : dist (a x) T ≤ r + ε := le_trans hx (le_add_of_nonneg_right hε.le)
      simp only [ψ,max_eq_right (sub_nonpos.mpr he),mul_zero]
    have hu := hf.zero_of_joint_contraction hΩ hb ha (ψ := ψ)
      (joint_excess hδ hl hd) hfix' hz
    filter_upwards [hu] with x hx
    have he : max (dist (f x) T - (r + ε)) 0 = 0 :=
      (mul_eq_zero.mp hx).resolve_left hδ.ne'
    exact sub_nonpos.mp ((le_max_left _ _).trans he.le)
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => step (1/((k : ℝ)+1)) (by positivity))] with x hx
  change dist (f x) T ≤ r
  by_contra! hgt
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
  linarith [hx k]

end LeanGeometry.QValued
