module

public import LeanGeometry.Geometry.Kahler.MetricDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # The chart norm of a two-form under a diagonal bound -/

public section
namespace KAWA
open Set Filter Matrix
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {s σ : ℝ}

local notation "V" => (Fin n → ℂ)

private theorem slab_nonneg (hb : IsKahler b) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (v : V) : 0 ≤ b.val e z ![v,Complex.I • v] := by
  by_cases hv : v = 0
  · rw [hv,metricMatrix_eval b e hz]
    simp
  exact (hb e z hz v hv).le

open Complex in
private theorem slab_pair_upper (hb : IsKahler b) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (u v : V) :
    2 * b.val e z ![u,v] ≤ b.val e z ![u,I • u] + b.val e z ![v,I • v] := by
  have h := slab_nonneg hb e hz (u + I • v)
  have hs := star_hermitian_pairing (metricMatrix_isHermitian b e hz) u v
  rw [metricMatrix_eval b e hz,mulVec_smul,dotProduct_smul,smul_eq_mul,I_mul_im,
    star_add,star_smul,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,← hs] at h
  simp only [smul_eq_mul,Complex.star_def,conj_I,neg_mul,I_mul_re,I_mul_im,add_re,neg_re,
    conj_im] at h
  simp only [metricMatrix_eval b e hz,mulVec_smul,dotProduct_smul,smul_eq_mul,I_mul_im]
  linarith

open Complex in
private theorem slab_pair_bound (hb : IsKahler b) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) {C : ℝ} (hC : 0 < C)
    (hu : ∀ v : V, b.val e z ![v,I • v] ≤ C * w₀.val e z ![v,I • v])
    (u v : V) (hu' : ‖u‖ ≤ 1) (hv' : ‖v‖ ≤ 1) :
    ‖b.val e z ![u,v]‖ ≤ C * ‖w₀.val e z‖ := by
  have hq (x : V) (hx : ‖x‖ ≤ 1) : b.val e z ![x,I • x] ≤ C * ‖w₀.val e z‖ := by
    refine (hu x).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have h1 (i : Fin 2) : ‖(![x,I • x] : Fin 2 → V) i‖ ≤ (fun _ ↦ (1 : ℝ)) i := by
      fin_cases i <;> simpa [norm_smul] using hx
    have h2 := (w₀.val e z).le_opNorm_mul_prod_of_le h1
    rw [Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans (by simpa using h2)
  have h := slab_pair_upper hb e hz u v
  have h' := slab_pair_upper hb e hz v u
  have hs : b.val e z ![v,u] = -b.val e z ![u,v] := by
    rw [metricMatrix_eval b e hz,metricMatrix_eval b e hz,
      ← star_hermitian_pairing (metricMatrix_isHermitian b e hz) u v,
      Complex.star_def,conj_im,mul_neg]
  rw [hs] at h'
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [h,h',hq u hu',hq v hv']

/-- Uniform positivity and a diagonal upper bound control the whole two-form
in the chart operator norm, including when the complex dimension is zero. -/
theorem chartNorm_le_of_metric_upper (hb : IsKahler b) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) {C : ℝ} (hC : 0 < C)
    (hu : ∀ v : V, b.val e z ![v,Complex.I • v] ≤ C * w₀.val e z ![v,Complex.I • v]) :
    ‖b.val e z‖ ≤ C * ‖w₀.val e z‖ := by
  apply ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg hC.le (norm_nonneg _))
  intro m
  let y := fun i ↦ ‖m i‖⁻¹ • m i
  have hy (i : Fin 2) : ‖y i‖ ≤ 1 := by
    by_cases h : m i = 0
    · simp only [y,h,smul_zero,norm_zero,zero_le_one]
    exact (norm_smul_inv_norm (𝕜 := ℝ) h).le
  have hr : (fun i ↦ ‖m i‖ • y i) = m := by
    funext i
    by_cases h : m i = 0
    · simp [h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  have h : ‖b.val e z y‖ ≤ C * ‖w₀.val e z‖ := by
    have hy' : y = ![y 0,y 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hy']
    exact slab_pair_bound hb e hz hC hu _ _ (hy _) (hy _)
  have he := (b.val e z).map_smul_univ (fun i ↦ ‖m i‖) y
  rw [hr] at he
  have hn : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn,mul_comm]
  exact mul_le_mul_of_nonneg_right h hn

end KAWA
