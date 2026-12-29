module

public import LeanGeometry.Analysis.PDE.HolderLimit
import all LeanGeometry.Analysis.PDE.HolderLimit
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Moving restriction maps in Hölder operator norm

Uniformly small displacements and isometric transport of the tested
pairs give operator-norm continuity at half the exponent. The original
graph norm need not be continuous under translations.
-/

public section
namespace LeanGeometry.holderGraph
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
open Filter
open scoped Topology

variable {P Q V W ι : Type*} [TopologicalSpace ι]
  {a b : Q → P} {d w : Q → ℝ} {c e : W → V} {r : W → ℝ}
local notation "E" => (holderGraph c e r)
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph a b w)

private theorem half_estimate (hw : ∀ q, d q = w q ^ 2)
    (u : ↥G) (v : ↥H) (hv : ∀ p, v.val.1 p = u.val.1 p)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : ∀ p, ‖u.val.1 p‖ ≤ A * C) (hu : ‖u‖ ≤ B * C) :
    ‖v‖ ≤ max A (Real.sqrt (2 * A * B)) * C := by
  rw [max_mul_of_nonneg _ _ hc]
  apply (norm_le_iff _ (le_max_of_le_left (mul_nonneg ha hc))).mpr
  constructor
  · intro p
    rw [hv]
    exact le_max_of_le_left (h p)
  intro q
  rw [hv,hv]
  apply le_max_of_le_right
  refine (half_bound hw u hu q).trans ?_
  have hle : ‖u.val.1‖ ≤ A * C := lp.norm_le_of_forall_le (mul_nonneg ha hc) h
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (by positivity),Real.sqrt_sq hc]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ 2 * (A * C) * (B * C) := by gcongr
    _ = _ := by ring

/-- Restrict in operator norm at half the exponent, controlling only
displacements in the values and transport of the tested pairs. -/
theorem exists_continuous_restriction (hw : ∀ q, d q = w q ^ 2)
    (φ : ι → P → V) (ψ : ι → Q → W)
    (ha : ∀ i q, c (ψ i q) = φ i (a q)) (hb : ∀ i q, e (ψ i q) = φ i (b q))
    (hr : ∀ i q, r (ψ i q) = d q)
    (δ : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ δ i j)
    (ht : ∀ i, Tendsto (δ i) (𝓝 i) (𝓝 0))
    (hd : ∀ i j (u : ↥E) p, ‖u.val.1 (φ j p) - u.val.1 (φ i p)‖ ≤ δ i j * ‖u‖) :
    ∃ T : ι → ↥E →L[ℝ] ↥H, Continuous T ∧
      ∀ i u p, (T i u).val.1 p = u.val.1 (φ i p) := by
  have lift (i : ι) (u : ↥E) :
      ∃ v : ↥G, (∀ p, v.val.1 p = u.val.1 (φ i p)) ∧ ‖v‖ ≤ ‖u‖ := by
    have hu := (norm_le_iff u (norm_nonneg _)).mp le_rfl
    have h (q : Q) : ‖(u.val.1 (φ i (a q)) - u.val.1 (φ i (b q))) / d q‖ ≤ ‖u‖ := by
      rw [← ha,← hb,← hr i]
      exact hu.2 _
    obtain ⟨v,hv⟩ := exists_of_bound _ (fun p ↦ hu.1 (φ i p)) h
    refine ⟨v,hv,(norm_le_iff _ (norm_nonneg _)).mpr ⟨?_,?_⟩⟩
    · intro p
      rw [hv]
      exact hu.1 _
    · intro q
      rw [hv,hv]
      exact h q
  choose L hL hB using lift
  choose U hU using fun i u ↦ exists_half hw (L i u)
  have he (i u p) := (hU i u p).trans (hL i u p)
  let F (i : ι) : ↥E →ₗ[ℝ] ↥H :=
    { toFun := U i
      map_add' := fun x y ↦ ext fun p ↦ (he i (x+y) p).trans
        (congrArg₂ (· + ·) (he i x p) (he i y p)).symm
      map_smul' := fun t x ↦ ext fun p ↦ (he i (t • x) p).trans
        (congrArg (t * ·) (he i x p)).symm }
  have hf (i : ι) (u : ↥E) :
      ‖F i u‖ ≤ max 1 (Real.sqrt (2 * 1 * 1)) * ‖u‖ := by
    apply half_estimate hw (L i u) (U i u) (hU i u) zero_le_one zero_le_one (norm_nonneg _)
    · intro p
      rw [one_mul,hL]
      exact ((norm_le_iff _ (norm_nonneg _)).mp le_rfl).1 _
    rw [one_mul]
    exact hB i u
  let T (i : ι) := (F i).mkContinuous _ (hf i)
  refine ⟨T,continuous_iff_continuousAt.mpr fun i ↦ ?_,he⟩
  let D j := max (δ i j) (Real.sqrt (2 * δ i j * 2))
  have ht' : Tendsto D (𝓝 i) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, Real.sqrt_zero, max_self] using
      (ht i).max (((ht i).const_mul 2).mul_const 2).sqrt
  change Tendsto T (𝓝 i) (𝓝 (T i))
  refine (Metric.tendsto_nhds (u := T) (a := T i) (f := 𝓝 i)).mpr ?_
  intro ε hε
  filter_upwards [ht'.eventually (gt_mem_nhds hε)] with j hj
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hj
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (hn i j))
  intro u
  refine half_estimate hw (L j u - L i u) (U j u - U i u)
    (fun p ↦ congrArg₂ (· - ·) (hU j u p) (hU i u p)) (hn i j)
    (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg u) ?_ ?_
  · intro p
    change ‖(L j u).val.1 p - (L i u).val.1 p‖ ≤ _
    rw [hL,hL]
    exact hd i j u p
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hB j u) (hB i u))

end LeanGeometry.holderGraph
