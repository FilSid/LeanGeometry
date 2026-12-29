module

public import LeanGeometry.KahlerRicciFlow.ChartForcing
import LeanGeometry.KahlerRicciFlow.AtlasPartition
import LeanGeometry.KahlerRicciFlow.AtlasMollifier
import LeanGeometry.KahlerRicciFlow.ChartPatch

/-!
# Bounded smooth approximation of ordinary parabolic Hölder data

Smooth the coordinate representatives in space and time, using an
extension across both ends of the time interval. Sum with the same
partition on every chart and at every scale. The overlap bound only
uses transitions on the compact support seen from the testing chart.
-/

public section
namespace KAWA
open Set Filter LeanGeometry
open scoped Manifold Topology ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K α)

private theorem partition_estimate {ι : Type*} [Fintype ι] {w f : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {C : ℝ} (hf : ∀ i, w i ≠ 0 → ‖f i‖ ≤ C) : ‖∑ i, w i * f i‖ ≤ C := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * C := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases h : w i = 0
      · simp [h]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hf i h) (hw i)
    _ = C := by rw [← Finset.sum_mul, hs, one_mul]

private theorem partition_limit
    (ρ : ↥s → X → ℝ) (hw : ∀ i x, 0 ≤ ρ i x) (hs : ∀ x, ∑ i, ρ i x = 1)
    (ht : ∀ i x, x ∈ tsupport (ρ i) →
      x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (r : ↥G) (u : ↥s → ℕ → V × ℝ → ℝ)
    (hf : ∀ i : ↥s, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ K i, ∀ t : ↥J,
      ‖u i j (z,t.val) - r.val.1 ((e i).val.symm z,t)‖ ≤ ε)
    (f : ℕ → ↥G) (he : ∀ j (x : X) (t : ↥J),
      (f j).val.1 (x,t) = ∑ i, ρ i x * u i j ((e i).val x,t.val)) :
    Tendsto (fun j ↦ (f j).val.1) atTop (𝓝 r.val.1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_all.mpr fun i ↦ hf i _ (half_pos hε)] with j hj
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le ?_) (half_lt_self hε)
  rintro ⟨x,t⟩
  rw [lp.coeFn_sub, Pi.sub_apply, he]
  have h : (∑ i, ρ i x * u i j ((e i).val x,t.val)) - r.val.1 (x,t) =
      ∑ i, ρ i x * (u i j ((e i).val x,t.val) - r.val.1 (x,t)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [h]
  refine partition_estimate (fun i ↦ hw i x) (hs x) (fun i hi ↦ ?_)
  obtain ⟨hx,hz⟩ := ht i x (subset_closure (show x ∈ Function.support (ρ i) from hi))
  simpa only [(e i).val.left_inv hx] using hj i _ (interior_subset hz) t

private theorem forcing_of_bound (H : X × ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ x, ∀ t : ↥J, ‖H (x,t.val)‖ ≤ C)
    (hd : ∀ i : ↥s, ∀ z ∈ K i, ∀ y ∈ K i, ∀ t r : ℝ,
      ‖H ((e i).val.symm z,t) - H ((e i).val.symm y,r)‖ ≤
        C * (dist z y ^ 2 + |t-r|) ^ (α/2)) :
    ∃ f : ↥G, ‖f‖ ≤ C ∧ ∀ x, ∀ t : ↥J, f.val.1 (x,t) = H (x,t.val) := by
  let a := fun p : X × ↥J ↦ H (p.1,p.2.val)
  have hh (i : ↥s) (p q : ↥(J ×ˢ K i)) :
      ‖(H ((e i).val.symm p.val.2,p.val.1) - H ((e i).val.symm q.val.2,q.val.1)) /
        (dist p.val.2 q.val.2 ^ 2 + |p.val.1-q.val.1|) ^ (α/2)‖ ≤ C := by
    have hw : 0 ≤ (dist p.val.2 q.val.2 ^ 2 + |p.val.1-q.val.1|) ^ (α/2) := by positivity
    rw [norm_div, Real.norm_of_nonneg hw]
    by_cases h : (dist p.val.2 q.val.2 ^ 2 + |p.val.1-q.val.1|) ^ (α/2) = 0
    · rw [h,div_zero]
      exact hC
    exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr
      (hd i _ p.property.2 _ q.property.2 _ _)
  have h : ∃ f : ↥G, ∀ p, f.val.1 p = a p :=
    holderGraph.exists_of_bound a (fun p ↦ hv p.1 p.2) (fun q ↦ hh q.1 q.2.1 q.2.2)
  obtain ⟨f,hf⟩ := h
  refine ⟨f,(holderGraph.norm_le_iff _ hC).mpr ⟨?_,?_⟩,fun x t ↦ hf (x,t)⟩
  · intro p
    rw [hf]
    exact hv p.1 p.2
  · intro q
    rw [hf,hf]
    exact hh q.1 q.2.1 q.2.2

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

/-- Every forcing term has smooth global approximants on the same atlas,
uniformly bounded in its original graph norm and converging uniformly on
the closed time cylinder. We do not assert convergence in that graph norm. -/
theorem exists_forcing_approximation
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (hl : α ≤ 1) (r : ↥G) :
    ∃ (C : ℝ) (f : ℕ → ↥G), (∀ j, ‖f j‖ ≤ C) ∧
      Tendsto (fun j ↦ (f j).val.1) atTop (𝓝 r.val.1) ∧
      ∀ j, ∃ H : X × ℝ → ℝ, ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H ∧
        ∀ x, ∀ t : ↥J, (f j).val.1 (x,t) = H (x,t.val) := by
  obtain ⟨ρ,hρ,hw,hs,ht⟩ := exists_chart_partition hc
  choose u hu hsup hdu hlim using fun i ↦ exists_forcing_mollifier hα hl r i
  let H := fun (j : ℕ) (p : X × ℝ) ↦ ∑ i, ρ i p.1 * u i j ((e i).val p.1,p.2)
  choose L hL hbound using fun (k i : ↥s) ↦
    exists_chartPatch_bound hα hl (norm_nonneg r) (e i) (e k) (hK k).1 (hK k).2
      (ρ i) (hρ i) (fun x hx ↦ (ht i x hx).1)
  let C := ‖r‖ + ∑ k, ∑ i, L k i
  have hpos (k : ↥s) : 0 ≤ ∑ i, L k i := Finset.sum_nonneg fun i _ ↦ hL k i
  have hC : ‖r‖ ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hpos k)
  have hv (j : ℕ) (x : X) (t : ↥J) : ‖H j (x,t.val)‖ ≤ C :=
    le_trans (partition_estimate (fun i ↦ hw i x) (hs x)
      (f := fun i ↦ u i j ((e i).val x,t.val)) (fun i _ ↦ hsup i j _)) hC
  have hd (j : ℕ) (k : ↥s) (z : V) (hz : z ∈ K k) (y : V) (hy : y ∈ K k) (t b : ℝ) :
      ‖H j ((e k).val.symm z,t) - H j ((e k).val.symm y,b)‖ ≤
        C * (dist z y ^ 2 + |t-b|) ^ (α/2) := by
    unfold H
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hle : (∑ i, L k i) ≤ C :=
      (Finset.single_le_sum (f := fun k ↦ ∑ i, L k i)
        (fun k _ ↦ hpos k) (Finset.mem_univ k)).trans (le_add_of_nonneg_left (norm_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hle
      (show 0 ≤ (dist z y ^ 2 + |t-b|) ^ (α/2) by positivity))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hbound k i (u i j) (hsup i j) (hdu i j) z hz y hy t b
  choose f hf he using fun j ↦ forcing_of_bound (H j)
    ((norm_nonneg _).trans hC) (hv j) (hd j)
  refine ⟨C,f,hf,partition_limit ρ hw hs ht r u hlim f he,fun j ↦ ⟨H j,?_,he j⟩⟩
  exact contMDiff_finsetSum (fun i _ ↦
    contMDiff_chart_weighted (e i) (hρ i) (fun x hx ↦ (ht i x hx).1) (hu i j))

end KAWA
