module

public import LeanGeometry.KahlerRicciFlow.HeatLift
import LeanGeometry.KahlerRicciFlow.ForcingApproximation
import LeanGeometry.KahlerRicciFlow.PotentialExponent
import LeanGeometry.Analysis.PDE.HolderLimit

/-!
# Passing to the limit in the linear problem in KAWA §3.3

Uniform convergence of bounded sets of ordinary Hölder data gives
convergence at half the exponent. Pass the heat equation in the lower
graph, then recover the original exponent from the bounded upper graph.
No norm density of smooth functions in the large Hölder space is used.
-/

public section
namespace KAWA
open Set Filter LeanGeometry Matrix
open scoped Topology Manifold ContDiff ENNReal Matrix.Norms.Elementwise

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1320000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "P" => ChartPoints s K
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The heat operator at one point of a chart, with the metric fixed. -/
@[expose] noncomputable def chartHeat (A : P → M) (u : ↥(potentialDomain s e K U α)) (p : P) : ℝ :=
  u.val.2.1.val.1 (chartPoint e p) -
    ((A p)⁻¹ * chartLevi (fun x ↦ potentialValue u (x,p.2.val.1))
      (e p.1) p.2.val.2).trace.re

private theorem forcing_sub (a b : ↥(chartForcing s e K α)) (q : X × ↥(Icc (0 : ℝ) 1)) :
    (a - b).val.1 q = a.val.1 q - b.val.1 q := by
  rw [Submodule.coe_sub, Prod.fst_sub, lp.coeFn_sub, Pi.sub_apply]

private theorem heat_continuous (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (A : P → M) (p : P) : Continuous (fun u : ↥(potentialDomain s e K U α) ↦ chartHeat A u p) := by
  have h := exists_potentialLevi (s := s) (e := e) (α := α) ho hk
  unfold HasLeviLift at h
  let B := h.choose
  have hB := h.choose_spec.1
  have ht : Continuous (fun u : ↥(potentialDomain s e K U α) ↦ u.val.2.1.val.1 (chartPoint e p)) :=
    (lp.lipschitzWith_one_eval ∞ _).continuous.comp
      (continuous_subtype_val.fst.comp potentialTime.continuous)
  unfold chartHeat
  simp_rw [← hB]
  exact ht.sub (Complex.continuous_re.comp
    ((continuous_const.matrix_mul (B p).continuous).matrix_trace))

private theorem heat_congr {β : ℝ} (A : P → M) (u : ↥(potentialDomain s e K U α)) (v : ↥(potentialDomain s e K U β))
    (h : u.val.1 = v.val.1) (ht : ∀ q, u.val.2.1.val.1 q = v.val.2.1.val.1 q) (p : P) :
    chartHeat A u p = chartHeat A v p := by
  unfold chartHeat potentialValue
  simp_rw [h, ht]

private theorem forcing_error (r : ↥(chartForcing s e K α)) (f : ℕ → ↥(chartForcing s e K α)) {C : ℝ}
    (hb : ∀ j, ‖f j‖ ≤ C) (hf : Tendsto (fun j ↦ (f j).val.1) atTop (𝓝 r.val.1)) :
    ∃ g : ℕ → ↥(chartForcing s e K (α / 2)), (∀ j q, (g j).val.1 q = (f j).val.1 q - r.val.1 q) ∧
      Tendsto g atTop (𝓝 0) := by
  have hw (x : ℝ) (hx : 0 ≤ x) : x ^ (α / 2) = (x ^ (α / 2 / 2)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  let u := fun j ↦ f j - r
  have hx (j : ℕ) : ∃ g : ↥(chartForcing s e K (α / 2)), ∀ q, g.val.1 q = (u j).val.1 q :=
    holderGraph.exists_half (fun _ ↦ hw _ (by positivity)) (u j)
  choose g hg using hx
  refine ⟨g,hg,holderGraph.tendsto_half (fun _ ↦ hw _ (by positivity)) u
    (C := C + ‖r‖) (fun j ↦ (norm_sub_le _ _).trans (add_le_add_left (hb j) _)) g hg ?_⟩
  have hsub : (fun j ↦ (u j).val.1) = fun j ↦ (f j).val.1 - r.val.1 := by
    funext j
    apply lp.ext
    rfl
  rw [hsub]
  simpa only [sub_self] using hf.sub (tendsto_const_nhds (x := r.val.1))

private theorem estimate_cauchy {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (u : ℕ → E) (v : ℕ → F) {C : ℝ} (hv : Tendsto v atTop (𝓝 0))
    (h : ∀ i j, ‖u i - u j‖ ≤ C * ‖v i - v j‖) : CauchySeq u := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hlim := (cauchySeq_iff_tendsto_dist_atTop_0.mp hv.cauchySeq).const_mul C
  rw [mul_zero] at hlim
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by
    simp only [dist_eq_norm]
    exact h k.1 k.2) hlim

/-- Two Schauder estimates and uniformly close residuals of uniformly
bounded Hölder size suffice for exact solvability. The same matrix field
is used throughout, including at time zero. -/
theorem exists_chartHeat_of_approximation
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (A : P → M) {L H : ℝ}
    (hl : ∀ v w : ↥(potentialDomain s e K U (α / 2)), ∀ g : ↥(chartForcing s e K (α / 2)),
      (∀ p, chartHeat A v p - chartHeat A w p = g.val.1 (chartPoint e p)) →
        ‖v - w‖ ≤ L * ‖g‖)
    (hh : ∀ v : ↥(potentialDomain s e K U α), ∀ g : ↥(chartForcing s e K α),
      (∀ p, chartHeat A v p = g.val.1 (chartPoint e p)) → ‖v‖ ≤ H * ‖g‖)
    (r : ↥(chartForcing s e K α)) {C : ℝ} (f : ℕ → ↥(chartForcing s e K α))
    (hb : ∀ j, ‖f j‖ ≤ C) (hf : Tendsto (fun j ↦ (f j).val.1) atTop (𝓝 r.val.1))
    (ha : ∀ j, ∃ u : ↥(potentialDomain s e K U α), ∀ p, chartHeat A u p = (f j).val.1 (chartPoint e p)) :
    ∃ u : ↥(potentialDomain s e K U α), ∀ p, chartHeat A u p = r.val.1 (chartPoint e p) := by
  choose u hu using ha
  choose v hv using fun j ↦ potential_half (u j)
  obtain ⟨g,hg,hlim⟩ := forcing_error r f hb hf
  have he (j : ℕ) (p : P) : chartHeat A (v j) p = (f j).val.1 (chartPoint e p) :=
    (heat_congr A (v j) (u j) (hv j).1 (hv j).2.1 p).trans (hu j p)
  have hv' : CauchySeq v := by
    apply estimate_cauchy v g hlim (C := L)
    intro i j
    apply hl
    intro p
    rw [he, he]
    rw [forcing_sub, hg, hg, sub_sub_sub_cancel_right]
  have := potentialDomain_complete hc (half_pos hα) ho hk
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hv'
  have hb' (j : ℕ) : ‖u j‖ ≤ |H| * C :=
    (hh (u j) (f j) (hu j)).trans (mul_le_mul (le_abs_self _) (hb j) (norm_nonneg _) (abs_nonneg _))
  obtain ⟨z,hz,ht⟩ := potential_upgrade u hb' v hv hw
  refine ⟨z,fun p ↦ ?_⟩
  rw [heat_congr A z w hz ht]
  have h := (heat_continuous (s := s) (e := e) (α := α / 2) ho hk A p).continuousAt.tendsto.comp hw
  have hy := (lp.lipschitzWith_one_eval ∞ (chartPoint e p)).continuous.continuousAt.tendsto.comp hf
  exact tendsto_nhds_unique (h.congr (fun j ↦ he j p)) hy

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

/-- For the zero-trace problem at order two, it suffices to solve for
globally smooth data and prove a pair of estimates. The resulting
solution is for arbitrary ordinary Hölder data, with no vanishing condition
on the forcing term at time zero. -/
theorem exists_chartHeat_of_smooth
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα' : α ≤ 1)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (A : P → M) {L H : ℝ}
    (hl : ∀ v w : ↥(potentialDomain s e K U (α / 2)), ∀ g : ↥(chartForcing s e K (α / 2)),
      (∀ p, chartHeat A v p - chartHeat A w p = g.val.1 (chartPoint e p)) →
        ‖v - w‖ ≤ L * ‖g‖)
    (hh : ∀ v : ↥(potentialDomain s e K U α), ∀ g : ↥(chartForcing s e K α),
      (∀ p, chartHeat A v p = g.val.1 (chartPoint e p)) → ‖v‖ ≤ H * ‖g‖)
    (hs : ∀ F : X × ℝ → ℝ, ContMDiff (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F →
      ∃ u : ↥(potentialDomain s e K U α), ∀ p : P,
        chartHeat A u p = F ((chartPoint e p).1,p.2.val.1))
    (r : ↥(chartForcing s e K α)) :
    ∃ u : ↥(potentialDomain s e K U α), ∀ p, chartHeat A u p = r.val.1 (chartPoint e p) := by
  obtain ⟨C,f,hb,hf,he⟩ := exists_forcing_approximation hK hc hα hα' r
  have ha (j : ℕ) : ∃ u : ↥(potentialDomain s e K U α),
      ∀ p, chartHeat A u p = (f j).val.1 (chartPoint e p) := by
    obtain ⟨F,hF,hf'⟩ := he j
    obtain ⟨u,hu⟩ := hs F hF
    exact ⟨u,fun p ↦ (hu p).trans (hf' _ (chartPoint e p).2).symm⟩
  exact exists_chartHeat_of_approximation hc hα ho hk A hl hh r f hb hf ha

end KAWA
