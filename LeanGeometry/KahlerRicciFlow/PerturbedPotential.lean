module

public import LeanGeometry.KahlerRicciFlow.ChartForcing
public import LeanGeometry.KahlerRicciFlow.FlowInterval
public import LeanGeometry.KahlerRicciFlow.ScalarLogFlow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import LeanGeometry.KahlerRicciFlow.Normalization
import LeanGeometry.Geometry.Kahler.RicciScale
import Mathlib.Tactic.Module

/-!
# Rescaling, trial data and perturbation in the short-time problem

Tosatti, KAWA §3.3, pp. 14–16. The parabolic order is two for the
potential, zero for the forcing. The inverse theorem applies to the
joint residual and initial trace. The existence of a differentiable
realization with invertible linearization and parabolic regularity
are separate open problems.
-/

public section
namespace KAWA
open Filter Set
open scoped Manifold ContDiff Topology

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

section Inverse

variable {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)} {α : ℝ}
  {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Perturb the forcing while keeping the initial trace fixed. For every
sufficiently small delay the same perturbed input realizes both data, in
any prescribed neighborhood of the trial input. This is the inverse
function step only. -/
theorem perturb_chartForcing {H : X × ℝ → ℝ} {S : ℝ}
    (hH : SmoothScalarFamily (n := n) H S) (hS : 1 < S) (h0 : ∀ x, H (x,0) = 0)
    (hc : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα : 0 < α) (hα' : α < 1)
    {F : E → ↥(chartForcing s e K α) × B} {a : E}
    (ha : ∀ p : X × ↥J, (F a).1.val.1 p = H (p.1,p.2)) (hz : (F a).2 = 0)
    {L : E ≃L[ℝ] ↥(chartForcing s e K α) × B}
    (hd : HasStrictFDerivAt F (L : E →L[ℝ] _) a) {U : Set E} (hU : U ∈ 𝓝 a) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ φ ∈ U, (F φ).2 = 0 ∧
      (∀ p : X × ↥J, (F φ).1.val.1 p = rightTimeShift ε (fun r ↦ H (p.1,r)) p.2) ∧
      ∀ p : X × ↥J, p.2.val ≤ ε → (F φ).1.val.1 p = 0 := by
  obtain ⟨u,hu,v,hv,hl⟩ := hH.exists_chartForcing_shift hc hS h0 hK hα hα'
  have he : F a = (u,0) := Prod.ext
    (LeanGeometry.holderGraph.ext fun p ↦ (ha p).trans (hu p).symm) hz
  have ht : Tendsto (fun ε ↦ (v ε,(0 : B))) (𝓝[>] 0) (𝓝 (F a)) := by
    rw [he]
    exact hl.prodMk_nhds tendsto_const_nhds
  have hm : F '' U ∈ 𝓝 (F a) := by
    rw [← hd.map_nhds_eq_of_equiv]
    exact image_mem_map hU
  filter_upwards [ht hm, self_mem_nhdsWithin] with ε hε heps
  obtain ⟨φ,hφ,hf⟩ := hε
  refine ⟨φ,hφ,?_,?_,?_⟩
  · rw [hf]
  · rw [hf]
    exact hv ε (le_of_lt heps)
  · intro p hp
    rw [hf]
    exact (hv ε (le_of_lt heps) p).trans (ite_eq_left hp)

end Inverse

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)}

/-- Put the entire reference ray on the closed unit interval in the Kähler
locus by a single positive dilation of the original metric. -/
theorem exists_unit_background (h₀ : IsKahler w₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ J, IsKahler (c • w₀ + t • (-ricciForm w₀ h₀)) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (eventually_kahler_variation h₀ (-ricciForm w₀ h₀))
  obtain ⟨r,hr,hrδ⟩ := exists_between hδ
  refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
  intro t ht
  have h : IsKahler (w₀ + (r*t) • (-ricciForm w₀ h₀)) := by
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr.le ht.1)]
    exact (mul_le_of_le_one_right hr.le ht.2).trans_lt hrδ
  simpa only [smul_add, smul_smul, inv_mul_cancel_left₀ hr.ne'] using h.smul (inv_pos.mpr hr)

/-- The actual residual for a dilation of any compact Kähler initial datum
is a Banach norm limit of forcings vanishing on positive time intervals.
The potential and cover are chosen independently of the exponent. -/
theorem exists_trial_chartForcing (h₀ : IsKahler w₀) :
    ∃ (c : ℝ) (hc : 0 < c) (s : Finset X) (e : X → Chart n X) (K : X → Set (Fin n → ℂ)),
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) ∧
      (∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i)) ∧
      ∃ S : ℝ, 1 < S ∧ ∃ ψ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S ∧ ψ 0 = 0 ∧
        let g := fun t : ℝ ↦ c • w₀ + t • (-ricciForm w₀ h₀) + ddC n X (ψ t)
        let Ω := kahlerVolume (c • w₀) (h₀.smul hc)
        let H : X × ℝ → ℝ := fun p ↦ derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 -
          kahlerLog (g p.2) Ω p.1
        (∀ t ∈ Ico 0 S, IsKahler (g t)) ∧ SmoothScalarFamily (n := n) H S ∧
        (∀ x, H (x,0) = 0) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          ∃ u : ↥(chartForcing s e K α), (∀ p : X × ↥J, u.val.1 p = H (p.1,p.2)) ∧
          ∃ v : ℝ → ↥(chartForcing s e K α),
            (∀ ε, 0 ≤ ε → ∀ p : X × ↥J,
              (v ε).val.1 p = rightTimeShift ε (fun r ↦ H (p.1,r)) p.2) ∧
            Tendsto v (𝓝[>] 0) (𝓝 u) := by
  obtain ⟨c,hc,hb⟩ := exists_unit_background h₀
  obtain ⟨s,e,K,hK,hcover⟩ := exists_compact_chart_cover n X
  let Ω := kahlerVolume (c • w₀) (h₀.smul hc)
  have hχ : ricciVolume Ω = -(-ricciForm w₀ h₀) := by
    exact (ricciForm_smul h₀ hc).trans (neg_neg (ricciForm w₀ h₀)).symm
  obtain ⟨S,hS,ht⟩ := exists_trial_potential_past_endpoint zero_lt_one hb Ω hχ
  obtain ⟨ψ,hψ,h0,hpos,_,hH,hj⟩ := ht 2
  have hj0 := hj 0 (Nat.zero_le _)
  simp only [iteratedDerivWithin_zero] at hj0
  exact ⟨c,hc,s,e,K,hK,hcover,S,hS,ψ,hψ,h0,hpos,hH,hj0,
    fun _ hα hα' ↦ hH.exists_chartForcing_shift hcover hS hj0 hK hα hα'⟩

/-- Dilation of the metric requires the same dilation of the time interval.
The equation at the initial boundary is preserved. -/
theorem IsKahlerRicciFlow.dilate {T c : ℝ} {w : ℝ → ↥(closedForms n X)}
    (hw : IsKahlerRicciFlow w₀ w T) (hc : 0 < c) :
    IsKahlerRicciFlow (c • w₀) (fun t ↦ c • w (c⁻¹ * t)) (c * T) := by
  have hm : MapsTo (fun t ↦ c⁻¹ * t) (Ico 0 (c*T)) (Ico 0 T) :=
    fun t ht ↦ ⟨mul_nonneg (inv_pos.mpr hc).le ht.1, (inv_mul_lt_iff₀ hc).mpr ht.2⟩
  obtain ⟨hs,h0,hp,hd⟩ := hw
  refine ⟨smooth_metric_change_time hs (a := fun _ ↦ c) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ contDiffAt_const.mul contDiffAt_id) hm, ?_,
    fun _ ht ↦ (hp _ (hm ht)).smul hc, ?_⟩
  · simp only [mul_zero,h0]
  intro t ht e z hz
  have hg : HasDerivWithinAt (fun r ↦ c⁻¹ * r) c⁻¹ (Ico 0 (c*T)) t := by
    simpa only [mul_one] using
      ((hasDerivAt_id' t).const_mul c⁻¹).hasDerivWithinAt (s := Ico 0 (c*T))
  have h := ((hd _ (hm ht) e z hz).scomp t hg hm).const_smul c
  rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul] at h
  rw [ricciForm_smul (hp _ (hm ht)) hc]
  exact h

/-- A scalar solution on the rescaled interval gives a unique geometric
solution on the corresponding interval for the original initial metric.
No separate positivity hypothesis on the evolving Hessian is needed. -/
theorem solvesKRF_of_dilated_log (g₀ : KahlerMetric n X) {c T : ℝ} (hc : 0 < c)
    (hT : 0 < T) {f : X × ℝ → ℝ} (hf : SmoothScalarFamily (n := n) f T)
    (hz : ∀ x, f (x,0) = 0)
    (hd : ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target →
      HasDerivWithinAt (fun s ↦ f (e.val.symm z,s))
        (Real.log ((n.factorial : ℝ) *
          (metricMatrix (c • g₀.val) e z + t • metricMatrix (-ricciForm g₀.val g₀.property) e z +
            leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ f (e.val.symm y,t))) z)).det.re /
          (kahlerVolume (c • g₀.val) (g₀.property.smul hc)).density e z)) (Ico 0 T) t) :
    ∃! g, SolvesKRF (mul_pos (inv_pos.mpr hc) hT) g₀ g := by
  let Ω := kahlerVolume (c • g₀.val) (g₀.property.smul hc)
  have hχ : ricciVolume Ω = -(-ricciForm g₀.val g₀.property) :=
    (ricciForm_smul g₀.property hc).trans (neg_neg (ricciForm g₀.val g₀.property)).symm
  obtain ⟨w,hw⟩ := (exists_flow_iff_scalar_log (g₀.property.smul hc) hT Ω hχ).mpr
    ⟨f,hf,hz,hd⟩
  have hu := hw.dilate (inv_pos.mpr hc)
  rw [inv_smul_smul₀ hc.ne'] at hu
  let g := fun t : Ico 0 (c⁻¹*T) ↦
    (⟨_,hu.2.2.choose t t.property⟩ : KahlerMetric n X)
  have hg : SolvesKRF (mul_pos (inv_pos.mpr hc) hT) g₀ g :=
    ⟨_,fun _ _ ↦ rfl,hu⟩
  exact ⟨g,hg,fun _ hb ↦ solvesKRF_unique hb hg⟩

end KAWA
