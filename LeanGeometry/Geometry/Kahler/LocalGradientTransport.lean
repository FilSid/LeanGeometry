module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # The local gradient curve and its complex linearized equation

We solve one autonomous equation on the product of the chart model and
its complex endomorphisms. All initial tangent vectors then share one
time interval. Only local regularity of the field is used.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set
open scoped Manifold ContDiff Topology

private theorem local_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {A : E → E} {s : Set E} {z : E} (hs : s ∈ 𝓝 z)
    (ha : ContDiffAt ℂ ω A z) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (γ : ℝ → E) (T : ℝ → E →L[ℂ] E),
      γ 0 = z ∧ T 0 = ContinuousLinearMap.id ℂ E ∧ ∀ t ∈ Ioo (-ε) ε,
        γ t ∈ s ∧ HasDerivAt γ (A (γ t)) t ∧
        ∀ v, HasDerivAt (fun u ↦ T u v) (fderiv ℝ A (γ t) (T t v)) t := by
  let p : E × (E →L[ℂ] E) := (z, ContinuousLinearMap.id ℂ E)
  let F := fun q : E × (E →L[ℂ] E) ↦ (A q.1, (fderiv ℂ A q.1).comp q.2)
  have hA : ContDiffAt ℂ 1 (A ∘ Prod.fst) p := (ha.of_le (by simp)).comp p contDiffAt_fst
  have hD : ContDiffAt ℂ 1 (fderiv ℂ A ∘ Prod.fst) p :=
    (ha.fderiv_right (m := 1) (by simp)).comp p contDiffAt_fst
  have hF : ContDiffAt ℝ 1 F p :=
    (hA.prodMk (hD.clm_comp contDiffAt_snd)).restrict_scalars ℝ
  obtain ⟨β, hβ, δ, hδ, hd⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  rw [zero_sub, zero_add] at hd
  let γ (t : ℝ) := (β t).1
  let T (t : ℝ) := (β t).2
  have hγ : γ 0 = z := congrArg Prod.fst hβ
  have ht : Tendsto γ (𝓝 0) (𝓝 z) := by
    have hc : ContinuousAt γ 0 :=
      (hd 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).continuousAt.fst
    exact hγ ▸ hc.tendsto
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-δ) δ ∧ γ t ∈ s ∧ ContDiffAt ℂ ω A (γ t) :=
    (eventually_mem_set.mpr (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)).and
      ((ht.eventually (eventually_mem_set.mpr hs)).and (ht.eventually (ha.eventually (by simp))))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp hn
  rw [Real.ball_zero_eq_Ioo] at hb
  refine ⟨ε, hε, γ, T, hγ, congrArg Prod.snd hβ, ?_⟩
  intro t h
  obtain ⟨htδ, hts, htA⟩ := hb t h
  have hdγ : HasDerivAt γ (A (γ t)) t :=
    (ContinuousLinearMap.fst ℝ E (E →L[ℂ] E)).hasFDerivAt.comp_hasDerivAt t (hd t htδ)
  have hdT : HasDerivAt T ((fderiv ℂ A (γ t)).comp (T t)) t :=
    (ContinuousLinearMap.snd ℝ E (E →L[ℂ] E)).hasFDerivAt.comp_hasDerivAt t (hd t htδ)
  refine ⟨hts, hdγ, fun v ↦ ?_⟩
  rw [(htA.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  exact ((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hdT

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Starting from a point and the identity, solve the gradient equation
and the variational equation in the same chart. The latter uses the real
derivative of the gradient, and the solution acts complex linearly. -/
theorem exists_local_gradient_transport (hw : IsPositiveForm w) (f : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (ha : ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (γ : ℝ → V) (T : ℝ → V →L[ℂ] V),
      γ 0 = z ∧ T 0 = ContinuousLinearMap.id ℂ V ∧ ∀ t ∈ Ioo (-ε) ε,
        γ t ∈ e.val.target ∧ HasDerivAt γ (hw.chartGradient f e (γ t)) t ∧
        ∀ v, HasDerivAt (fun s ↦ T s v) (fderiv ℝ (hw.chartGradient f e) (γ t) (T t v)) t :=
  local_transport (e.val.open_target.mem_nhds hz) ha

end LeanGeometry.Kahler.IsPositiveForm
