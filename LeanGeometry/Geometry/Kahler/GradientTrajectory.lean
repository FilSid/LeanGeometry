module

public import LeanGeometry.Geometry.Kahler.ConeGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Separation.Hausdorff

/-! # Uniqueness of gradient trajectories

The equation can be read in every holomorphic chart meeting the
trajectory. Smoothness gives a local Lipschitz estimate, so equality
at a single time propagates along a connected open interval.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The ordinary real gradient equation in all valid charts. Values
outside the specified time set are immaterial on open intervals. -/
@[expose] def IsGradientCurveOn (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContinuousAt γ t ∧ ∀ e : Chart n X, γ t ∈ e.val.source →
    HasDerivAt (e.val ∘ γ) (hw.chartGradient f e (e.val (γ t))) t

/-- If the velocity is the gradient in one chart, it is the gradient in
every chart through the same point. -/
theorem hasDerivAt_gradient_change (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X)
    (e q : Chart n X) {t : ℝ} (hx : γ t ∈ e.val.source) (hy : γ t ∈ q.val.source)
    (hc : ContinuousAt γ t)
    (hd : HasDerivAt (e.val ∘ γ) (hw.chartGradient f e (e.val (γ t))) t) :
    HasDerivAt (q.val ∘ γ) (hw.chartGradient f q (q.val (γ t))) t := by
  have hz := e.val.map_source hx
  have hq : e.val.symm (e.val (γ t)) ∈ q.val.source := by rwa [e.val.left_inv hx]
  have hD := (chart_change_contDiffAt e q hz hq).differentiableAt (by simp)
  have h := (hD.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hd
  change HasDerivAt _ (fderiv ℂ (q.val ∘ e.val.symm) (e.val (γ t))
    (hw.chartGradient f e (e.val (γ t)))) t at h
  rw [hw.chartGradient_change f e q hz hq,
    e.val.left_inv hx] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hc.eventually (e.val.open_source.eventually_mem hx)] with s hs
  simp only [Function.comp_apply, e.val.left_inv hs]

variable {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {γ δ : ℝ → X} {I J : Set ℝ} {t : ℝ}

theorem IsGradientCurveOn.mono (hγ : hw.IsGradientCurveOn f γ I) (h : J ⊆ I) :
    hw.IsGradientCurveOn f γ J :=
  fun s hs ↦ hγ s (h hs)

/-- Local uniqueness in one common chart needs no separation assumption. -/
theorem IsGradientCurveOn.eventuallyEq (hγ : hw.IsGradientCurveOn f γ I)
    (hδ : hw.IsGradientCurveOn f δ I) (ht : I ∈ 𝓝 t) (he : γ t = δ t) :
    γ =ᶠ[𝓝 t] δ := by
  let e := achart V (γ t)
  have hx : γ t ∈ e.val.source := mem_chart_source _ _
  obtain ⟨K, S, hS, hl⟩ := ((hw.chartGradient_smooth f e
    (e.val.map_source hx)).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  have hd {p : ℝ → X} (hp : hw.IsGradientCurveOn f p I) (heq : γ t = p t) :
      (∀ᶠ u in 𝓝 t, p u ∈ e.val.source) ∧
      ∀ᶠ u in 𝓝 t, HasDerivAt (e.val ∘ p) (hw.chartGradient f e ((e.val ∘ p) u)) u ∧
        (e.val ∘ p) u ∈ S := by
    have hpt := hp t (mem_of_mem_nhds ht)
    have hs : p t ∈ e.val.source := heq ▸ hx
    have h₁ := hpt.1.eventually (e.val.open_source.eventually_mem hs)
    have h₂ : ∀ᶠ u in 𝓝 t, (e.val ∘ p) u ∈ S :=
      (hpt.2 e hs).continuousAt.preimage_mem_nhds (by rw [Function.comp_apply, ← heq]; exact hS)
    exact ⟨h₁, ((eventually_mem_set.mpr ht).and (h₁.and h₂)).mono
      fun u hu ↦ ⟨(hp u hu.1).2 e hu.2.1, hu.2.2⟩⟩
  obtain ⟨h₁, d₁⟩ := hd hγ rfl
  obtain ⟨h₂, d₂⟩ := hd hδ he
  have h : e.val ∘ γ =ᶠ[𝓝 t] e.val ∘ δ := ODE_solution_unique_of_eventually
    (v := fun _ ↦ hw.chartGradient f e) (s := fun _ ↦ S)
    (Eventually.of_forall fun _ ↦ hl) d₁ d₂ (congrArg e.val he)
  filter_upwards [h₁, h₂, h] with u hγu hδu hu
  exact e.val.injOn hγu hδu hu

/-- Trajectories meeting at any common time agree throughout an open
connected interval of definition. -/
theorem IsGradientCurveOn.eqOn [T2Space X] (hγ : hw.IsGradientCurveOn f γ I)
    (hδ : hw.IsGradientCurveOn f δ I) (hI : IsOpen I) (hc : IsPreconnected I)
    (ht : t ∈ I) (he : γ t = δ t) : EqOn γ δ I := by
  let S := {u ∈ I | γ u = δ u}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨hu, heu⟩
    exact (hI.eventually_mem hu).and (hγ.eventuallyEq hδ (hI.mem_nhds hu) heu)
  have hcl : closure S ∩ I ⊆ S := by
    rintro u ⟨hcu, hu⟩
    refine ⟨hu, ?_⟩
    by_contra hne
    have hn := ((hγ u hu).1.ne_iff_eventually_ne (hδ u hu).1).mp hne
    exact (mem_closure_iff_frequently.mp hcu) (hn.mono fun _ h y ↦ h y.2)
  exact fun _ hu ↦ (hc.subset_of_closure_inter_subset hs ⟨t, ht, ht, he⟩ hcl hu).2

end LeanGeometry.Kahler.IsPositiveForm
