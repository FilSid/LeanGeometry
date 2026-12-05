module

public import LeanGeometry.Ilmanen1995.CoareaDensity
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Coordinate invariance of slice length

The arclength measure of a sheet is given by the speed of its parametrization.
The one-dimensional change-of-variables formula identifies the pushforwards
on any measurable overlap of two compatible parametrizations.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

section Reparametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Change variables in the arclength density of a parametrized curve on a
measurable set. Nearby equality of the two parametrizations suffices at
each point where the change of coordinate is used. -/
public theorem lintegral_curve_length_reparam (γ₁ γ₂ : ℝ → E) {S : Set ℝ}
    (hS : MeasurableSet S) (φ : ℝ → ℝ) (hφ : InjOn φ S)
    (hDiff : ∀ x ∈ S, DifferentiableAt ℝ φ x)
    (hCurve : ∀ x ∈ S, DifferentiableAt ℝ γ₂ (φ x))
    (hCompat : ∀ x ∈ S, γ₁ =ᶠ[𝓝 x] γ₂ ∘ φ) :
    (∫⁻ x in S, ENNReal.ofReal ‖deriv γ₁ x‖) =
      ∫⁻ y in φ '' S, ENNReal.ofReal ‖deriv γ₂ y‖ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun x hx ↦ (hDiff x hx).hasFDerivAt.hasFDerivWithinAt) hφ]
  apply setLIntegral_congr_fun hS
  intro x hx
  dsimp only
  rw [(hCompat x hx).deriv_eq, ((hCurve x hx).hasDerivAt.scomp x (hDiff x hx).hasDerivAt).deriv, norm_smul,
    Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  change _ = ENNReal.ofReal |(fderiv ℝ φ x).toLinearMap.det| * _
  rw [LinearMap.det_ring]
  rfl

/-- Compatible coordinate parametrizations give the same pushforward of the
speed density on any measurable overlap. The maps `p₁` and `p₂` return the
material points and the curves `γ₁` and `γ₂` their immersed positions. -/
public theorem map_withDensity_curve_length_reparam {M : Type*} [MeasurableSpace M]
    {p₁ p₂ : ℝ → M} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (γ₁ γ₂ : ℝ → E) {S T : Set ℝ} (hS : MeasurableSet S)
    (φ : ℝ → ℝ) (hφ : InjOn φ S) (hImage : φ '' S = T)
    (hDiff : ∀ x ∈ S, DifferentiableAt ℝ φ x)
    (hCurve : ∀ x ∈ S, DifferentiableAt ℝ γ₂ (φ x))
    (hCompat : ∀ x ∈ S, γ₁ =ᶠ[𝓝 x] γ₂ ∘ φ)
    (hChart : ∀ x ∈ S, p₁ x = p₂ (φ x)) :
    ((volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal ‖deriv γ₁ x‖)).map p₁ =
      ((volume.restrict T).withDensity (fun y ↦ ENNReal.ofReal ‖deriv γ₂ y‖)).map p₂ := by
  ext B hB
  rw [Measure.map_apply hp₁ hB, Measure.map_apply hp₂ hB, withDensity_apply _ (hp₁ hB),
    withDensity_apply _ (hp₂ hB), Measure.restrict_restrict (hp₁ hB),
    Measure.restrict_restrict (hp₂ hB)]
  have hImageB : φ '' (p₁ ⁻¹' B ∩ S) = p₂ ⁻¹' B ∩ T := by
    rw [← hImage]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      refine ⟨?_, mem_image_of_mem φ hxS⟩
      change p₂ (φ x) ∈ B
      rwa [← hChart x hxS]
    · rintro ⟨hy, x, hxS, rfl⟩
      refine mem_image_of_mem φ ⟨?_, hxS⟩
      change p₁ x ∈ B
      rwa [hChart x hxS]
  rw [← hImageB]
  exact lintegral_curve_length_reparam γ₁ γ₂ ((hp₁ hB).inter hS) φ
    (hφ.mono inter_subset_right) (fun x hx ↦ hDiff x hx.2) (fun x hx ↦ hCurve x hx.2)
    (fun x hx ↦ hCompat x hx.2)

/-- Differentiating a product chart with its first coordinate fixed gives its
second coordinate vector. -/
public theorem deriv_prod_fixed_fst (F : ℝ × ℝ → E) {u s : ℝ}
    (hF : DifferentiableAt ℝ F (u, s)) :
    deriv (fun x ↦ F (u, x)) s = fderiv ℝ F (u, s) (0, 1) := by
  have hs : HasDerivAt (fun x : ℝ ↦ (u, x)) (0, 1) s :=
    (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
  exact (hF.hasFDerivAt.comp_hasDerivAt s hs).deriv

end Reparametrization

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace M]

private theorem withDensity_coareaSliceDensity_eq {F : ℝ × ℝ → E} {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hF : ContDiffOn ℝ 1 F V) (u : ℝ) :
    (volume.withDensity (fun s ↦ coareaSliceDensity F V (u, s))) =
      ((volume : Measure ℝ).restrict {s | (u, s) ∈ V}).withDensity
        (fun s ↦ ENNReal.ofReal ‖deriv (fun z ↦ F (u, z)) s‖) := by
  let S := {s | (u, s) ∈ V}
  have hS : MeasurableSet S := measurable_prodMk_left hV.measurableSet
  have hDensity : (fun s ↦ coareaSliceDensity F V (u, s)) =
      S.indicator (fun s ↦ ENNReal.ofReal ‖fderiv ℝ F (u, s) (0, 1)‖) := rfl
  rw [hDensity, withDensity_indicator hS]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hS] with s hs
  have hSpeed := deriv_prod_fixed_fst F (u := u) (s := s)
    ((hF.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hs))
  exact congrArg (fun x : E ↦ ENNReal.ofReal ‖x‖) hSpeed.symm

/-- A transition between product coordinates that fixes the first coordinate
preserves the arclength pushforward on every slice of its domain. Both
parametrizations may be extended arbitrarily off the respective open sets. -/
public theorem map_withDensity_coareaSliceDensity_transition
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hSmooth : ContDiffOn ℝ 1 e e.source)
    (hFirst : EqOn (Prod.fst ∘ e) Prod.fst e.source)
    {p₁ p₂ : ℝ × ℝ → M} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hChart : EqOn p₁ (p₂ ∘ e) e.source)
    (F₁ F₂ : ℝ × ℝ → E)
    (hF₁ : ContDiffOn ℝ 1 F₁ e.source) (hF₂ : ContDiffOn ℝ 1 F₂ e.target)
    (hF : EqOn F₁ (F₂ ∘ e) e.source)
    (u : ℝ) :
    (volume.withDensity (fun s ↦ coareaSliceDensity F₁ e.source (u, s))).map (fun s ↦ p₁ (u, s)) =
      (volume.withDensity (fun s ↦ coareaSliceDensity F₂ e.target (u, s))).map (fun s ↦ p₂ (u, s)) := by
  rw [withDensity_coareaSliceDensity_eq e.open_source hF₁,
    withDensity_coareaSliceDensity_eq e.open_target hF₂]
  let S := {s | (u, s) ∈ e.source}
  let T := {s | (u, s) ∈ e.target}
  let φ (s : ℝ) := (e (u, s)).2
  have hS : IsOpen S := e.open_source.preimage (continuous_const.prodMk continuous_id)
  have hE (s : ℝ) (hs : s ∈ S) : e (u, s) = (u, φ s) := Prod.ext (hFirst hs) rfl
  have hφ : InjOn φ S := by
    intro s hs t ht h
    have hPairs : e (u, s) = e (u, t) := by rw [hE s hs, hE t ht, h]
    exact congrArg Prod.snd (e.injOn hs ht hPairs)
  have hST : φ '' S = T := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      change (u, φ s) ∈ e.target
      rw [← hE s hs]
      exact e.map_source hs
    · intro ht
      let z := e.symm (u, t)
      have hz : z ∈ e.source := e.map_target ht
      have hez : e z = (u, t) := e.right_inv ht
      have hzFirst : z.1 = u := (hFirst hz).symm.trans (congrArg Prod.fst hez)
      have hPair : (u, z.2) = z := Prod.ext hzFirst.symm rfl
      refine ⟨z.2, ?_, ?_⟩
      · change (u, z.2) ∈ e.source
        rwa [hPair]
      · change (e (u, z.2)).2 = t
        rw [hPair, hez]
  have hInsert (s : ℝ) : DifferentiableAt ℝ (fun t : ℝ ↦ (u, t)) s :=
    ((hasDerivAt_const s u).prodMk (hasDerivAt_id s)).differentiableAt
  have hφDiff (s : ℝ) (hs : s ∈ S) : DifferentiableAt ℝ φ s := by
    have hE' := (hSmooth.differentiableOn one_ne_zero).differentiableAt (e.open_source.mem_nhds hs)
    exact hE'.snd.comp s (hInsert s)
  have hF₂Diff (s : ℝ) (hs : s ∈ S) :
      DifferentiableAt ℝ (fun t ↦ F₂ (u, t)) (φ s) := by
    have ht : φ s ∈ T := hST ▸ mem_image_of_mem φ hs
    exact ((hF₂.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds ht)).comp _
      (hInsert (φ s))
  refine map_withDensity_curve_length_reparam
    (hp₁.comp measurable_prodMk_left) (hp₂.comp measurable_prodMk_left)
    (fun s ↦ F₁ (u, s)) (fun s ↦ F₂ (u, s)) hS.measurableSet φ hφ hST hφDiff hF₂Diff ?_ ?_
  · intro s hs
    filter_upwards [hS.mem_nhds hs] with t ht
    exact (hF ht).trans (congrArg F₂ (hE t ht))
  · intro s hs
    exact (hChart hs).trans (congrArg p₂ (hE s hs))

private theorem restrict_map_coareaSliceDensity (p : ℝ × ℝ → M) (hp : Measurable p)
    (F : ℝ × ℝ → E) (V : Set (ℝ × ℝ)) {O : Set M} (hO : MeasurableSet O) (u : ℝ) :
    ((volume.withDensity (fun s ↦ coareaSliceDensity F V (u, s))).map (fun s ↦ p (u, s))).restrict O =
      (volume.withDensity (fun s ↦ coareaSliceDensity F (V ∩ p ⁻¹' O) (u, s))).map
        (fun s ↦ p (u, s)) := by
  have hc : Measurable (fun s : ℝ ↦ p (u, s)) := hp.comp measurable_prodMk_left
  rw [Measure.restrict_map hc hO, restrict_withDensity (hc hO), ← withDensity_indicator (hc hO)]
  congr 1
  apply congrArg (fun d : ℝ → ℝ≥0∞ ↦ volume.withDensity d)
  funext s
  by_cases hs : p (u, s) ∈ O
  · have hs' : s ∈ (fun s : ℝ ↦ p (u, s)) ⁻¹' O := hs
    rw [indicator_of_mem hs']
    by_cases hv : (u, s) ∈ V
    · simp only [coareaSliceDensity, indicator_of_mem hv, indicator_of_mem
        (show (u, s) ∈ V ∩ p ⁻¹' O from ⟨hv, hs⟩)]
    · simp only [coareaSliceDensity, indicator_of_notMem hv, indicator_of_notMem
        (show (u, s) ∉ V ∩ p ⁻¹' O from fun h ↦ hv h.1)]
  · have hs' : s ∉ (fun s : ℝ ↦ p (u, s)) ⁻¹' O := hs
    rw [indicator_of_notMem hs']
    simp only [coareaSliceDensity, indicator_of_notMem
      (show (u, s) ∉ V ∩ p ⁻¹' O from fun h ↦ hs h.2)]

/-- Two product charts for the same scalar function give identical restrictions
of their intrinsic slice measures on the material overlap. Only the
transition between the product charts needs a differentiable structure. -/
public theorem restrict_slice_length_eq_of_material_chart_overlap
    [TopologicalSpace M] [OpensMeasurableSpace M]
    (e₁ e₂ : OpenPartialHomeomorph M (ℝ × ℝ))
    (he : ContDiffOn ℝ 1 (e₁.symm.trans e₂) (e₁.symm.trans e₂).source)
    {f : M → ℝ}
    (hFirst₁ : EqOn (Prod.fst ∘ e₁) f e₁.source)
    (hFirst₂ : EqOn (Prod.fst ∘ e₂) f e₂.source)
    {p₁ p₂ : ℝ × ℝ → M} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hInv₁ : EqOn p₁ e₁.symm e₁.target) (hInv₂ : EqOn p₂ e₂.symm e₂.target)
    (F : M → E)
    (hF₁ : ContDiffOn ℝ 1 (F ∘ p₁) e₁.target) (hF₂ : ContDiffOn ℝ 1 (F ∘ p₂) e₂.target)
    (u : ℝ) :
    ((volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p₁) e₁.target (u, s))).map
        (fun s ↦ p₁ (u, s))).restrict (e₁.source ∩ e₂.source) =
      ((volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p₂) e₂.target (u, s))).map
        (fun s ↦ p₂ (u, s))).restrict (e₁.source ∩ e₂.source) := by
  let O := e₁.source ∩ e₂.source
  have hO : MeasurableSet O := (e₁.open_source.inter e₂.open_source).measurableSet
  rw [restrict_map_coareaSliceDensity p₁ hp₁ _ _ hO, restrict_map_coareaSliceDensity p₂ hp₂ _ _ hO]
  let e := e₁.symm.trans e₂
  have hSrc : e₁.target ∩ p₁ ⁻¹' O = e.source := by
    change _ = (e₁.symm.trans e₂).source
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    ext z
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      change e₁.symm z ∈ e₂.source
      rw [← hInv₁ hz]
      exact h.2
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      change p₁ z ∈ O
      rw [hInv₁ hz]
      exact ⟨e₁.map_target hz, h⟩
  have hTgt : e₂.target ∩ p₂ ⁻¹' O = e.target := by
    change _ = (e₁.symm.trans e₂).target
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target]
    ext z
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      change e₂.symm z ∈ e₁.source
      rw [← hInv₂ hz]
      exact h.1
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      change p₂ z ∈ O
      rw [hInv₂ hz]
      exact ⟨h, e₂.map_target hz⟩
  rw [hSrc, hTgt]
  have hS : e.source = e₁.target ∩ e₁.symm ⁻¹' e₂.source := e₁.symm.trans_source e₂
  have hT : e.target = e₂.target ∩ e₂.symm ⁻¹' e₁.source := e₁.symm.trans_target e₂
  have hFirst : EqOn (Prod.fst ∘ e) Prod.fst e.source := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hS ▸ hz
    exact (hFirst₂ hz₂).trans ((hFirst₁ (e₁.map_target hz₁)).symm.trans
      (congrArg Prod.fst (e₁.right_inv hz₁)))
  have hParam : EqOn p₁ (p₂ ∘ e) e.source := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hS ▸ hz
    calc
      p₁ z = e₁.symm z := hInv₁ hz₁
      _ = e₂.symm (e₂ (e₁.symm z)) := (e₂.left_inv hz₂).symm
      _ = p₂ (e z) := (hInv₂ (e₂.map_source hz₂)).symm
  exact map_withDensity_coareaSliceDensity_transition e he hFirst hp₁ hp₂ hParam
    (F ∘ p₁) (F ∘ p₂) (hF₁.mono fun z hz ↦ (hS ▸ hz).1)
    (hF₂.mono fun z hz ↦ (hT ▸ hz).1) (fun z hz ↦ congrArg F (hParam hz)) u

/-- The material overlap formula when both charts are changes of coordinates
of an open set in the plane. -/
public theorem restrict_slice_length_eq_of_regular_chart_overlap
    (e₁ e₂ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he₁ : ContDiffOn ℝ 1 e₁.symm e₁.target) (he₂ : ContDiffOn ℝ 1 e₂ e₂.source)
    {f : ℝ × ℝ → ℝ}
    (hFirst₁ : EqOn (Prod.fst ∘ e₁) f e₁.source)
    (hFirst₂ : EqOn (Prod.fst ∘ e₂) f e₂.source)
    {p₁ p₂ : ℝ × ℝ → ℝ × ℝ} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hInv₁ : EqOn p₁ e₁.symm e₁.target) (hInv₂ : EqOn p₂ e₂.symm e₂.target)
    (F : ℝ × ℝ → E)
    (hF₁ : ContDiffOn ℝ 1 (F ∘ p₁) e₁.target) (hF₂ : ContDiffOn ℝ 1 (F ∘ p₂) e₂.target)
    (u : ℝ) :
    ((volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p₁) e₁.target (u, s))).map
        (fun s ↦ p₁ (u, s))).restrict (e₁.source ∩ e₂.source) =
      ((volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p₂) e₂.target (u, s))).map
        (fun s ↦ p₂ (u, s))).restrict (e₁.source ∩ e₂.source) := by
  refine restrict_slice_length_eq_of_material_chart_overlap e₁ e₂ ?_ hFirst₁ hFirst₂ hp₁ hp₂
    hInv₁ hInv₂ F hF₁ hF₂ u
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  change ContDiffOn ℝ 1 (e₂ ∘ e₁.symm) _
  exact he₂.comp (he₁.mono inter_subset_left) inter_subset_right

end LeanGeometry.Ilmanen1995
