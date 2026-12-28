module

public import LeanGeometry.Geometry.Kahler.ProductSlice
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The compact factor of a complete shrinking product

Restrict the potential to any fixed Euclidean slice. Its gradient is the
projection of the ambient gradient on that slice, so holomorphicity and
the form equation both descend at the original scale.
-/

public section
namespace LeanGeometry.Kahler.IsHolomorphicProduct

open KAWA Filter IsManifold
open scoped Manifold ContDiff Topology

local notation "V(" n ")" => (Fin n → ℂ)
variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
  {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {c : ℝ}

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N] in
private theorem slice_domain (φ : X ≃ₜ V(k) × N) (a : V(k))
    (e : Chart n X) (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) :
    ∀ᶠ y in 𝓝 z, slice φ a (g.val.symm y) ∈ e.val.source :=
  ((continuous_slice φ a).continuousAt.comp (g.val.continuousAt_symm hz)).eventually
    (e.val.open_source.eventually_mem he)

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N] in
private theorem slice_chart (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) (φ : X ≃ₜ V(k) × N) (a : V(k))
    (e : Chart n X) (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) :
    (f ∘ slice φ a) ∘ g.val.symm =ᶠ[𝓝 z]
      (f ∘ e.val.symm) ∘ (e.val ∘ slice φ a ∘ g.val.symm) := by
  filter_upwards [slice_domain φ a e g hz he] with y hy
  simp only [Function.comp_apply, e.val.left_inv hy]

private theorem slice_smooth (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (a : V(k)) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) :
    ContMDiff 𝓘(ℝ, V(m)) 𝓘(ℝ, ℝ) ∞ (f ∘ slice φ a) := by
  let : IsManifold 𝓘(ℝ, V(m)) ∞ N := real_smooth_manifold
  intro x
  let g := achart V(m) x
  have hx : x ∈ g.val.source := mem_chart_source _ _
  let z := g.val x
  have hz : z ∈ g.val.target := g.val.map_source hx
  let e := achart V(n) (slice φ a (g.val.symm z))
  have he : slice φ a (g.val.symm z) ∈ e.val.source := mem_chart_source _ _
  have hh := ((h.slice_contDiffAt hw a e g hz he).restrict_scalars ℝ).of_le
    (m := ∞) (by simp)
  have hlocal := ((smooth_in_chart f e (e.val.map_source he)).comp z hh).congr_of_eventuallyEq
    (slice_chart f φ a e g hz he)
  have hg := subset_maximalAtlas (I := 𝓘(ℝ, V(m))) (n := ∞) g.property
  have hd := contMDiffAt_iff_contDiffAt.mpr hlocal
  apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas hg hx)).congr_of_eventuallyEq
  filter_upwards [g.val.open_source.eventually_mem hx] with y hy
  exact congrArg (f ∘ slice φ a) (g.val.left_inv hy).symm

private theorem slice_gradient (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (hb : IsPositiveForm b) (a : V(k)) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (e : Chart n X) (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) :
    let S := e.val ∘ slice φ a ∘ g.val.symm
    let p := fun y ↦ g.val (φ (e.val.symm y)).2
    hb.chartGradient ⟨f ∘ slice φ a, h.slice_smooth hw a f⟩ g z =
      fderiv ℂ p (S z) (hw.chartGradient f e (S z)) := by
  intro S p
  let F : C^∞⟮𝓘(ℝ, V(m)), N; ℝ⟯ := ⟨f ∘ slice φ a, h.slice_smooth hw a f⟩
  have hs : S z ∈ e.val.target := e.val.map_source he
  have hS := ((h.slice_contDiffAt hw a e g hz he).differentiableAt (by simp)).hasFDerivAt
    |>.restrictScalars ℝ
  have hf := ((smooth_in_chart f e hs).differentiableAt (by simp)).hasFDerivAt
  have hder : fderiv ℝ (F ∘ g.val.symm) z = _ :=
    ((slice_chart f φ a e g hz he).fderiv_eq (𝕜 := ℝ)).trans (hf.comp z hS).fderiv
  have hpair (u : V(m)) : b.val g z ![hb.chartGradient F g z, Complex.I • u] =
      b.val g z ![fderiv ℂ p (S z) (hw.chartGradient f e (S z)), Complex.I • u] := by
    rw [hb.chartGradient_pairing F g hz, ← h.slice_pairing hw a e g hz he,
      map_smul, hw.chartGradient_pairing f e hs, hder]
    rfl
  apply (hb.contraction_invertible g hz).injective
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![Complex.I • (-Complex.I • v 0)] := by
    funext i
    fin_cases i
    simp [smul_smul]
  rw [hv]
  exact hpair _

variable [T3Space X] [T3Space N] [CompactSpace N]

/-- Every compact slice of the product inherits the original scale and
the restricted potential. No shrinker equation on the factor is assumed. -/
theorem shrinker_slice (h : IsHolomorphicProduct w b σ φ)
    (hs : IsKahlerRicciShrinker w f c) (hb : IsPositiveForm b) (a : V(k)) :
    ∃ F : C^∞⟮𝓘(ℝ, V(m)), N; ℝ⟯, (∀ y, F y = f (slice φ a y)) ∧
      IsKahlerRicciShrinker b F c := by
  let F : C^∞⟮𝓘(ℝ, V(m)), N; ℝ⟯ := ⟨f ∘ slice φ a, h.slice_smooth hs.positive a f⟩
  refine ⟨F, fun y ↦ rfl, hb, isCompleteMetric_of_compact hb, hs.scale_pos, ?_, ?_⟩
  · intro g z hz
    let e := achart V(n) (slice φ a (g.val.symm z))
    have he : slice φ a (g.val.symm z) ∈ e.val.source := mem_chart_source _ _
    let S := e.val ∘ slice φ a ∘ g.val.symm
    have ht : S z ∈ e.val.target := e.val.map_source he
    have hg : (φ (e.val.symm (S z))).2 ∈ g.val.source := by
      simp only [S, Function.comp_apply]
      rw [e.val.left_inv he, slice, φ.apply_symm_apply]
      exact g.val.map_target hz
    have hS := h.slice_contDiffAt hs.positive a e g hz he
    have hp := h.snd_contDiffAt e g ht hg
    have hd := (hp.fderiv_right (m := ω) (by simp)).clm_apply (hs.holomorphic e _ ht)
    apply (hd.comp z hS).congr_of_eventuallyEq
    filter_upwards [g.val.open_target.eventually_mem hz, slice_domain φ a e g hz he] with y hy hy'
    exact h.slice_gradient hs.positive hb a f e g hy hy'
  · apply closedForm_ext
    intro g z hz
    let e := achart V(n) (slice φ a (g.val.symm z))
    have he : slice φ a (g.val.symm z) ∈ e.val.source := mem_chart_source _ _
    let S := e.val ∘ slice φ a ∘ g.val.symm
    have ht : S z ∈ e.val.target := e.val.map_source he
    have hS := (h.slice_contDiffAt hs.positive a e g hz he).of_le (m := 2) (by simp)
    have hf := (smooth_in_chart f e ht).of_le (m := 2) (by simp)
    have hdd := localDDC_congr (slice_chart f φ a e g hz he)
    change localDDC (F ∘ g.val.symm) z = localDDC ((f ∘ e.val.symm) ∘ S) z at hdd
    unfold localDDC at hdd
    refine ContinuousAlternatingMap.ext fun p ↦ ?_
    have hvec : p = ![p 0,p 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
    generalize p 0 = u
    generalize p 1 = v
    have heq := congrArg (fun η : ↥(closedForms n X) ↦
      η.val e (S z) ![fderiv ℂ S z u, fderiv ℂ S z v]) hs.equation
    change hs.positive.ricci.val e (S z) ![fderiv ℂ S z u, fderiv ℂ S z v] +
      (ddC n X f).val e (S z) ![fderiv ℂ S z u, fderiv ℂ S z v] =
      c * w.val e (S z) ![fderiv ℂ S z u, fderiv ℂ S z v] at heq
    change hb.ricci.val g z ![u,v] + (ddC m N F).val g z ![u,v] = c * b.val g z ![u,v]
    rw [h.slice_ricci hs.positive hb a e g hz he, h.slice_pairing hs.positive a e g hz he,
      h.snd_slice hs.positive a e g hz he, ddC_apply f e ht] at heq
    rw [ddC_apply F g hz, hdd, extDeriv_dC_comp_complex hf hS u v]
    exact heq

end LeanGeometry.Kahler.IsHolomorphicProduct
