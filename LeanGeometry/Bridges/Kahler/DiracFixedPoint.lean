module

public import LeanGeometry.Bridges.Kahler.DiracCyclic
import LeanGeometry.Bridges.Kahler.DiracDenseRange
import LeanGeometry.Bridges.Kahler.DiracRellichCompact
import LeanGeometry.Geometry.Kahler.DiracBochnerPartial
import LeanGeometry.Geometry.Kahler.DiracLogChange
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The compact cyclic obstruction from a weighted Ricci form

The weighted Dirac argument applies when `Ric + ddᶜ f = a • ω` for `0 < a`.
On a compact connected manifold a holomorphic isometry preserves `f`, since
its pullback has the same complex Hessian and the same maximum value.
-/

public section

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix PolySection Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "IR(" n ")" => 𝓘(ℝ, V(n))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)} {f : C^∞⟮IR(n), X; ℝ⟯} {a : ℝ}
    {E : X ≃ₜ X}

/-- A holomorphic isometry of a compact connected Kähler manifold preserves
any potential whose weighted Ricci form is proportional to the Kähler form. -/
theorem potential_comp_eq_of_ricci_add_ddC_eq [CompactSpace X] [PreconnectedSpace X]
    (hw : IsPositiveForm w) (hRic : hw.ricci + ddC n X f = a • w)
    (hE : ContMDiff I(n) I(n) ω E)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ u v, w.val e z ![u, v] =
        w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v]) :
    ∀ x, f (E x) = f x := by
  let : IsManifold IR(n) ∞ X := real_smooth_manifold
  have hEr : ContMDiff IR(n) IR(n) ∞ E := by
    intro x
    have h := hE x
    rw [contMDiffAt_iff, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h ⊢
    exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩
  let g : C^∞⟮IR(n), X; ℝ⟯ := ⟨f ∘ E, f.contMDiff.comp hEr⟩
  have hdd : ddC n X g = ddC n X f := by
    apply closedForm_ext
    intro e z hz
    let q := achart V(n) (E (e.val.symm z))
    have hq : E (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
    let H := q.val ∘ E ∘ e.val.symm
    let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ H y).toLinearMap
    have ht : H z ∈ q.val.target := q.val.map_source hq
    obtain ⟨hH, hJ, _, hL⟩ := hw.chartLogWeight_isometry (b := w) (f := g) (g := f)
      (F := E) e q hz hq E.continuous.continuousAt (fun _ ↦ rfl) (hi e q)
    have hH₂ : ContDiffAt ℂ 2 H z := hH.of_le (by simp)
    have hdet : ContDiffAt ℂ ω (fun y ↦ (J y).det) z := by
      have hD : ContDiffAt ℂ ω (fderiv ℂ H) z := hH.fderiv_right (m := ω) (by simp)
      simp only [Matrix.det_apply']
      refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ ?_)
      exact contDiffAt_pi.mp (hD.clm_apply (contDiffAt_const (c := Pi.single i 1))) (σ i)
    have hne : (J z).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hJ).ne_zero
    have hL₂ : ContDiffAt ℝ 2 (chartLogWeight w f q) (H z) :=
      (hw.chartLogWeight_smooth f q ht).of_le (by simp)
    have hchange : localDDC (chartLogWeight w g e) z =
        localDDC (chartLogWeight w f q ∘ H) z := by
      change chartLogWeight w g e =ᶠ[𝓝 z]
        (chartLogWeight w f q ∘ H) + (fun y ↦ Real.log (Complex.normSq (J y).det)) at hL
      rw [localDDC_congr hL]
      unfold localDDC
      rw [extDeriv_dC_add (hL₂.comp z (hH₂.restrict_scalars ℝ))
        ((contDiffAt_log_normSq hdet hne).of_le (by simp)),
        extDeriv_dC_log_normSq_zero hdet hne, add_zero]
    have hfq := hw.localDDC_chartLogWeight f q ht
    have hfe := hw.localDDC_chartLogWeight f e hz
    rw [hRic] at hfq hfe
    have hEq : localDDC (chartLogWeight w g e) z = localDDC (chartLogWeight w f e) z := by
      rw [hchange, hfe]
      refine ContinuousAlternatingMap.ext fun p ↦ ?_
      have hp : p = ![p 0, p 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hp]
      exact (extDeriv_dC_comp_complex hL₂ hH₂ (p 0) (p 1)).trans (by
        change localDDC (chartLogWeight w f q) (H z)
          ![fderiv ℂ H z (p 0), fderiv ℂ H z (p 1)] = _
        rw [hfq]
        change -(a * w.val q (H z) ![fderiv ℂ H z (p 0), fderiv ℂ H z (p 1)]) =
          -(a * w.val e z ![p 0, p 1])
        rw [(hi e q z hz hq).2])
    rw [hw.localDDC_chartLogWeight g e hz, hw.localDDC_chartLogWeight f e hz] at hEq
    exact add_left_cancel (neg_injective hEq)
  obtain ⟨c, hc⟩ := potential_unique g f hdd
  change ∀ x, f (E x) = f x + c at hc
  intro x
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ _⟩
    f.contMDiff.continuous.continuousOn
  have h₁ : f (E m) ≤ f m := hm (mem_univ _)
  have h₂ : f (E.symm m) ≤ f m := hm (mem_univ _)
  rw [hc m] at h₁
  have h₃ := hc (E.symm m)
  rw [E.apply_symm_apply] at h₃
  have hc₀ : c = 0 := by linarith
  simpa only [hc₀, add_zero] using hc x

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- A nontrivial finite cyclic group of holomorphic isometries preserving a
positive weighted Ricci potential cannot act freely. -/
theorem not_free_of_ricci_add_ddC_eq_of_preserves_potential (hw : IsPositiveForm w)
    (ha : 0 < a) (hRic : hw.ricci + ddC n X f = a • w) (hp : 1 < orderOf E)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ u v, w.val e z ![u, v] =
        w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v]) :
    ¬ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ x, (E ^ i) x ≠ x) := by
  intro hfree
  exact false_of_free_action hw f hp hfree hE hEi hf hi
    (denseRange_gradeDirac_of_ricci_add_ddC_eq hw ha hRic)
    (totallyBounded_gradeDirac_unit_graph_ball_of_ricci_add_ddC_eq hw ha.le hRic 0)
    (exists_even_coercivity_of_ricci_add_ddC_eq hw ha hRic)

/-- A nontrivial finite cyclic group of holomorphic isometries of a compact
connected Kähler manifold with `Ric + ddᶜ f = a • ω` and `0 < a` has a
nonidentity element with a fixed point. -/
theorem not_free_of_ricci_add_ddC_eq (hw : IsPositiveForm w)
    (ha : 0 < a) (hRic : hw.ricci + ddC n X f = a • w) (hp : 1 < orderOf E)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ u v, w.val e z ![u, v] =
        w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v]) :
    ¬ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ x, (E ^ i) x ≠ x) :=
  hw.not_free_of_ricci_add_ddC_eq_of_preserves_potential ha hRic hp hE hEi
    (hw.potential_comp_eq_of_ricci_add_ddC_eq hRic hE hi) hi

end LeanGeometry.Kahler.IsPositiveForm
