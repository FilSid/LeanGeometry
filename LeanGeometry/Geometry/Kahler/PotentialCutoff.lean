module

public import LeanGeometry.Geometry.Kahler.GradientPairing
import LeanGeometry.Analysis.TransitionBound
import LeanGeometry.Geometry.Kahler.GradientComposition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Linarith

/-! # Smooth cutoff functions for compact sublevels

The derivative factor is common to every gradient pairing. The
transition takes place between R and 2R in the potential variable.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Real Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Smooth decreasing cutoffs of a potential with compact sublevels,
including a uniform derivative bound and vanishing off the shell. -/
theorem IsPositiveForm.exists_potential_cutoffs (hw : IsPositiveForm w)
    (F : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ (χ : FunR) (δ : X → ℝ),
      HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, F x ≤ R → χ x = 1) ∧ (∀ x, 2 * R ≤ F x → χ x = 0) ∧
      (∀ x, 0 ≤ δ x ∧ δ x ≤ C / R ∧ (F x < R ∨ 2 * R < F x → δ x = 0)) ∧
      ∀ (p : FunR) x, hw.gradientPair χ p x = -δ x * hw.gradientPair F p x := by
  obtain ⟨C,hC,hb⟩ := exists_deriv_smoothTransition_bound
  refine ⟨C,hC,fun R hR ↦ ?_⟩
  let g := fun s : ℝ ↦ smoothTransition (2 - s / R)
  have ht : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff (n := ⊤)
  have hg : ContDiff ℝ ∞ g := ht.comp (contDiff_const.sub (contDiff_id.div_const R))
  let χ : FunR := ⟨g ∘ F, hg.comp_contMDiff F.contMDiff⟩
  let δ := fun x ↦ deriv smoothTransition (2 - F x / R) / R
  have hz (x : X) (hx : 2 * R ≤ F x) : χ x = 0 :=
    smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hR).mpr hx))
  refine ⟨χ,δ,?_,fun _ ↦ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,?_,hz,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (hF (2 * R))
    exact fun x hx ↦ le_of_not_gt (fun h ↦ hx (hz x h.le))
  · intro x hx
    have h := (div_le_iff₀ hR).mpr (show F x ≤ 1 * R by simpa using hx)
    exact smoothTransition.one_of_one_le (by linarith only [h])
  · intro x
    refine ⟨div_nonneg (hb _).1 hR.le, div_le_div_of_nonneg_right (hb _).2 hR.le,?_⟩
    rintro (hx|hx)
    · have h := (div_lt_iff₀ hR).mpr (show F x < 1 * R by simpa using hx)
      exact div_eq_zero_iff.mpr (.inl (deriv_smoothTransition_eq_zero_of_one_lt
        (by linarith only [h])))
    have h : 2 - F x / R < 0 := sub_neg.mpr ((lt_div_iff₀ hR).mpr hx)
    have he : smoothTransition =ᶠ[𝓝 (2 - F x / R)] fun _ ↦ 0 :=
      (gt_mem_nhds h).mono fun _ hv ↦ smoothTransition.zero_of_nonpos hv.le
    dsimp only [δ]
    rw [he.deriv_eq,deriv_const,zero_div]
  intro p x
  have hd : HasDerivAt g (-δ x) (F x) := by
    have h := (ht.differentiable (by simp) (2 - F x / R)).hasDerivAt
    simpa only [g,δ,Function.comp_def,mul_neg,← mul_div_assoc,mul_one] using
      h.comp (F x) (((hasDerivAt_id' (F x)).div_const R).const_sub 2)
  exact hw.gradientPair_comp_left F p χ (EventuallyEq.refl _ _) hd

end LeanGeometry.Kahler
