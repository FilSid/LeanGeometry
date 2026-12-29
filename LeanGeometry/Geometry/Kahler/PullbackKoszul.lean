module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The Koszul expression of a pullback on a vertical vector

For the submersion step of Xu–Zhang Theorem 1.2, the horizontal part of
the metric is a pullback which can be degenerate. Its Koszul expression
vanishes on a vertical test vector without raising an index.
-/

public section
namespace LeanGeometry.Kahler

open Filter
open scoped Topology

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The first variation of a pulled-back bilinear form, allowing vector
values. The two arguments of the form contribute separate Hessian terms. -/
theorem fderiv_apply_apply_of_pullback {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {g : A → A →L[ℝ] A →L[ℝ] C} {k : B → B →L[ℝ] B →L[ℝ] C} {F : A → B} {y : A}
    (hg : DifferentiableAt ℝ g y) (hk : DifferentiableAt ℝ k (F y))
    (hf : DifferentiableAt ℝ F y) (hd : DifferentiableAt ℝ (fderiv ℝ F) y)
    (hp : ∀ᶠ x in 𝓝 y, ∀ u v, g x u v = k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (w u v : A) :
    fderiv ℝ g y w u v =
      k (F y) (fderiv ℝ F y u) (fderiv ℝ (fderiv ℝ F) y w v) +
      (k (F y) (fderiv ℝ (fderiv ℝ F) y w u) (fderiv ℝ F y v) +
        fderiv ℝ k (F y) (fderiv ℝ F y w) (fderiv ℝ F y u) (fderiv ℝ F y v)) := by
  have he : (fun x ↦ g x u v) =ᶠ[𝓝 y]
      fun x ↦ (k ∘ F) x (fderiv ℝ F x u) (fderiv ℝ F x v) := hp.mono fun _ h ↦ h u v
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) w
  have hu := differentiableAt_const (𝕜 := ℝ) (x := y) u
  have hv := differentiableAt_const (𝕜 := ℝ) (x := y) v
  rw [fderiv_clm_apply (hg.clm_apply hu) hv, fderiv_clm_apply hg hu,
    fderiv_clm_apply ((hk.comp y hf).clm_apply (hd.clm_apply hu)) (hd.clm_apply hv),
    fderiv_clm_apply (hk.comp y hf) (hd.clm_apply hu), fderiv_comp y hk hf,
    fderiv_clm_apply hd hu, fderiv_clm_apply hd hv] at h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, add_apply, fderiv_const_apply, zero_apply, map_zero, zero_add] using h

/-- The Koszul expression of a pullback vanishes in any vertical test direction.
Symmetry of the target form is needed only at the image point. -/
theorem koszul_eq_zero_of_pullback
    {g : A → A →L[ℝ] A →L[ℝ] ℝ} {k : B → B →L[ℝ] B →L[ℝ] ℝ} {F : A → B} {y : A}
    (hg : DifferentiableAt ℝ g y) (hk : DifferentiableAt ℝ k (F y))
    (hs : ∀ u v, k (F y) u v = k (F y) v u) (hf : ContDiffAt ℝ 2 F y)
    (hp : ∀ᶠ x in 𝓝 y, ∀ u v, g x u v = k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (u v t : A) (ht : fderiv ℝ F y t = 0) :
    fderiv ℝ g y u t v + fderiv ℝ g y v t u - fderiv ℝ g y t u v = 0 := by
  have h := fderiv_apply_apply_of_pullback hg hk (hf.differentiableAt two_ne_zero)
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt_one hp
  have hsym := hf.isSymmSndFDerivAt (by simp)
  simp only [h, ht, map_zero, zero_apply, zero_add, add_zero]
  rw [hsym.eq u t, hsym.eq v t, hs _ (fderiv ℝ F y u), add_comm, sub_self]

end LeanGeometry.Kahler
