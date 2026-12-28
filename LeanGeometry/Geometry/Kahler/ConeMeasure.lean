module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Ring

/-! # Extending proportional volumes from a common weighted measure

In Xu–Zhang §4 the volume and canonical measures both vanish off the regular
locus. This argument uses only these two null-set statements, the equality
of the weighted measures there and the additive relation between the
potentials there. No regularity of the second potential at singular points
is required.
-/

public section
namespace LeanGeometry.Kahler
open MeasureTheory Real
open scoped ENNReal

/-- Cancel the common weight on a conull set and extend the identity to
all measurable sets, without assuming either unweighted volume is finite. -/
theorem volume_eq_smul_of_weighted_eq {X : Type*} [MeasurableSpace X]
    {V Ω : Measure X} {S : Set X} {f φ : X → ℝ} {c : ℝ}
    (hV : V Sᶜ = 0) (hΩ : Ω Sᶜ = 0) (hf : Measurable f)
    (hc : ∀ x ∈ S, φ x = c + f x)
    (hw : (V.restrict S).withDensity (fun x ↦ ENNReal.ofReal (exp (-f x))) =
      (Ω.restrict S).withDensity (fun x ↦ ENNReal.ofReal (exp (-φ x)))) :
    V = ENNReal.ofReal (exp (-c)) • Ω := by
  have hv : ∀ᵐ x ∂V, x ∈ S := hV
  have hω : ∀ᵐ x ∂Ω, x ∈ S := hΩ
  rw [Measure.restrict_eq_self_of_ae_mem hv, Measure.restrict_eq_self_of_ae_mem hω] at hw
  have hh : (fun x ↦ ENNReal.ofReal (exp (-φ x))) =ᵐ[Ω]
      (fun x ↦ ENNReal.ofReal (exp (-(c + f x)))) :=
    hω.mono fun x hx ↦ by simp only [hc x hx]
  rw [withDensity_congr_ae hh] at hw
  have he := congrArg (fun μ : Measure X ↦ μ.withDensity (fun x ↦ ENNReal.ofReal (exp (f x)))) hw
  have hm {g : X → ℝ} (hg : Measurable g) : Measurable (fun x ↦ ENNReal.ofReal (exp (g x))) :=
    (continuous_exp.measurable.comp hg).ennreal_ofReal
  rw [← withDensity_mul V (hm (g := fun x ↦ -f x) hf.neg) (hm hf),
    ← withDensity_mul Ω (hm (g := fun x ↦ -(c + f x)) (measurable_const.add hf).neg) (hm hf)] at he
  have h₁ : (fun x ↦ ENNReal.ofReal (exp (-f x))) * (fun x ↦ ENNReal.ofReal (exp (f x))) = 1 := by
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel,
      exp_zero, ENNReal.ofReal_one, Pi.one_apply]
  have h₂ : (fun x ↦ ENNReal.ofReal (exp (-(c + f x)))) *
      (fun x ↦ ENNReal.ofReal (exp (f x))) = fun _ ↦ ENNReal.ofReal (exp (-c)) := by
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
      show -(c + f x) + f x = -c by ring]
  rwa [h₁, h₂, withDensity_one, withDensity_const] at he

end LeanGeometry.Kahler
