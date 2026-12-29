module

public import LeanGeometry.Bridges.Kahler.DiracCoercivity
import LeanGeometry.Bridges.Kahler.DiracApproximation
import LeanGeometry.Analysis.DiracDense
import LeanGeometry.Geometry.Kahler.DiracPartition

/-! # Density of the even-to-odd Dirac range on compact Kähler manifolds -/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA
open scoped ContDiff Manifold InnerProductSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- The even-to-odd range is dense in the weighted L² norm.
The argument needs neither connectedness nor a Ricci sign. -/
theorem denseRange_gradeDirac_of_ricci_add_ddC_eq (hw : IsPositiveForm w) (ha : 0 < a)
    (hRic : hw.ricci + ddC n X f = a • w) :
    DenseRange (gradeDirac hw f 0) := by
  obtain ⟨k, e, h, hsub, hone⟩ := exists_multiplier_partition n X
  let A := fun i ↦ (gradeMultiplier hw f 1 (h i)).toLinearMap
  refine DiracCompletion.denseRange_of_local_adjoint_approx
    (gradeDirac hw f 0) (gradeDirac hw f 1)
    (fun t s ↦ (dirac_symmetric t.val s.val).symm)
    ⟨_, odd_coercivity_of_ricci_add_ddC_eq hw ha hRic⟩ A (fun v ↦ ?_) (fun ℓ hℓ i ε hε ↦ ?_)
  · apply Subtype.ext
    change (grade hw f 1).subtype (∑ i, A i v) = v.val
    rw [map_sum]
    exact sum_multiplier hw f h hone v.val
  · exact exists_local_adjoint_approx (e i) (h i) (hsub i) ℓ hℓ ε hε

/-- The Kähler–Ricci shrinker specialization of `denseRange_gradeDirac_of_ricci_add_ddC_eq`. -/
theorem denseRange_gradeDirac (hs : IsKahlerRicciShrinker w f a) :
    DenseRange (gradeDirac hs.positive f 0) :=
  denseRange_gradeDirac_of_ricci_add_ddC_eq hs.positive hs.scale_pos hs.equation

end LeanGeometry.Kahler.PolySection
