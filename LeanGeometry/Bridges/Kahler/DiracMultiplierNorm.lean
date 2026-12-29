module

public import LeanGeometry.Bridges.Kahler.DiracNorm
public import LeanGeometry.Geometry.Kahler.DiracMultiplierSymbol

/-!
# Bounded multiplication on the parity spaces

Integrating the pointwise estimates controls both a smooth multiplier and
its commutator with the weighted Dirac operator in the weighted L² norm.
The restrictions to a fixed parity preserve commutation and the pointwise
normalization of a family of products.
-/

public section
noncomputable section
namespace LeanGeometry.Kahler.PolySection

open KAWA MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem norm_le_of_pair_le {u v : PolySection hw f} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, (v.pair v x).re ≤ C * (u.pair u x).re) : ‖v‖ ≤ √C * ‖u‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hC, norm_sq_eq_integral, norm_sq_eq_integral, ← integral_const_mul]
  exact integral_mono (v.pair_integrable v).re ((u.pair_integrable u).re.const_mul C) h

variable (hw f)

theorem exists_bound_multiplier (h : FunC) :
    ∃ C : ℝ, ∀ u, ‖multiplier hw f h u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hb⟩ := exists_pair_bound_multiplier hw f h
  exact ⟨√C, fun u ↦ norm_le_of_pair_le hC (hb u)⟩

theorem exists_bound_dirac_multiplier_sub (h : FunC) :
    ∃ C : ℝ, ∀ u, ‖dirac hw f (multiplier hw f h u) - multiplier hw f h (dirac hw f u)‖ ≤
      C * ‖u‖ := by
  obtain ⟨C, hC, hb⟩ := exists_pair_bound_dirac_multiplier_sub hw f h
  exact ⟨√C, fun u ↦ norm_le_of_pair_le hC (hb u)⟩

/-- Multiplication by a smooth function, bounded for the weighted L² norm. -/
@[expose] def multiplierCLM (h : FunC) : PolySection hw f →L[ℂ] PolySection hw f :=
  (multiplier hw f h).mkContinuousOfExistsBound (exists_bound_multiplier hw f h)

/-- Weighted L² multiplication restricted to one parity. -/
@[expose] def gradeMultiplier (b : ℕ) (h : FunC) : ↥(grade hw f b) →L[ℂ] ↥(grade hw f b) :=
  (multiplierCLM hw f h).restrict fun _ hu ↦ multiplier_mem_grade h hu

variable {hw f}

@[simp] theorem multiplierCLM_apply (h : FunC) (u : PolySection hw f) :
    multiplierCLM hw f h u = multiplier hw f h u := rfl

@[simp] theorem gradeMultiplier_apply (b : ℕ) (h : FunC) (u : ↥(grade hw f b)) :
    (gradeMultiplier hw f b h u).val = multiplier hw f h u.val := rfl

variable (hw f)

theorem gradeMultiplier_comm (b : ℕ) (h k : FunC) :
    Commute (gradeMultiplier hw f b h) (gradeMultiplier hw f b k) := by
  change gradeMultiplier hw f b h * gradeMultiplier hw f b k =
    gradeMultiplier hw f b k * gradeMultiplier hw f b h
  exact ContinuousLinearMap.ext fun u ↦ Subtype.ext
    (DFunLike.congr_fun (multiplier_comm hw f h k).eq u.val)

theorem sum_gradeMultiplier_comp (b : ℕ) {ι : Type*} [Fintype ι] (h k : ι → FunC)
    (hsum : ∀ x, ∑ i, h i x * k i x = 1) :
    ∑ i, (gradeMultiplier hw f b (h i)).comp (gradeMultiplier hw f b (k i)) = 1 := by
  refine ContinuousLinearMap.ext fun u ↦ Subtype.ext ?_
  have he := DFunLike.congr_fun (sum_multiplier_comp hw f h k hsum) u.val
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    Submodule.coe_sum, gradeMultiplier_apply]
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, one_apply_eq_self] using he

/-- The commutator from one parity to the other is bounded in the original section norm. -/
theorem exists_bound_gradeDirac_multiplier_sub (b : ℕ) (h : FunC) :
    ∃ C : ℝ, ∀ u, ‖gradeDirac hw f b (gradeMultiplier hw f b h u) -
      gradeMultiplier hw f ((b + 1) % 2) h (gradeDirac hw f b u)‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hb⟩ := exists_bound_dirac_multiplier_sub hw f h
  exact ⟨C, fun u ↦ hb u.val⟩

end LeanGeometry.Kahler.PolySection
end
end
