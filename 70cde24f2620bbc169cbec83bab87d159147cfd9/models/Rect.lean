module

import LeanGeometry.Compat.Rectifiable.Surface

open LeanGeometry.Compat LeanGeometry.Ilmanen1995 MeasureTheory Set TauCeti
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

example (A : Set E) :
    IsCountablySurfaceRectifiable A ↔ CountablyRectifiable 2 A :=
  isCountablySurfaceRectifiable_iff A

example (A : Set E) (h : IsCountablySurfaceRectifiable A) :
    ∃ (D : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (f : ∀ i, D i → E),
      (∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) ∧ μHE[2] (A \ ⋃ i, range (f i)) = 0 :=
  countablyRectifiable_iff.mp ((isCountablySurfaceRectifiable_iff A).mp h)

example (A : Set E) (h : CountablyRectifiable 2 A) :
    ∃ (ι : Type) (_ : Countable ι) (D : ι → Set (ℝ × ℝ)) (f : ι → ℝ × ℝ → E) (K : ι → ℝ≥0),
      (∀ i, LipschitzOnWith (K i) (f i) (D i)) ∧ μHE[2] (A \ ⋃ i, f i '' D i) = 0 :=
  (isCountablySurfaceRectifiable_iff A).mpr h

-- The product norm on the target does not require a compatible inner product.
example (A : Set (ℝ × ℝ)) : CountablyRectifiable 2 A := by
  apply (isCountablySurfaceRectifiable_iff A).mp
  refine ⟨Unit, inferInstance, fun _ ↦ A, fun _ ↦ id, fun _ ↦ 1,
    fun _ ↦ LipschitzWith.id.lipschitzOnWith, ?_⟩
  simp only [image_id, iUnion_const, sdiff_self, measure_empty]

-- Arbitrary subsets, with neither measurability nor a finite area assumption.
example (A : Set (EuclideanSpace ℝ (Fin 2))) : IsCountablySurfaceRectifiable A :=
  (isCountablySurfaceRectifiable_iff A).mpr (.euclidean A)

-- The index type may be empty when the whole target set is exceptional.
example (A : Set E) (ha : μHE[2] A = 0) : CountablyRectifiable 2 A := by
  apply (isCountablySurfaceRectifiable_iff A).mp
  refine ⟨Empty, inferInstance, fun _ ↦ ∅, fun _ _ ↦ 0, fun _ ↦ 0, fun i ↦ i.elim, ?_⟩
  simpa only [iUnion_of_empty, sdiff_empty] using ha

-- Null changes count, even when no measurable representative has been supplied.
example (A B : Set E) (h : A =ᵐ[μHE[2]] B) :
    IsCountablySurfaceRectifiable A ↔ IsCountablySurfaceRectifiable B :=
  (isCountablySurfaceRectifiable_iff A).trans
    ((countablyRectifiable_congr h).trans (isCountablySurfaceRectifiable_iff B).symm)

#check @IsCountablySurfaceRectifiable
#check @CountablyRectifiable
#check @isCountablySurfaceRectifiable_iff
#check @CountablyRectifiable.exists_lipschitzWith_cover
#print axioms LeanGeometry.Compat.isCountablySurfaceRectifiable_iff

-- The coordinate projection to the product plane changes lengths on the diagonal.
example : ¬ Isometry (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) := by
  intro h
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he : ‖(v 0, v 1)‖ = ‖v‖ := by
    simpa only [PiLp.zero_apply, Prod.mk_zero_zero, dist_zero_right] using h.dist_eq v 0
  have he2 := congrArg (fun t : ℝ ↦ t ^ 2) he
  norm_num [EuclideanSpace.real_norm_sq_eq, Prod.norm_def, Fin.sum_univ_two, v] at he2

-- Empty patches can acquire points under global extension while preserving null omission.
example (x : EuclideanSpace ℝ (Fin 2)) :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := ∅
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x
    LipschitzWith 0 g ∧ μHE[2] ({x} \ g '' D) = 0 ∧
      ({x} \ g '' D) ≠ ({x} \ range g) := by
  dsimp only
  refine ⟨LipschitzWith.const' x, ?_, ?_⟩
  · rw [image_empty, sdiff_empty, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact measure_singleton x
  · simp
