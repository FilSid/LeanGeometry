module
import LeanGeometry.Compat.Immersion.MeanCurvature

open Bundle Manifold LeanGeometry.Compat PaperLib.Geometry.MinimalSurface
open scoped Bundle Manifold ContDiff TauCeti

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  (I : ModelWithCorners ℝ E A) (J : ModelWithCorners ℝ F B)
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace A X] [ChartedSpace B Y] [IsManifold I ∞ X] [IsManifold J 2 Y]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : Y ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : Y ↦ TangentSpace J y)]
  (f : X → Y) (x : X)

-- Independently express the average via the actual frame length and the fixed diagonal.
example : averagedImmersionMeanCurvature I J f x =
    (Module.finrank ℝ (TangentSpace I x) : ℝ)⁻¹ •
      ∑ i, immersionSecondFundamentalFormDiag I J f x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) := by
  rw [averagedImmersionMeanCurvature_eq_inv_smul, immersionMeanCurvature_def]
  exact congrArg (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i, immersionSecondFundamentalFormDiag I J f x
    (stdOrthonormalBasis ℝ (TangentSpace I x) i))
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.symm

example : immersionMeanCurvature I J f x =
    (Module.finrank ℝ (TangentSpace I x) : ℝ) • averagedImmersionMeanCurvature I J f x := by
  rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
  exact immersionMeanCurvature_eq_smul_average I J f x

example (hd : Module.finrank ℝ E = 0) :
    immersionMeanCurvature I J f x = 0 ∧ averagedImmersionMeanCurvature I J f x = 0 := by
  have ht := immersionMeanCurvature_eq_smul_average I J f x
  have ha := averagedImmersionMeanCurvature_eq_inv_smul I J f x
  simp only [hd, Nat.cast_zero, inv_zero, zero_smul] at ht ha
  exact ⟨ht, ha⟩
end

-- Require actual nonzero curvature on a dimension-two source, with target dimension three.
example : ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
      Subtype.val
    let H := immersionMeanCurvature (𝓡 2) (𝓡 3) f p
    let A := averagedImmersionMeanCurvature (𝓡 2) (𝓡 3) f p
    H = (2 : ℝ) • A ∧ A ≠ 0 ∧ H ≠ A := by
  obtain ⟨p, hp⟩ := exists_immersionMeanCurvature_ne_zero_sphere_euclideanSpace
    (n := 2) (by decide)
  refine ⟨p, ?_⟩
  dsimp only
  have he := immersionMeanCurvature_eq_smul_average (𝓡 2) (𝓡 3) Subtype.val p
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at he
  refine ⟨he, ?_, ?_⟩
  · intro h
    exact hp (he.trans (by rw [h, smul_zero]))
  · intro h
    rw [← h, two_smul] at he
    exact hp (add_left_cancel (show _ + _ = _ + 0 from he.symm.trans (add_zero _).symm))

#print axioms LeanGeometry.Compat.averagedImmersionMeanCurvature
#print axioms LeanGeometry.Compat.averagedImmersionMeanCurvature_eq_inv_smul
#print axioms LeanGeometry.Compat.immersionMeanCurvature_eq_smul_average
#print axioms PaperLib.Geometry.MinimalSurface.exists_immersionMeanCurvature_ne_zero_sphere_euclideanSpace
