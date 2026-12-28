module

public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith

/-! # Bochner equalities and the horizontal projection

Pointwise linear algebra in Xu–Zhang Lemma 3.8 and the ensuing splitting
argument. The Hessian is represented by its symmetric endomorphism. Its
squared Hilbert–Schmidt norm is the trace of its square, independent of
the orthonormal frame. The Bochner identities themselves are inputs here.
-/

public section
namespace LeanGeometry.Kahler
open LinearMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H P : Module.End ℝ E} {ρ : ℝ}

private theorem zero_of_bochner [FiniteDimensional ℝ E]
    (hH : H.IsSymmetric) (hρ : 0 ≤ ρ)
    (hB : trace ℝ E (H * H) + ρ = 0) : H = 0 ∧ ρ = 0 := by
  let b := stdOrthonormalBasis ℝ E
  rw [trace_eq_sum_inner _ b] at hB
  have hs (x : E) : ⟪x, H (H x)⟫ = ‖H x‖ ^ 2 := by
    rw [← hH x (H x), real_inner_self_eq_norm_sq]
  simp only [mul_apply_eq_comp, hs] at hB
  have hpos (i) (_ : i ∈ Finset.univ) : 0 ≤ ‖H (b i)‖ ^ 2 := sq_nonneg _
  obtain ⟨hz,hr⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hpos) hρ).mp hB
  refine ⟨b.toBasis.ext fun i ↦ ?_, hr⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp hz i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- If the invariant part of the Hessian is the horizontal projection,
the Bochner equality forces the entire Hessian to be this projection and
the Ricci term to vanish. Only isometry of the rotation is needed. -/
theorem eq_projection_of_bochner [FiniteDimensional ℝ E]
    (J : E ≃ₗᵢ[ℝ] E) (hH : H.IsSymmetric) (hp : P * P = P)
    (havg : ∀ x y, (⟪H x, y⟫ + ⟪H (J x), J y⟫) / 2 = ⟪P x, y⟫)
    (hρ : 0 ≤ ρ) (hB : trace ℝ E (H * H) + ρ = trace ℝ E P) :
    H = P ∧ ρ = 0 := by
  have hP : P.IsSymmetric := by
    intro x y
    rw [← real_inner_comm x (P y), ← havg, ← havg, hH x y, hH (J x) (J y),
      ← real_inner_comm x (H y), ← real_inner_comm (J x) (H (J y))]
  let U := J.symm.toLinearEquiv.conjAlgEquiv ℝ
  have hu : U H = P + P - H := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    change ⟪J.symm (H (J x)), y⟫ = ⟪P x + P x - H x, y⟫
    rw [J.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, inner_sub_left, inner_add_left]
    linarith only [havg x y]
  have hsq := LinearMap.trace_map U (H * H)
  rw [map_mul, hu] at hsq
  simp only [sub_mul, mul_sub, add_mul, mul_add, map_sub, map_add, hp] at hsq
  have hzero : trace ℝ E ((H - P) * (H - P)) + ρ = 0 := by
    simp only [sub_mul, mul_sub, map_sub, hp]
    linarith only [hB, hsq]
  obtain ⟨he,hr⟩ := zero_of_bochner (hH.sub hP) hρ hzero
  exact ⟨sub_eq_zero.mp he, hr⟩

/-- The horizontal frame consists of gradients `u i`, with Hessians `A i`.
The covariant derivative `Q` of the orthogonal projection is symmetric and
satisfies the differentiated identities `P² = P` and `P (u i) = u i`.
If each gradient satisfies the Bochner equality for a harmonic function
of constant gradient length, then the projection and gradients are parallel. -/
theorem parallel_projection_of_bochner [FiniteDimensional ℝ E]
    {ι : Type*} {u : ι → E} {A : ι → Module.End ℝ E} {R : ι → ℝ}
    {Q : E →ₗ[ℝ] Module.End ℝ E}
    (hP : P.IsSymmetric) (hQ : ∀ x, (Q x).IsSymmetric)
    (hproj : ∀ x y, Q x (P y) + P (Q x y) = Q x y)
    (hframe : ∀ x i, Q x (u i) + P (A i x) = A i x)
    (hspan : LinearMap.range P ≤ Submodule.span ℝ (Set.range u))
    (hA : ∀ i, (A i).IsSymmetric) (hR : ∀ i, 0 ≤ R i)
    (hB : ∀ i, trace ℝ E (A i * A i) + R i = 0) :
    Q = 0 ∧ ∀ i, A i = 0 ∧ R i = 0 := by
  have hzero (i) := zero_of_bochner (hA i) (hR i) (hB i)
  refine ⟨?_, hzero⟩
  apply LinearMap.ext
  intro x
  have hker : Submodule.span ℝ (Set.range u) ≤ LinearMap.ker (Q x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change Q x (u i) = 0
    simpa only [(hzero i).1, LinearMap.zero_apply, map_zero, add_zero]
      using hframe x i
  have hqp (y : E) : Q x (P y) = 0 := hker (hspan ⟨y, rfl⟩)
  apply LinearMap.ext
  intro y
  have hpq : P (Q x y) = 0 := by
    apply ext_inner_right ℝ
    intro z
    rw [hP, hQ x, hqp, inner_zero_right, inner_zero_left]
  change Q x y = 0
  simpa only [hqp, hpq, add_zero] using (hproj x y).symm

end LeanGeometry.Kahler
