module

public import LeanGeometry.GMT.QValued.DLSCubeHomotopy

/-! # The homotopy lemma in Euclidean cube coordinates

DLS Lemma 1.8 uses a bilipschitz change of coordinates between the ball
and the cube. In standard Euclidean coordinates this proof incurs √m. We
record that dependence explicitly and keep factor one in (1.9).
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {m Q : ℕ} {R : ℝ}

theorem euclideanCube_frontier (a : EuclideanSpace ℝ (Fin m)) (hR : 0 < R) :
    frontier {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i - a i| ≤ R} =
      WithLp.ofLp ⁻¹' sphere a.ofLp R := by
  let e := PiLp.homeomorph 2 (fun _ : Fin m => ℝ)
  have h : {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i - a i| ≤ R} =
      e ⁻¹' closedBall a.ofLp R := by
    ext x
    rw [mem_ofPred_eq,mem_preimage,mem_closedBall,dist_pi_le_iff hR.le]
    simp only [Real.dist_eq]
    rfl
  rw [h,← e.preimage_frontier,frontier_closedBall _ hR.ne']
  rfl

private theorem euclideanCube_lipschitz :
    LipschitzWith (NNReal.sqrt m)
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [PiLp.dist_eq_of_L2,Real.coe_sqrt,NNReal.coe_natCast,
    Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin m, dist x y ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x y i) 2
    _ = _ := by simp

/-- The Euclidean version of the ball-to-cube argument, for the actual
topological boundary of a closed cube. The bound here is 16 Q² √m. -/
theorem dls_homotopy_euclidean_cube [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℝ≥0}
    (a : EuclideanSpace ℝ (Fin m)) (hQ : 0 < Q) (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin m) → Sym E Q)
    (hf : LipschitzOnWith K f (frontier {x | ∀ i, |x i - a i| ≤ R})) :
    ∃ g : EuclideanSpace ℝ (Fin m) → Sym E Q,
      LipschitzWith (16 * (Q:ℝ≥0)^2 * (K * NNReal.sqrt m)) g ∧
      EqOn f g (frontier {x | ∀ i, |x i - a i| ≤ R}) ∧
      ∀ (P : E) (r : ℝ),
        (∀ x ∈ frontier {x | ∀ i, |x i - a i| ≤ R}, matchingDist (f x) (Sym.replicate Q P) ≤ r) →
        ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ r := by
  rw [euclideanCube_frontier a hR] at hf ⊢
  let F (x : sphere a.ofLp R) := f (WithLp.toLp 2 x.val)
  have hF : LipschitzWith (K * NNReal.sqrt m) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx : WithLp.toLp 2 x.val ∈ WithLp.ofLp ⁻¹' sphere a.ofLp R := x.property
    have hy : WithLp.toLp 2 y.val ∈ WithLp.ofLp ⁻¹' sphere a.ofLp R := y.property
    rw [NNReal.coe_mul,mul_assoc]
    exact (hf.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_left
      (euclideanCube_lipschitz.dist_le_mul x.val y.val) K.coe_nonneg)
  obtain ⟨g,hg,he,hb⟩ := dls_homotopy_lemma hQ hR F hF
  refine ⟨g ∘ WithLp.ofLp,?_,fun x hx => (he ⟨x.ofLp,hx⟩).symm,?_⟩
  · simpa only [mul_one] using hg.comp (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin m => ℝ))
  · intro P r h x
    exact hb P r (fun y => h (WithLp.toLp 2 y.val) y.property) x.ofLp

end LeanGeometry.QValued
