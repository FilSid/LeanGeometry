module

public import LeanGeometry.GMT.QValued.DLSWhitneyCover
public import LeanGeometry.GMT.QValued.DLSWhitneyFilling
import LeanGeometry.GMT.QValued.MatchingTopology
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Tactic.Linarith

/-! # The dimension dependence in the Lipschitz extension theorem

DLS, arXiv:0803.0060v4, Theorem 1.7, pp. 12–14. The Whitney cover of
the source has a finite overlap bound N + 1 independent of the data. Fill
its nerve using the cone homotopy and evaluate at the Whitney weights.
This gives a constant depending only on the source dimension and Q.
Nonexpansive projection preserves all collapsed-ball bounds simultaneously,
improving (1.8) to factor one.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

universe v

/-- The closed-set part of Theorem 1.7. The constant is chosen before
the real inner product target, which may have arbitrary dimension. -/
theorem matching_extend_closed_uniform (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (Q : ℕ) (hQ : 0 < Q) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (B : Set V) (f : V → Sym E Q) (K : ℝ≥0),
      IsClosed B → B.Nonempty → LipschitzOnWith K f B →
      ∃ g : V → Sym E Q, LipschitzWith (C*K) g ∧ EqOn f g B := by
  obtain ⟨N,hw⟩ := Whitney.exists_weights V
  let A : ℝ := (36 * (Q:ℝ)^2)^N
  have h₁ : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hA : 1 ≤ A := one_le_pow₀ (by nlinarith)
  have hA' : 0 ≤ A := by linarith
  let C : ℝ≥0 := ⟨312 * A,by positivity⟩
  refine ⟨C,show (1:ℝ) ≤ 312 * A by linarith,?_⟩
  intro E _ _ B f K hB hne hf
  obtain ⟨w,s,hs,hw',hfix,hnear,hvar⟩ := hw B
  choose b hb hb' using hB.exists_infDist_eq_dist hne
  obtain ⟨F,hF⟩ := Whitney.exists_filling hQ N (f ∘ b)
  refine ⟨F ∘ w,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    by_cases he : x = y
    · simp [he]
    let d := infDist x B + infDist y B + dist x y
    have hd : 0 < d := add_pos_of_nonneg_of_pos
      (add_nonneg infDist_nonneg infDist_nonneg) (dist_pos.mpr he)
    have h₀ (z i : V) (hi : i ∈ s z) : dist z (b i) ≤ 2 * infDist z B := by
      apply (dist_triangle _ i _).trans
      rw [← hb']
      exact hnear z i hi
    have h₂ (i : V) (hi : i ∈ s x ∨ i ∈ s y) : dist (b i) x ≤ 2 * d := by
      rw [dist_comm]
      unfold d
      rcases hi with hi | hi
      · linarith [h₀ x i hi, infDist_nonneg (x := y) (s := B),dist_nonneg (x := x) (y := y)]
      · linarith [dist_triangle x y (b i), h₀ y i hi,infDist_nonneg (x := x) (s := B),
          dist_nonneg (x := x) (y := y)]
    have h₃ (i : V) (hi : i ∈ s x ∨ i ∈ s y) (j : V) (hj : j ∈ s x ∨ j ∈ s y) :
        dist ((f ∘ b) i) ((f ∘ b) j) ≤ 4 * K * d := by
      refine (hf.dist_le_mul (b i) (hb i) (b j) (hb j)).trans ?_
      have hb₁ : dist (b i) (b j) ≤ 4*d := by
        linarith [dist_triangle_right (b i) (b j) x, h₂ i hi,h₂ j hj]
      linarith only [mul_le_mul_of_nonneg_left hb₁ K.coe_nonneg]
    have h₄ (i : V) : |w x i - w y i| ≤ 26 * dist x y / d :=
      (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact hvar x y i)
    refine (hF.cross (hs x) (hs y) (hw' x) (hw' y) (by positivity) h₃
      (by positivity) h₄).trans ?_
    change 3 * A * (4 * (K:ℝ) * d) * (26 * dist x y / d) ≤ 312 * A * K * dist x y
    rw [mul_assoc (3*A),mul_assoc (4*(K:ℝ)),mul_div_cancel₀ _ hd.ne']
    exact le_of_eq (by ring)
  · intro x hx
    have h : x = b x := dist_eq_zero.mp ((hb' x).symm.trans (infDist_zero_of_mem hx))
    rw [Function.comp_apply,hfix x hx,hF.agrees,Function.comp_apply,← h]


/-- DLS Theorem 1.7 with constant C(m,Q) independent of the target
dimension n, for arbitrary subsets of Euclidean space. The nonemptiness
condition applies only to (1.8), which holds with factor one. -/
theorem dls_theorem_1_7 (m Q : ℕ) (hQ : 0 < Q) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin m)))
      (f : EuclideanSpace ℝ (Fin m) → Sym (EuclideanSpace ℝ (Fin n)) Q) (K : ℝ≥0),
      LipschitzOnWith K f B →
      ∃ g : EuclideanSpace ℝ (Fin m) → Sym (EuclideanSpace ℝ (Fin n)) Q,
        LipschitzWith (C*K) g ∧ EqOn f g B ∧
          (B.Nonempty → ∀ (P : EuclideanSpace ℝ (Fin n)) (R : ℝ),
            (∀ x ∈ B, matchingDist (f x) (Sym.replicate Q P) ≤ R) →
            ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ R) := by
  obtain ⟨C,hC,he⟩ := matching_extend_closed_uniform.{0} (EuclideanSpace ℝ (Fin m)) Q hQ
  refine ⟨C,hC,fun n B f K hf => ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hB
  · exact ⟨fun _ => Sym.replicate Q 0, LipschitzWith.const' _, by simp⟩
  -- Extend to the closure by completeness of the matching metric.
  classical
  let : ProperSpace (Sym (EuclideanSpace ℝ (Fin n)) Q) := matching_properSpace
  let i := Set.inclusion (subset_closure : B ⊆ closure B)
  have hi : IsUniformInducing i :=
    (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hd : DenseRange i := (denseRange_inclusion_iff subset_closure).mpr subset_rfl
  have hc : UniformContinuous (B.domRestrict f) :=
    uniformContinuousOn_iff_restrict.mp hf.uniformContinuousOn
  let F := (hi.isDenseInducing hd).extend (B.domRestrict f)
  let u (x) := if h : x ∈ closure B then F ⟨x,h⟩ else f x
  have hu : ContinuousOn u (closure B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (closure B).domRestrict u = F := by
      funext x
      exact dite_eq_left x.2
    rw [he]
    exact (uniformContinuous_uniformly_extend hi hd hc).continuous
  have hfu : EqOn f u B := by
    intro x hx
    rw [show u x = F (i ⟨x,hx⟩) from dite_eq_left (subset_closure hx)]
    exact ((hi.isDenseInducing hd).extend_eq hc.continuous ⟨x,hx⟩).symm
  have hu' : LipschitzOnWith K u B := by
    intro x hx y hy
    rw [← hfu hx,← hfu hy]
    exact hf hx hy
  obtain ⟨v,hv,huv⟩ := he (EuclideanSpace ℝ (Fin n)) (closure B) u K isClosed_closure
    (hB.mono subset_closure) (LipschitzOnWith.closure hu hu')
  obtain ⟨r,hr,hfix,hbound⟩ := matching_retraction_preserving_bounds (f '' B) (hB.image f)
  refine ⟨r ∘ v,by simpa only [one_mul] using hr.comp hv,?_,?_⟩
  · intro x hx
    rw [Function.comp_apply,← huv (subset_closure hx),← hfu hx,hfix _ (mem_image_of_mem f hx)]
  · intro _ P R h x
    exact hbound P R (forall_mem_image.mpr h) (v x)

end LeanGeometry.QValued
