module

public import LeanGeometry.GMT.QValued.DLSCubeCone
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-! # Homotopy lemma for spheres and cubes

DLS, arXiv:0803.0060v4, Lemma 1.8, pp. 12–13. The argument works in
every real normed source. The sup norm on finite coordinate functions
gives the closed axis-parallel cube, while the Euclidean norm gives the
ball used in the proof. All collapsed-ball bounds hold with factor one.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Q : ℕ} {R : ℝ} {a : X} {K : ℝ≥0}

private theorem sphere_direction (a x : X) (hR : 0 < R) :
    ∃ u : sphere a R, (dist x a / R) • (u.val - a) = x - a := by
  by_cases hx : x = a
  · obtain ⟨y,hy⟩ := (NormedSpace.sphere_nonempty (x := a)).mpr hR.le
    exact ⟨⟨y,hy⟩,by simp [hx]⟩
  have h : 0 < dist x a := dist_pos.mpr hx
  let y := (R / dist x a) • (x-a) + a
  have hy : y ∈ sphere a R := by
    rw [mem_sphere,dist_eq_norm,show y-a = _ from add_sub_cancel_right _ a,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < R / dist x a),
      ← dist_eq_norm,div_mul_cancel₀ _ h.ne']
  refine ⟨⟨y,hy⟩,?_⟩
  change (dist x a / R) • (y - a) = x-a
  rw [show y-a = _ from add_sub_cancel_right _ a,smul_smul,
    div_mul_div_cancel₀ hR.ne',div_self h.ne',one_smul]

omit [Nontrivial X] in
private theorem sphere_direction_dist {x y : X} {u v : sphere a R}
    (hR : 0 < R) (hx : (dist x a / R) • (u.val - a) = x-a)
    (hy : (dist y a / R) • (v.val - a) = y-a) :
    dist x a / R * dist u v + 2*R * |dist x a / R - dist y a / R| ≤ 4 * dist x y := by
  have hv : ‖v.val - a‖ = R := (dist_eq_norm _ _).symm.trans v.property
  have hr : |dist x a / R - dist y a / R| * R ≤ dist x y := by
    rw [← sub_div,abs_div,abs_of_pos hR,div_mul_cancel₀ _ hR.ne',← Real.dist_eq]
    exact dist_dist_dist_le_left _ _ _
  have h := dist_triangle ((dist x a / R) • (u.val-a))
    ((dist y a / R) • (v.val-a)) ((dist x a / R) • (v.val-a))
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ dist x a / R),
    dist_sub_right,hx,hy,dist_sub_right] at h
  have h' : dist (y-a) ((dist x a / R) • (v.val-a)) ≤ dist x y := by
    rw [← hy,dist_comm,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,hv]
    exact hr
  rw [Subtype.dist_eq]
  linarith

/-- DLS Lemma 1.8 in normed coordinates, including Euclidean balls and
sup-norm cubes. The extension is defined on the entire source. -/
theorem dls_homotopy_lemma (hQ : 0 < Q) (hR : 0 < R) (f : sphere a R → Sym E Q)
    (hf : LipschitzWith K f) :
    ∃ g : X → Sym E Q, LipschitzWith (16 * (Q:ℝ≥0)^2 * K) g ∧
      (∀ x : sphere a R, g x = f x) ∧
      ∀ (P : E) (r : ℝ), (∀ x, matchingDist (f x) (Sym.replicate Q P) ≤ r) →
        ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ r := by
  choose u hu using fun x => sphere_direction a x hR
  have hdiam (x y : sphere a R) : dist x y ≤ 2*R := by
    have h := dist_triangle_right x.val y.val a
    rw [show dist x.val a = R from x.property,show dist y.val a = R from y.property] at h
    rw [Subtype.dist_eq]
    linarith
  obtain ⟨F,hF,hFl⟩ := matching_cone_homotopy hQ (u a) hdiam K.coe_nonneg f hf.dist_le_mul
  let G (x : X) := F (u x) (dist x a / R)
  have hG : LipschitzWith (16 * (Q:ℝ≥0)^2 * K) G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (hFl (u x) (u y) _ _ (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (sphere_direction_dist hR (hu x) (hu y))
      (by positivity : 0 ≤ 4 * (Q:ℝ)^2 * K)).trans ?_
    push_cast
    exact le_of_eq (by ring)
  obtain ⟨p,hp,hfix,hbound⟩ :=
    matching_retraction_preserving_bounds (range f) ⟨f (u a),mem_range_self _⟩
  refine ⟨p ∘ G,by simpa only [one_mul] using hp.comp hG,?_,?_⟩
  · intro x
    have hx : dist x.val a / R = 1 := by
      rw [show dist x.val a = R from x.property,div_self hR.ne']
    have hu' := hu x.val
    rw [hx,one_smul,sub_left_inj] at hu'
    have hux : u x.val = x := Subtype.ext hu'
    change p (F (u x.val) (dist x.val a / R)) = f x
    rw [hx,hux,hF,hfix _ (mem_range_self x)]
  · intro P r h x
    exact hbound P r (by rintro _ ⟨y,rfl⟩; exact h y) (G x)

end LeanGeometry.QValued
